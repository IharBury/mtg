import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# Generic Cumulative `CountedKeyword` Layer-6 Proof Suite (`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`)

Non-precompiled Tier-B kernel-checked parametric formal proof library shared by
the per-keyword cumulative `CountedKeyword` Layer-6 suites (`RulesBushidoLayer6`,
`RulesAfflictLayer6`, `RulesFrenzyLayer6`, `RulesPoisonousLayer6`,
`RulesRampageLayer6`).

Proves once—parametrically over any `ck : CountedKeyword`—all `BEq`,
`HasTextChange`, `KeywordAbility.matchesTag` / `hasTag` / `hasCounted` /
`countedValues` / `countedCount` / `add` / `merge` / `mergeAll` / `expandAll`,
`CounterKind.grantedKeyword?` / `keywordCounterAbilities`,
`expandedKeywordTriggers`, `resolveProtectionKeywords`,
`baseKeywordsWithCounters`, `mkLayer6InitState`, `applyLayer6Removal`,
`applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Fast`, `evalLayer6`, and
`snapshot` contracts.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- True when `ks` contains any `.counted ck _` keyword ability. -/
def hasCounted (ck : CountedKeyword) (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted c _ => c == ck | _ => false

/-- Extract `n` when `k` is `.counted ck n`. -/
def countedVal? (ck : CountedKeyword) : KeywordAbility → Option Nat
  | .counted c n => if c == ck then some n else none
  | _ => none

/-- Individual values `n` for each `.counted ck n` instance in `ks`, preserving
order and multiplicity. -/
def countedValues (ck : CountedKeyword) (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap (countedVal? ck)

/-- Total number of `.counted ck _` instances in `ks`. -/
def countedCount (ck : CountedKeyword) (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .counted c _ => if c == ck then acc + 1 else acc | _ => acc) 0

end KeywordAbility

namespace Game

/-- True when `o` currently has any `.counted ck _` keyword ability in Layer 6. -/
def hasCounted (g : Game) (ck : CountedKeyword) (o : GameObject) : Bool :=
  KeywordAbility.hasCounted ck (g.currentKeywords o)

/-- Individual values for each `.counted ck n` instance currently on `o` in Layer 6. -/
def countedValues (g : Game) (ck : CountedKeyword) (o : GameObject) : Array Nat :=
  KeywordAbility.countedValues ck (g.currentKeywords o)

/-- Number of `.counted ck _` instances currently on `o` in Layer 6. -/
def countedCount (g : Game) (ck : CountedKeyword) (o : GameObject) : Nat :=
  KeywordAbility.countedCount ck (g.currentKeywords o)

end Game

/-! ### Private Structural Helpers for `KeywordAbility.counted ck` -/

private def isCountedKw (ck : CountedKeyword) : KeywordAbility → Bool
  | .counted c _ => c == ck
  | _ => false

private theorem countedVal?_self (ck : CountedKeyword) (n : Nat) :
    KeywordAbility.countedVal? ck (.counted ck n) = some n := by
  change (if ck == ck then some n else none) = some n
  rw [(countedKeyword_beq_iff ck ck).mpr rfl]
  rfl

private theorem countedVal?_eq_some_iff (ck : CountedKeyword) (k : KeywordAbility) (n : Nat) :
    KeywordAbility.countedVal? ck k = some n ↔ k = .counted ck n := by
  cases k with
  | counted c m =>
    unfold KeywordAbility.countedVal?
    by_cases h : (c == ck) = true
    · have hck : c = ck := (countedKeyword_beq_iff c ck).mp h
      subst hck
      simp only [h, ↓reduceIte, Option.some.injEq]
      exact ⟨fun hm => congrArg (KeywordAbility.counted c) hm,
        fun hm => (KeywordAbility.counted.inj hm).2⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro hnone; exact nomatch hnone
      · intro heq
        have hc : c = ck := (KeywordAbility.counted.inj heq).1
        exact absurd ((countedKeyword_beq_iff c ck).mpr hc) h
  | _ =>
    exact ⟨fun h => (by cases h), fun h => nomatch h⟩

private theorem isCountedKw_eq_true_iff (ck : CountedKeyword) (k : KeywordAbility) :
    isCountedKw ck k = true ↔ ∃ n, k = .counted ck n := by
  cases k with
  | counted c n =>
    change (c == ck) = true ↔ ∃ m, KeywordAbility.counted c n = .counted ck m
    rw [countedKeyword_beq_iff]
    constructor
    · rintro rfl; exact ⟨n, rfl⟩
    · rintro ⟨m, h⟩; exact (KeywordAbility.counted.inj h).1
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

private theorem counted_beq_keyword_iff (ck : CountedKeyword) (n : Nat) (k : KeywordAbility) :
    (KeywordAbility.counted ck n == k) = true ↔ k = .counted ck n := by
  cases k with
  | counted c m =>
    change ((ck == c) && (n == m)) = true ↔ KeywordAbility.counted c m = .counted ck n
    rw [Bool.and_eq_true, countedKeyword_beq_iff, beq_iff_eq]
    constructor
    · rintro ⟨rfl, rfl⟩; rfl
    · intro h
      have ⟨h1, h2⟩ := KeywordAbility.counted.inj h
      exact ⟨h1.symm, h2.symm⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_counted_iff (ck : CountedKeyword) (ks : Array KeywordAbility) (n : Nat) :
    ks.contains (.counted ck n) = true ↔ KeywordAbility.counted ck n ∈ ks := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    rw [(counted_beq_keyword_iff ck n k).mp hbeq] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨.counted ck n, Array.mem_toList_iff.mpr hmem,
      (counted_beq_keyword_iff ck n (.counted ck n)).mpr rfl⟩

private theorem hasCounted_eq_any_list (ck : CountedKeyword) (ks : Array KeywordAbility) :
    KeywordAbility.hasCounted ck ks = ks.toList.any (isCountedKw ck) := by
  unfold KeywordAbility.hasCounted
  rw [← Array.any_toList]
  rfl

private theorem list_countedCount_foldl_eq (ck : CountedKeyword)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun acc k => match k with | .counted c _ => if c == ck then acc + 1 else acc | _ => acc) init =
      init + (xs.filterMap (KeywordAbility.countedVal? ck)).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.filterMap_cons]
    cases k with
    | counted c n =>
      by_cases h : (c == ck) = true
      · simp only [KeywordAbility.countedVal?, h, ↓reduceIte, List.length_cons]
        rw [ih (init + 1)]
        omega
      · simp only [KeywordAbility.countedVal?, h, Bool.false_eq_true, ↓reduceIte]
        exact ih init
    | _ =>
      exact ih init

theorem countedValues_eq_toList_filterMap (ck : CountedKeyword) (ks : Array KeywordAbility) :
    (KeywordAbility.countedValues ck ks).toList =
      ks.toList.filterMap (KeywordAbility.countedVal? ck) := by
  unfold KeywordAbility.countedValues
  rw [Array.toList_filterMap]

theorem countedCount_eq_filterMap_length (ck : CountedKeyword) (ks : Array KeywordAbility) :
    KeywordAbility.countedCount ck ks =
      (ks.toList.filterMap (KeywordAbility.countedVal? ck)).length := by
  unfold KeywordAbility.countedCount
  rw [← Array.foldl_toList]
  have h := list_countedCount_foldl_eq ck ks.toList 0
  omega

theorem countedValues_push (ck : CountedKeyword) (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countedValues ck (ks.push k) =
      match KeywordAbility.countedVal? ck k with
      | some n => (KeywordAbility.countedValues ck ks).push n
      | none => KeywordAbility.countedValues ck ks := by
  apply Array.ext'
  rw [countedValues_eq_toList_filterMap, Array.toList_push, List.filterMap_append,
    List.filterMap_cons, List.filterMap_nil]
  cases hv : KeywordAbility.countedVal? ck k with
  | some n =>
    simp [Array.toList_push, countedValues_eq_toList_filterMap]
  | none =>
    simp [countedValues_eq_toList_filterMap]

theorem countedValues_append (ck : CountedKeyword) (a b : Array KeywordAbility) :
    KeywordAbility.countedValues ck (a ++ b) =
      KeywordAbility.countedValues ck a ++ KeywordAbility.countedValues ck b := by
  apply Array.ext'
  rw [countedValues_eq_toList_filterMap, Array.toList_append, Array.toList_append,
    List.filterMap_append, countedValues_eq_toList_filterMap, countedValues_eq_toList_filterMap]

private theorem list_filterMap_countedVal_length_filter_le (ck : CountedKeyword)
    (xs : List KeywordAbility) (p : KeywordAbility → Bool) :
    ((xs.filter p).filterMap (KeywordAbility.countedVal? ck)).length ≤
      (xs.filterMap (KeywordAbility.countedVal? ck)).length := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.filterMap_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases KeywordAbility.countedVal? ck k with
      | none => exact ih
      | some _ => simp only [List.length_cons]; omega
    · simp only [↓reduceIte, List.filterMap_cons]
      cases KeywordAbility.countedVal? ck k with
      | none => exact ih
      | some _ => simp only [List.length_cons]; omega

theorem array_filter_countedCount_le (ck : CountedKeyword) (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countedCount ck (ks.filter p) ≤ KeywordAbility.countedCount ck ks := by
  rw [countedCount_eq_filterMap_length, countedCount_eq_filterMap_length, Array.toList_filter]
  exact list_filterMap_countedVal_length_filter_le ck ks.toList p

/-! ### 1. Layer-3 Text-Change Invariance & Tag Matching -/

namespace HasTextChange

theorem applyTextChanges_countedKeyword (ck : CountedKeyword) (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs ck = ck := rfl

theorem applyTextChanges_counted (ck : CountedKeyword) (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted ck n) =
      KeywordAbility.counted ck n := by
  change (if tcs.isEmpty then KeywordAbility.counted ck n
          else KeywordAbility.counted ck n) = KeywordAbility.counted ck n
  split <;> rfl

theorem applyTextChanges_keywordAbility_countedVal? (ck : CountedKeyword)
    (tcs : Array TextChange) (k : KeywordAbility) :
    KeywordAbility.countedVal? ck (HasTextChange.applyTextChanges tcs k) =
      KeywordAbility.countedVal? ck k := by
  by_cases hemp : tcs.isEmpty = true
  · change KeywordAbility.countedVal? ck (if tcs.isEmpty then k else _) =
      KeywordAbility.countedVal? ck k
    simp [hemp]
  · cases k with
    | counted c n =>
      rw [applyTextChanges_counted]
    | simple _ | hexproof _ | ward _ | protection _ | landwalk _ | toxic _ | affinity _
    | equip _ _ | cycling _ _ | kicker _ | gift _ | flashback _ | morph _ | impending _ _
    | sneak _ | crew _ | teamwork _ | beamMeUp _ | squad _ | multikicker _ | suspend _ _
    | replicate _ | livingWeapon | assist | demonstrate | startYourEngines | evoke _
    | escape _ | champion _ | overload _ | webSlinging _ | mayhem _ | unearth _
    | miracle _ | escalate _ | entwine _ | echo _ | encore _ | bestow _ | partnerLabel _
    | partnerWith _ | foretell _ | companion _ | cumulativeUpkeep _ | outlast _
    | warp _ | ninjutsu _ | commanderNinjutsu _ | blitz _ | dash _ | spectacle _
    | reinforce _ _ | transfigure _ | transmute _ | harmonize _ | eternalize _
    | embalm _ | firebendingX _ | mobilizeX _ | madness _ | emerge _ | disturb _
    | splice _ _ | freerunning _ | levelUp _ | playtest _ =>
      change KeywordAbility.countedVal? ck (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

end HasTextChange

namespace KeywordAbility

theorem matchesTag_counted (ck : CountedKeyword) (n : Nat) :
    (KeywordAbility.counted ck n).matchesTag (.param (.counted ck)) = true :=
  (countedKeyword_beq_iff ck ck).mpr rfl

theorem matchesTag_counted_simple_false (ck : CountedKeyword) (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted ck n).matchesTag (.simple sk) = false := rfl

theorem matchesTag_counted_param_iff (ck : CountedKeyword) (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted ck n).matchesTag (.param pt) = true ↔ pt = .counted ck := by
  cases pt with
  | counted c =>
    change (ck == c) = true ↔ ParamKeywordTag.counted c = .counted ck
    rw [countedKeyword_beq_iff]
    exact ⟨fun h => congrArg ParamKeywordTag.counted h.symm,
      fun h => (ParamKeywordTag.counted.inj h).symm⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

theorem matchesTag_eq_param_counted_iff (ck : CountedKeyword)
    (hnoX : (ck != .bloodthirst && ck != .firebending && ck != .mobilize) = true)
    (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted ck)) = true ↔ ∃ n, kw = .counted ck n := by
  have hnb : (CountedKeyword.bloodthirst == ck) = false := by
    cases ck <;> first | rfl | exact Bool.noConfusion hnoX
  cases kw with
  | counted c n =>
    change (c == ck) = true ↔ ∃ m, KeywordAbility.counted c n = .counted ck m
    rw [countedKeyword_beq_iff]
    constructor
    · rintro rfl; exact ⟨n, rfl⟩
    · rintro ⟨m, h⟩; exact (KeywordAbility.counted.inj h).1
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk with
      | bloodthirstX =>
        have hf : (ParamKeywordTag.counted ck == ParamKeywordTag.counted .bloodthirst) = false := by
          cases ck <;> first | rfl | exact Bool.noConfusion hnoX
        exact ⟨fun h => by
          change (ParamKeywordTag.counted ck == ParamKeywordTag.counted .bloodthirst) = true at h
          rw [hf] at h
          exact Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
      | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
  | firebendingX _ =>
    have hf : (KeywordAbility.firebendingX (.const 0)).matchesTag (.param (.counted ck)) = false := by
      cases ck <;> first | rfl | exact Bool.noConfusion hnoX
    cases ck <;> first
      | exact Bool.noConfusion hnoX
      | exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
  | mobilizeX _ =>
    cases ck <;> first
      | exact Bool.noConfusion hnoX
      | exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

theorem hasTag_counted_eq_hasCounted (ck : CountedKeyword)
    (hnoX : (ck != .bloodthirst && ck != .firebending && ck != .mobilize) = true)
    (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted ck)) = KeywordAbility.hasCounted ck ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag
  rw [hasCounted_eq_any_list, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hmt⟩
    rcases (matchesTag_eq_param_counted_iff ck hnoX k).mp hmt with ⟨n, rfl⟩
    exact ⟨.counted ck n, hk, (isCountedKw_eq_true_iff ck (.counted ck n)).mpr ⟨n, rfl⟩⟩
  · rintro ⟨k, hk, his⟩
    rcases (isCountedKw_eq_true_iff ck k).mp his with ⟨n, rfl⟩
    exact ⟨.counted ck n, hk, matchesTag_counted ck n⟩

theorem countedValues_applyTextChanges (ck : CountedKeyword) (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countedValues ck (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.countedValues ck ks := by
  change KeywordAbility.countedValues ck
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · apply Array.ext'
    rw [countedValues_eq_toList_filterMap, countedValues_eq_toList_filterMap,
      Array.toList_map, List.filterMap_map]
    congr 1
    funext k
    exact HasTextChange.applyTextChanges_keywordAbility_countedVal? ck tcs k

theorem countedCount_eq_countedValues_size (ck : CountedKeyword) (ks : Array KeywordAbility) :
    KeywordAbility.countedCount ck ks = (KeywordAbility.countedValues ck ks).size := by
  rw [countedCount_eq_filterMap_length, ← Array.length_toList, countedValues_eq_toList_filterMap]

theorem hasCounted_iff_exists_mem (ck : CountedKeyword) (ks : Array KeywordAbility) :
    KeywordAbility.hasCounted ck ks = true ↔ ∃ n, KeywordAbility.counted ck n ∈ ks := by
  rw [hasCounted_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    rcases (isCountedKw_eq_true_iff ck k).mp his with ⟨n, rfl⟩
    exact ⟨n, Array.mem_toList_iff.mp hk⟩
  · rintro ⟨n, hmem⟩
    exact ⟨.counted ck n, Array.mem_toList_iff.mpr hmem,
      (isCountedKw_eq_true_iff ck (.counted ck n)).mpr ⟨n, rfl⟩⟩

theorem countedCount_pos_iff (ck : CountedKeyword) (ks : Array KeywordAbility) :
    0 < KeywordAbility.countedCount ck ks ↔ KeywordAbility.hasCounted ck ks = true := by
  rw [countedCount_eq_filterMap_length, hasCounted_iff_exists_mem]
  constructor
  · intro hpos
    cases hfm : ks.toList.filterMap (KeywordAbility.countedVal? ck) with
    | nil => rw [hfm] at hpos; cases hpos
    | cons n rest =>
      have hmem : n ∈ ks.toList.filterMap (KeywordAbility.countedVal? ck) := by
        rw [hfm]; exact List.mem_cons_self
      rcases List.mem_filterMap.mp hmem with ⟨k, hk, hv⟩
      rw [(countedVal?_eq_some_iff ck k n).mp hv] at hk
      exact ⟨n, Array.mem_toList_iff.mp hk⟩
  · rintro ⟨n, hmem⟩
    have hfm : n ∈ ks.toList.filterMap (KeywordAbility.countedVal? ck) :=
      List.mem_filterMap.mpr ⟨.counted ck n, Array.mem_toList_iff.mpr hmem, countedVal?_self ck n⟩
    exact List.length_pos_of_mem hfm

theorem countedCount_applyTextChanges (ck : CountedKeyword) (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countedCount ck (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.countedCount ck ks := by
  rw [countedCount_eq_countedValues_size, countedCount_eq_countedValues_size,
    countedValues_applyTextChanges]

theorem hasCounted_applyTextChanges (ck : CountedKeyword) (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.hasCounted ck (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasCounted ck ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← countedCount_pos_iff, ← countedCount_pos_iff, countedCount_applyTextChanges]

/-! ### 2. Cumulativity, `add`, `merge`, `mergeAll`, and `expandAll` -/

theorem add_counted (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted ck n) = ks.push (.counted ck n) := by
  unfold KeywordAbility.add
  have hc : (KeywordAbility.counted ck n).isCumulative = true := hcum
  simp [hc]

theorem countedValues_add_counted (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.countedValues ck (KeywordAbility.add ks (.counted ck n)) =
      (KeywordAbility.countedValues ck ks).push n := by
  rw [add_counted ck hcum, countedValues_push, countedVal?_self]

theorem countedValues_add (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countedValues ck (KeywordAbility.add ks k) =
      match KeywordAbility.countedVal? ck k with
      | some n => (KeywordAbility.countedValues ck ks).push n
      | none => KeywordAbility.countedValues ck ks := by
  cases hv : KeywordAbility.countedVal? ck k with
  | some n =>
    have hk : k = .counted ck n := (countedVal?_eq_some_iff ck k n).mp hv
    subst hk
    exact countedValues_add_counted ck hcum ks n
  | none =>
    unfold KeywordAbility.add
    split
    · rw [countedValues_push, hv]
    · rfl

theorem countedCount_add_counted (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.countedCount ck (KeywordAbility.add ks (.counted ck n)) =
      KeywordAbility.countedCount ck ks + 1 := by
  rw [countedCount_eq_countedValues_size, countedValues_add_counted ck hcum,
    Array.size_push, ← countedCount_eq_countedValues_size]

theorem countedCount_add (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countedCount ck (KeywordAbility.add ks k) =
      KeywordAbility.countedCount ck ks +
        match KeywordAbility.countedVal? ck k with | some _ => 1 | none => 0 := by
  rw [countedCount_eq_countedValues_size, countedValues_add ck hcum]
  cases KeywordAbility.countedVal? ck k with
  | some n => rw [Array.size_push, ← countedCount_eq_countedValues_size]
  | none => rw [← countedCount_eq_countedValues_size, Nat.add_zero]

theorem merge_counted_preserves_multiplicity (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (n m : Nat) :
    KeywordAbility.merge #[.counted ck n] #[.counted ck m] =
      #[.counted ck n, .counted ck m] := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  simp [add_counted ck hcum]

theorem countedValues_merge (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (a b : Array KeywordAbility) :
    KeywordAbility.countedValues ck (KeywordAbility.merge a b) =
      KeywordAbility.countedValues ck a ++ KeywordAbility.countedValues ck b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.countedValues ck (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.countedValues ck acc ++
          (xs.filterMap (KeywordAbility.countedVal? ck)).toArray by
    have h := this b.toList a
    rw [← countedValues_eq_toList_filterMap, Array.toArray_toList] at h
    exact h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons, List.filterMap_cons]
    rw [ih, countedValues_add ck hcum]
    cases hv : KeywordAbility.countedVal? ck k with
    | some n =>
      apply Array.ext'
      simp
    | none => rfl

theorem merge_hasCounted_iff (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (a b : Array KeywordAbility) :
    KeywordAbility.hasCounted ck (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasCounted ck a = true ∨ KeywordAbility.hasCounted ck b = true := by
  rw [← countedCount_pos_iff, ← countedCount_pos_iff, ← countedCount_pos_iff,
    countedCount_eq_countedValues_size, countedCount_eq_countedValues_size,
    countedCount_eq_countedValues_size, countedValues_merge ck hcum, Array.size_append]
  omega

theorem countedCount_merge (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (a b : Array KeywordAbility) :
    KeywordAbility.countedCount ck (KeywordAbility.merge a b) =
      KeywordAbility.countedCount ck a + KeywordAbility.countedCount ck b := by
  rw [countedCount_eq_countedValues_size, countedCount_eq_countedValues_size,
    countedCount_eq_countedValues_size, countedValues_merge ck hcum, Array.size_append]

theorem countedCount_mergeAll (ck : CountedKeyword) (hcum : ck.isCumulative = true)
    (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countedCount ck (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.countedCount ck ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countedCount ck (xs.foldl KeywordAbility.merge acc) =
        xs.foldl (fun n ks => n + KeywordAbility.countedCount ck ks)
          (KeywordAbility.countedCount ck acc) by
    have h := this kss.toList #[]
    have hz : KeywordAbility.countedCount ck #[] = 0 := rfl
    rw [hz] at h
    exact h
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, countedCount_merge ck hcum]

private theorem mergeAll_triggeredAbilities_foldl (xs : List ExpandedKeyword)
    (acc : ExpandedKeyword) :
    (xs.foldl ExpandedKeyword.merge acc).triggeredAbilities =
      acc.triggeredAbilities ++ (xs.foldl ExpandedKeyword.merge ExpandedKeyword.empty).triggeredAbilities := by
  induction xs generalizing acc with
  | nil => simp [ExpandedKeyword.empty]
  | cons e rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (ExpandedKeyword.merge ExpandedKeyword.empty e)]
    simp [ExpandedKeyword.merge, ExpandedKeyword.empty, Array.append_assoc]

theorem expandAll_push_triggeredAbilities (ks : Array KeywordAbility) (k : KeywordAbility) :
    (KeywordAbility.expandAll (ks.push k)).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities ++ (KeywordAbility.expand k).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_push, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem expandAll_append_triggeredAbilities (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_triggeredAbilities_foldl (b.map KeywordAbility.expand).toList _

theorem expandAll_push_counted_triggeredAbilities (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility)
    (hexp : ∀ n, (KeywordAbility.expand (.counted ck n)).triggeredAbilities = #[mkTrig n])
    (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted ck n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (mkTrig n) := by
  rw [expandAll_push_triggeredAbilities, hexp n, Array.push_eq_append]

theorem expandAll_replicate_counted_triggeredAbilities (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility)
    (hexp : ∀ n, (KeywordAbility.expand (.counted ck n)).triggeredAbilities = #[mkTrig n])
    (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted ck n))).triggeredAbilities =
      Array.replicate k (mkTrig n) := by
  induction k with
  | zero =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_counted_triggeredAbilities ck mkTrig hexp,
      ih, Array.replicate_succ]

theorem expandAll_map_counted_triggeredAbilities (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility)
    (hexp : ∀ n, (KeywordAbility.expand (.counted ck n)).triggeredAbilities = #[mkTrig n])
    (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted ck))).triggeredAbilities =
      ns.map mkTrig := by
  suffices ∀ (xs : List Nat),
      (KeywordAbility.expandAll (xs.toArray.map (KeywordAbility.counted ck))).triggeredAbilities =
        xs.toArray.map mkTrig by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandAll_append_triggeredAbilities, ih, Array.map_append]
    congr 1
    have hmap1 : #[n].map (KeywordAbility.counted ck) = #[].push (.counted ck n) := by simp
    have hmap2 : #[n].map mkTrig = #[mkTrig n] := by simp
    rw [hmap1, hmap2, expandAll_push_counted_triggeredAbilities ck mkTrig hexp]
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]

end KeywordAbility

/-! ### 3. CR 122.1b — Absence of Counted Keyword Counters -/

namespace Game

private theorem countedValues_replicate_nonCounted (ck : CountedKeyword) (m : Nat)
    (kw : KeywordAbility) (hnon : ∀ n, kw ≠ .counted ck n) :
    KeywordAbility.countedValues ck (Array.replicate m kw) = #[] := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Array.replicate_succ, countedValues_push]
    cases hv : KeywordAbility.countedVal? ck kw with
    | some n => exact absurd ((countedVal?_eq_some_iff ck kw n).mp hv) (hnon n)
    | none => exact ih

theorem keywordCounterAbilities_countedValues_empty (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (o : GameObject) :
    KeywordAbility.countedValues ck (Game.keywordCounterAbilities o) = #[] := by
  unfold Game.keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.countedValues]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoCk : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ n, p.2 ≠ .counted ck n := by
      intro p hp n heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact CounterKind.grantedKeyword?_ne_counted k ck n (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ n, p.2 ≠ .counted ck n) →
        KeywordAbility.countedValues ck acc = #[] →
        KeywordAbility.countedValues ck
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoCk rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.countedValues_merge ck hcum, hacc, Array.empty_append]
        have hkw : ∀ n, kw ≠ .counted ck n := hall (k, kw) List.mem_cons_self
        split
        · exact countedValues_replicate_nonCounted ck _ kw hkw
        · exact countedValues_replicate_nonCounted ck 1 kw hkw
      · exact hacc

theorem keywordCounterAbilities_hasCounted_false (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (o : GameObject) :
    KeywordAbility.hasCounted ck (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.countedCount_pos_iff ck _).mpr h
  rw [KeywordAbility.countedCount_eq_countedValues_size,
    keywordCounterAbilities_countedValues_empty ck hcum] at hpos
  simp at hpos

theorem keywordCounterAbilities_countedCount_zero (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (o : GameObject) :
    KeywordAbility.countedCount ck (Game.keywordCounterAbilities o) = 0 := by
  rw [KeywordAbility.countedCount_eq_countedValues_size,
    keywordCounterAbilities_countedValues_empty ck hcum]
  rfl

/-! ### 4. Trigger Expansion, Protection Resolution, Layer 6, LKI & Snapshots -/

private def expandKwTrigStepCk (acc : Array TriggeredAbility) (k : KeywordAbility) :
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
  | .simple (.mechanic .training) | .simple (.mechanic .ravenous)
  | .simple (.mechanic .soulbond) | .simple (.mechanic .exploit)
  | .demonstrate | .livingWeapon
  | .squad _ | .suspend _ _ | .replicate _ | .cumulativeUpkeep _
  | .evoke _ | .champion _ | .echo _ | .partnerWith _
  | .counted .hideaway _ | .counted .vanishing _ | .counted .firebending _
  | .firebendingX _
  | .counted .annihilator _ | .counted .graft _ | .counted .modular _
  | .counted .afterlife _ | .counted .bushido _ | .counted .poisonous _
  | .counted .frenzy _ | .counted .afflict _ | .counted .rampage _
  | .counted .soulshift _ | .counted .fading _ | .counted .fabricate _
  | .counted .renown _ | .counted .mobilize _ | .mobilizeX _ | .gift _ =>
    acc ++ (KeywordAbility.expand k).triggeredAbilities
  | _ => acc

private theorem expandedKeywordTriggers_eq_foldl_ck (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepCk #[] := rfl

private theorem expandKwTrigStepCk_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepCk (a ++ b) k = a ++ expandKwTrigStepCk b k := by
  unfold expandKwTrigStepCk
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_ck (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepCk acc = acc ++ xs.foldl expandKwTrigStepCk #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepCk #[] k)]
    have hstep : expandKwTrigStepCk acc k = acc ++ expandKwTrigStepCk #[] k := by
      simpa using expandKwTrigStepCk_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_counted (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_ck, expandedKeywordTriggers_eq_foldl_ck,
    expandedKeywordTriggers_eq_foldl_ck, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_ck b.toList _

theorem expandedKeywordTriggers_push_counted (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility)
    (hsingle : ∀ n, expandedKeywordTriggers #[.counted ck n] = #[mkTrig n])
    (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted ck n)) =
      (expandedKeywordTriggers ks).push (mkTrig n) := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_counted, hsingle n, Array.push_eq_append]

theorem expandedKeywordTriggers_counted_replicate (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility)
    (hsingle : ∀ n, expandedKeywordTriggers #[.counted ck n] = #[mkTrig n])
    (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted ck n)) =
      Array.replicate k (mkTrig n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_counted ck mkTrig hsingle,
      ih, Array.replicate_succ]

theorem expandedKeywordTriggers_counted_map (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility)
    (hsingle : ∀ n, expandedKeywordTriggers #[.counted ck n] = #[mkTrig n])
    (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted ck)) =
      ns.map mkTrig := by
  suffices ∀ (xs : List Nat),
      expandedKeywordTriggers (xs.toArray.map (KeywordAbility.counted ck)) =
        xs.toArray.map mkTrig by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil => simp [expandedKeywordTriggers]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandedKeywordTriggers_append_counted, ih, Array.map_append]
    congr 1
    have hmap1 : #[n].map (KeywordAbility.counted ck) = #[.counted ck n] := by simp
    have hmap2 : #[n].map mkTrig = #[mkTrig n] := by simp
    rw [hmap1, hmap2]
    exact hsingle n

theorem expandedKeywordTriggers_filterMap_countedTriggerVal? (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility) (trigVal? : TriggeredAbility → Option Nat)
    (hsingle : ∀ n, expandedKeywordTriggers #[.counted ck n] = #[mkTrig n])
    (hval : ∀ n, trigVal? (mkTrig n) = some n)
    (hnon : ∀ k, (∀ n, k ≠ .counted ck n) →
      (KeywordAbility.expand k).triggeredAbilities.filterMap trigVal? = #[])
    (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap trigVal? = KeywordAbility.countedValues ck ks := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filterMap trigVal? =
        KeywordAbility.countedValues ck xs.toArray by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_counted, countedValues_append]
    have hfmApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filterMap trigVal? = u.filterMap trigVal? ++ v.filterMap trigVal? := fun u v => by
      apply Array.ext'
      simp
    rw [hfmApp, ih]
    congr 1
    by_cases hck : ∃ n, k = .counted ck n
    · rcases hck with ⟨n, rfl⟩
      rw [hsingle n]
      apply Array.ext'
      simp [hval n, KeywordAbility.countedValues, countedVal?_self]
    · have hnot : ∀ n, k ≠ .counted ck n := fun n heq => hck ⟨n, heq⟩
      have hv : KeywordAbility.countedValues ck #[k] = #[] := by
        have h := countedValues_push ck #[] k
        cases hcv : KeywordAbility.countedVal? ck k with
        | some n => exact absurd ((countedVal?_eq_some_iff ck k n).mp hcv) (hnot n)
        | none =>
          have h0 : KeywordAbility.countedValues ck #[] = #[] := rfl
          simpa [hcv, h0] using h
      rw [hv]
      have hstep : expandedKeywordTriggers #[k] = expandKwTrigStepCk #[] k := by
        rw [expandedKeywordTriggers_eq_foldl_ck]; rfl
      rw [hstep]
      have hdisj : expandKwTrigStepCk #[] k = #[] ∨
          expandKwTrigStepCk #[] k = (KeywordAbility.expand k).triggeredAbilities := by
        unfold expandKwTrigStepCk
        split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
      rcases hdisj with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; exact hnon k hnot

theorem mem_expandedKeywordTriggers_counted_of_mem (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility) (trigVal? : TriggeredAbility → Option Nat)
    (hsingle : ∀ n, expandedKeywordTriggers #[.counted ck n] = #[mkTrig n])
    (hval : ∀ n, trigVal? (mkTrig n) = some n)
    (hiff : ∀ tr n, trigVal? tr = some n ↔ tr = mkTrig n)
    (hnon : ∀ k, (∀ n, k ≠ .counted ck n) →
      (KeywordAbility.expand k).triggeredAbilities.filterMap trigVal? = #[])
    {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted ck n ∈ ks) :
    mkTrig n ∈ expandedKeywordTriggers ks := by
  have hv : n ∈ KeywordAbility.countedValues ck ks := by
    rw [← Array.mem_toList_iff, countedValues_eq_toList_filterMap]
    exact List.mem_filterMap.mpr ⟨.counted ck n, Array.mem_toList_iff.mpr hmem, countedVal?_self ck n⟩
  rw [← expandedKeywordTriggers_filterMap_countedTriggerVal? ck mkTrig trigVal? hsingle hval hnon,
    ← Array.mem_toList_iff, Array.toList_filterMap] at hv
  rcases List.mem_filterMap.mp hv with ⟨tr, htr, htv⟩
  rw [(hiff tr n).mp htv] at htr
  exact Array.mem_toList_iff.mp htr

theorem resolveProtectionKeywords_countedValues (ck : CountedKeyword) (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countedValues ck (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.countedValues ck ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.countedValues ck
        (xs.foldl (fun acc k =>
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
          | other => acc.push other) acc) =
        KeywordAbility.countedValues ck acc ++
          (xs.filterMap (KeywordAbility.countedVal? ck)).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.countedValues ck #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← countedValues_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.countedValues ck
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.countedValues ck a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [countedValues_push]; rfl
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [countedValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [countedValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [countedValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [countedValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [countedValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [countedValues_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [countedValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [countedValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [countedValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [countedValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [countedValues_push]; rfl)
    · rw [countedValues_push]
      cases hv : KeywordAbility.countedVal? ck k with
      | some n =>
        apply Array.ext'
        simp [hv]
      | none =>
        simp [hv]

theorem resolveProtectionKeywords_countedCount (ck : CountedKeyword) (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countedCount ck (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.countedCount ck ks := by
  rw [KeywordAbility.countedCount_eq_countedValues_size,
    KeywordAbility.countedCount_eq_countedValues_size,
    resolveProtectionKeywords_countedValues ck src ks dropUnchosen cmdId?]

theorem resolveProtectionKeywords_hasCounted (ck : CountedKeyword) (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasCounted ck (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasCounted ck ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.countedCount_pos_iff, ← KeywordAbility.countedCount_pos_iff,
    resolveProtectionKeywords_countedCount ck src ks dropUnchosen cmdId?]

theorem baseKeywordsWithCounters_lki_countedValues (ck : CountedKeyword) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.countedValues ck (g.baseKeywordsWithCounters o) =
      KeywordAbility.countedValues ck o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_countedValues ck o o.printed.keywords false

theorem baseKeywordsWithCounters_faceDown_countedValues_empty (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.countedValues ck (g.baseKeywordsWithCounters o) = #[] := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_countedValues_empty ck hcum o

theorem baseKeywordsWithCounters_faceDown_no_counted (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasCounted ck (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.countedCount ck (g.baseKeywordsWithCounters o) = 0 := by
  have hempty := baseKeywordsWithCounters_faceDown_countedValues_empty ck hcum g o hlki hfd
  have hcnt : KeywordAbility.countedCount ck (g.baseKeywordsWithCounters o) = 0 := by
    rw [KeywordAbility.countedCount_eq_countedValues_size, hempty]; rfl
  refine ⟨?_, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.countedCount_pos_iff ck _).mpr h
  omega

theorem baseKeywordsWithCounters_faceUp_countedValues (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.countedValues ck (g.baseKeywordsWithCounters o) =
      KeywordAbility.countedValues ck (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.countedValues_merge ck hcum, resolveProtectionKeywords_countedValues,
    keywordCounterAbilities_countedValues_empty ck hcum, Array.append_empty]
  split
  · rfl
  · exact KeywordAbility.countedValues_applyTextChanges ck (g.evalLayer3 o) (g.baseCard o).keywords

theorem baseKeywordsWithCounters_faceUp_countedCount_and_has (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.countedCount ck (g.baseKeywordsWithCounters o) =
      KeywordAbility.countedCount ck (g.baseCard o).keywords ∧
    KeywordAbility.hasCounted ck (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasCounted ck (g.baseCard o).keywords := by
  have hvals := baseKeywordsWithCounters_faceUp_countedValues ck hcum g o hlki hfd
  have hcnt : KeywordAbility.countedCount ck (g.baseKeywordsWithCounters o) =
      KeywordAbility.countedCount ck (g.baseCard o).keywords := by
    rw [KeywordAbility.countedCount_eq_countedValues_size,
      KeywordAbility.countedCount_eq_countedValues_size, hvals]
  refine ⟨hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.countedCount_pos_iff, ← KeywordAbility.countedCount_pos_iff, hcnt]

theorem countedValues_lkiSnapshot (ck : CountedKeyword) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.countedValues ck o = KeywordAbility.countedValues ck o.printed.keywords := by
  unfold countedValues currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_countedValues ck o o.printed.keywords false

theorem hasCounted_and_count_lkiSnapshot (ck : CountedKeyword) (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasCounted ck o = KeywordAbility.hasCounted ck o.printed.keywords ∧
    g.countedCount ck o = KeywordAbility.countedCount ck o.printed.keywords := by
  have hcnt : g.countedCount ck o = KeywordAbility.countedCount ck o.printed.keywords := by
    unfold countedCount
    rw [KeywordAbility.countedCount_eq_countedValues_size,
      KeywordAbility.countedCount_eq_countedValues_size]
    exact congrArg Array.size (countedValues_lkiSnapshot ck g o hlki)
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasCounted
  rw [← KeywordAbility.countedCount_pos_iff, ← KeywordAbility.countedCount_pos_iff]
  exact hcnt ▸ Iff.rfl

theorem countedValues_lkiEventObjectAsGameObject (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (g : Game) (eo : EventObject) :
    g.countedValues ck (lkiEventObjectAsGameObject eo) =
      KeywordAbility.countedValues ck eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  rw [countedValues_lkiSnapshot ck g _ hlki]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hpush : ∀ ks, KeywordAbility.countedValues ck
      (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
       then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.countedValues ck ks := fun ks => by
    split
    · rw [countedValues_push]; rfl
    · rfl
  split
  · have hch : KeywordAbility.countedValues ck #[Keyword.changeling] = #[] := rfl
    rw [hpush, KeywordAbility.countedValues_merge ck hcum, hch, Array.append_empty]
  · exact hpush eo.keywords

theorem hasCounted_and_count_lkiEventObjectAsGameObject (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (g : Game) (eo : EventObject) :
    g.hasCounted ck (lkiEventObjectAsGameObject eo) = KeywordAbility.hasCounted ck eo.keywords ∧
    g.countedCount ck (lkiEventObjectAsGameObject eo) = KeywordAbility.countedCount ck eo.keywords := by
  have hvals := countedValues_lkiEventObjectAsGameObject ck hcum g eo
  have hcnt : g.countedCount ck (lkiEventObjectAsGameObject eo) =
      KeywordAbility.countedCount ck eo.keywords := by
    unfold countedCount
    rw [KeywordAbility.countedCount_eq_countedValues_size,
      KeywordAbility.countedCount_eq_countedValues_size]
    exact congrArg Array.size hvals
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasCounted
  rw [← KeywordAbility.countedCount_pos_iff, ← KeywordAbility.countedCount_pos_iff]
  exact hcnt ▸ Iff.rfl

theorem mkLayer6InitState_masked_no_counted (ck : CountedKeyword) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.countedValues ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasCounted ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.countedCount ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  simp [mkLayer6InitState, KeywordAbility.countedValues, KeywordAbility.hasCounted,
    KeywordAbility.countedCount]

theorem mkLayer6InitState_faceUp_counted (ck : CountedKeyword) (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.countedValues ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.countedValues ck bc.keywords ∧
    KeywordAbility.countedCount ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.countedCount ck bc.keywords ∧
    KeywordAbility.hasCounted ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasCounted ck bc.keywords := by
  have hvals : KeywordAbility.countedValues ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.countedValues ck bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_countedValues]
    split
    · rfl
    · exact KeywordAbility.countedValues_applyTextChanges ck oTcs bc.keywords
  have hcnt : KeywordAbility.countedCount ck
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.countedCount ck bc.keywords := by
    rw [KeywordAbility.countedCount_eq_countedValues_size,
      KeywordAbility.countedCount_eq_countedValues_size, hvals]
  refine ⟨hvals, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.countedCount_pos_iff, ← KeywordAbility.countedCount_pos_iff, hcnt]

theorem applyLayer6Removal_all_no_counted (ck : CountedKeyword) (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.countedValues ck (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasCounted ck (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.countedCount ck (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  simp [applyLayer6Removal, KeywordAbility.countedValues, KeywordAbility.hasCounted,
    KeywordAbility.countedCount]

private theorem filter_countedValues_eq (ck : CountedKeyword) (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countedValues ck (ks.filter p) =
      (KeywordAbility.countedValues ck ks).filter (fun n => p (.counted ck n)) := by
  apply Array.ext'
  rw [countedValues_eq_toList_filterMap, Array.toList_filter, Array.toList_filter,
    countedValues_eq_toList_filterMap]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hbv : KeywordAbility.countedVal? ck k with
    | none =>
      cases hp : p k <;> simp [hbv, ih]
    | some n =>
      have hk : k = .counted ck n := (countedVal?_eq_some_iff ck k n).mp hbv
      subst hk
      cases hp : p (.counted ck n) <;> simp [hbv, hp, ih]

theorem applyLayer6Removal_loseIndestructible_preserves_counted (ck : CountedKeyword)
    (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.countedValues ck
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.countedValues ck st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [filter_countedValues_eq]
    have htrue : (fun n : Nat => (KeywordAbility.counted ck n != Keyword.indestructible)) =
        (fun _ => true) := by
      funext _; rfl
    rw [htrue]
    simp
  · rfl

theorem applyLayer6Removal_loseKeywords_countedValues (ck : CountedKeyword) (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.countedValues ck
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.countedValues ck st.kw).filter (fun n => !ks.contains (.counted ck n)) := by
  unfold applyLayer6Removal
  simp only [↓reduceIte]
  rw [filter_countedValues_eq]
  congr 1
  funext n
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true, array_contains_counted_iff]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    have heq : r = .counted ck n := by
      cases r with
      | counted c m =>
        change ((c == ck) && (m == n)) = true at hmatch
        rw [Bool.and_eq_true, countedKeyword_beq_iff, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        rfl
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    subst heq
    exact Array.mem_toList_iff.mp hr
  · intro hmem
    refine ⟨.counted ck n, Array.mem_toList_iff.mpr hmem, ?_⟩
    change ((ck == ck) && (n == n)) = true
    rw [Bool.and_eq_true, countedKeyword_beq_iff, beq_iff_eq]
    exact ⟨rfl, rfl⟩

theorem applyLayer6Removal_loseKeywords_preserves_counted (ck : CountedKeyword)
    (trackKw isOnBf : Bool) (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasCounted ck ks = false) :
    KeywordAbility.countedValues ck
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.countedValues ck st.kw := by
  cases trackKw with
  | false => rfl
  | true =>
    rw [applyLayer6Removal_loseKeywords_countedValues]
    have hkeep : ∀ n, (!ks.contains (.counted ck n)) = true := fun n => by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hmem
      have hhas : KeywordAbility.hasCounted ck ks = true :=
        (KeywordAbility.hasCounted_iff_exists_mem ck ks).mpr
          ⟨n, (array_contains_counted_iff ck ks n).mp hmem⟩
      rw [hhas] at hno
      exact Bool.noConfusion hno
    have hfn : (fun n => !ks.contains (.counted ck n)) = (fun _ => true) := funext hkeep
    rw [hfn]
    simp

theorem applyLayer6Removal_countedCount_le (ck : CountedKeyword) (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countedCount ck (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.countedCount ck st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.countedCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_countedCount_le ck st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_countedCount_le ck st.kw _
    · exact Nat.le_refl _

theorem applyLayer6Entry_hasCounted_of_addCounted (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasCounted ck e.addKw = true) :
    KeywordAbility.hasCounted ck (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasCounted_iff ck hcum _ _).mpr (Or.inr hadd)

theorem applyLayer6Entry_counted_of_no_removal (ck : CountedKeyword)
    (hcum : ck.isCumulative = true) (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.countedValues ck (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.countedValues ck cur.kw ++ KeywordAbility.countedValues ck e.addKw ∧
    KeywordAbility.countedCount ck (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.countedCount ck cur.kw + KeywordAbility.countedCount ck e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.countedValues_merge ck hcum cur.kw e.addKw,
      KeywordAbility.countedCount_merge ck hcum cur.kw e.addKw⟩

theorem finalizeLayer6State_countedCount_le (ck : CountedKeyword) (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countedCount ck
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.countedCount ck st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.countedCount ck st'.kw ≤ KeywordAbility.countedCount ck st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countedCount_le ck true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

theorem finalizeLayer6State_full_counted_triggers (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility) (trigVal? : TriggeredAbility → Option Nat)
    (hsingle : ∀ n, expandedKeywordTriggers #[.counted ck n] = #[mkTrig n])
    (hval : ∀ n, trigVal? (mkTrig n) = some n)
    (hiff : ∀ tr n, trigVal? tr = some n ↔ tr = mkTrig n)
    (hnon : ∀ k, (∀ n, k ≠ .counted ck n) →
      (KeywordAbility.expand k).triggeredAbilities.filterMap trigVal? = #[])
    (g : Game) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted ck n ∈ fin.kw →
      mkTrig n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : mkTrig n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_counted_of_mem ck mkTrig trigVal? hsingle hval hiff hnon hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

theorem finalizeLayer6State_full_countedTriggerVals_ge (ck : CountedKeyword)
    (mkTrig : Nat → TriggeredAbility) (trigVal? : TriggeredAbility → Option Nat)
    (hsingle : ∀ n, expandedKeywordTriggers #[.counted ck n] = #[mkTrig n])
    (hval : ∀ n, trigVal? (mkTrig n) = some n)
    (hnon : ∀ k, (∀ n, k ≠ .counted ck n) →
      (KeywordAbility.expand k).triggeredAbilities.filterMap trigVal? = #[])
    (g : Game) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.countedCount ck fin.kw ≤
      (fin.triggers.filterMap trigVal?).size := by
  intro fin
  change KeywordAbility.countedCount ck
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filterMap
      trigVal?).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfmApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filterMap trigVal?).size =
        (u.filterMap trigVal?).size + (v.filterMap trigVal?).size := fun u v => by
    have h : (u ++ v).filterMap trigVal? = u.filterMap trigVal? ++ v.filterMap trigVal? := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfmApp]
  rw [expandedKeywordTriggers_filterMap_countedTriggerVal? ck mkTrig trigVal? hsingle hval hnon,
    ← KeywordAbility.countedCount_eq_countedValues_size]
  omega

end Game
end Mtg.Engine
