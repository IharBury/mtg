import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Attachments
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.18 Shroud Rule Proofs (`Mtg.Engine.Proofs.RulesShroud`)

Non-precompiled Tier-B kernel-checked formal proof suite covering permanent-level
**CR 702.18 (Shroud)** and its interactions with CR 101.2, CR 102.3, CR 113.6,
CR 113.7a, CR 115.1, CR 115.4, CR 115.10a, CR 122.1b, CR 301.5c, CR 303.4a/f,
CR 305.7, CR 601.2c, CR 603.3d, CR 608.2b, CR 612.2 / 613.1c, CR 613.1a/f,
CR 702.11a/b, CR 702.178b, and CR 708.2a:

- **CR 702.18a** (static ability AST, canonical Oracle name, `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?`, tag matching, empty `KeywordAbility.expand`,
  zero expanded triggers, Layer-3 text-change invariance, and LKI
  `EventObject.hasSimpleKeyword ... .shroud` consistency)
- **CR 702.18b** (redundancy of multiple instances of shroud on the same permanent:
  `isCumulative = false`, `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .shroud ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_shroud_count_le_one` / `currentKeywords_shroud_count`
  whenever the base card or LKI snapshot has at most one printed shroud
  instance)
- **CR 122.1b** (absence of shroud keyword counters:
  `CounterKind.grantedKeyword?_ne_shroud`,
  `keywordCounterAbilities_hasShroud_false`, and
  `keywordCounterAbilities_shroud_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (battlefield-only zone scope in `keywordFunctionsInZone` for off-battlefield
  `Max speed —` self-grants, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents, and face-up permanents, `hasShroud_lkiSnapshot`,
  `mkLayer6InitState` masked/face-up/count bounds, `applyLayer6Removal` —
  including removal by `.all` and `.loseKeywords` containing `Keyword.shroud`,
  preservation under `.loseIndestructible` and `.loseKeywords` omitting
  `Keyword.shroud` such as `#[.hexproof none]`, and count monotonicity —
  `applyLayer6Entry`, `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
  count preservation), `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux`
  `countSimple ≤ 1` preservation, `evalLayer6Fast` vs. `evalLayer6` agreement,
  and `Game.snapshot` agreement on shroud)
- **CR 702.18a / 115.1 / 702.11b / 102.3** (direct permanent targeting prohibition
  in `Game.canBeTargetedBy`: a permanent with `g.hasShroud o = true` cannot be
  targeted by any player `caster` from any `sourceId`, including its own
  controller and Two-Headed Giant teammates — contrasting with CR 702.11b /
  102.3 hexproof — together with necessity `canBeTargetedBy_true_implies_not_hasShroud`,
  exact conjunct decomposition `canBeTargetedBy_shroud_clause_iff`, and the
  shroud-free reduction `canBeTargetedBy_eq_of_no_shroud`)
- **CR 702.18a / 115.1 / 115.4 / 303.4a / 601.2c / 603.3d / 608.2b** (legal
  target collection and resolution target rechecking across `Targeting.lean` and
  `SpellTargets.lean`:
  - `legalPermanentTargets`, `legalTargetsForDomain`, `legalTargetsForSlot`, and
    `legalTargetsForSpec` never include `Target.permanent tid` for a shrouded
    battlefield permanent (with `DistinctObjectIds` corollaries derived via
    `battlefield_mem_objects`)
  - direct corollaries for spells/effects (`legalTargets`), Aura spell casting
    targets (`legalAuraTargets`, `legalAuraTargetsOf`, CR 303.4a), and triggered
    abilities (`legalTriggerTargets`, CR 603.3d)
  - CR 608.2b target recheck / fizzling: `targetsAllIllegalForSpec` and
    `sequenceAllTargetsIllegal` return `true` whenever every announced target in
    a non-empty target list is a shrouded permanent, regardless of group
    constraints or skipped optional slots)
- **CR 113.6 / 115.10a / 301.5c / 303.4f / 702.18a** (non-battlefield targeting
  and non-targeted attachment independence: `legalGraveyardCardTargets` and
  `legalStackSpellTargets` do not block cards in graveyards or spells on the
  stack that have printed shroud; and non-targeted attachment checks
  `auraObjCanEnchant`, `canAttachEquipmentTo`, and `canAttachSourceTo` do not
  consult `Game.hasShroud`).

Note on unmodeled variant & scope: **CR 702.18a** defines shroud as `"This
permanent or player can't be the target of spells or abilities"` and
**CR 702.18b** covers multiple instances on the same permanent or player.
`Mtg.Engine` models permanent-level shroud (`SimpleKeyword.shroud`,
`Game.hasShroud`, `Game.canBeTargetedBy`), whereas player-level shroud (the
`"or player"` clause) is not modeled in `Game.playerCanBeTargetedBy` (which
checks player hexproof and player protection).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, `Target`, String & Array Helpers for `Keyword.shroud` -/

private theorem simpleKeyword_beq_shroud_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.shroud) = true ↔ sk = .shroud := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem shroud_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.shroud == sk) = true ↔ sk = .shroud := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_shroud_iff (k : KeywordAbility) :
    (k == Keyword.shroud) = true ↔ k = Keyword.shroud := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.shroud) = true ↔
      KeywordAbility.simple sk = .simple .shroud
    rw [simpleKeyword_beq_shroud_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem shroud_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.shroud == k) = true ↔ k = Keyword.shroud := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.shroud == sk) = true ↔
      KeywordAbility.simple sk = .simple .shroud
    rw [shroud_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_shroud_symm (k : KeywordAbility) :
    (Keyword.shroud == k) = (k == Keyword.shroud) :=
  Bool.eq_iff_iff.mpr
    ((shroud_beq_keyword_iff k).trans (keyword_beq_shroud_iff k).symm)

private theorem objectId_beq_iff_shroud (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem playerId_beq_iff_shroud (a b : PlayerId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ PlayerId.mk r1 = PlayerId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg PlayerId.mk h, fun h => PlayerId.mk.inj h⟩

private theorem target_beq_iff_shroud (a b : Target) :
    (a == b) = true ↔ a = b := by
  cases a with
  | player p1 =>
    cases b with
    | player p2 =>
      change (p1 == p2) = true ↔ Target.player p1 = Target.player p2
      rw [playerId_beq_iff_shroud]
      exact ⟨fun h => congrArg Target.player h, fun h => Target.player.inj h⟩
    | permanent _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | permanent o1 =>
    cases b with
    | permanent o2 =>
      change (o1 == o2) = true ↔ Target.permanent o1 = Target.permanent o2
      rw [objectId_beq_iff_shroud]
      exact ⟨fun h => congrArg Target.permanent h, fun h => Target.permanent.inj h⟩
    | player _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | card o1 =>
    cases b with
    | card o2 =>
      change (o1 == o2) = true ↔ Target.card o1 = Target.card o2
      rw [objectId_beq_iff_shroud]
      exact ⟨fun h => congrArg Target.card h, fun h => Target.card.inj h⟩
    | player _ | permanent _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_target_iff_mem (ts : Array Target) (t : Target) :
    ts.contains t = true ↔ t ∈ ts := by
  rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have hxt : t = x := (target_beq_iff_shroud t x).mp hbeq
    subst hxt
    exact hx
  · intro hmem
    exact ⟨t, hmem, (target_beq_iff_shroud t t).mpr rfl⟩

private theorem list_countShroud_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.shroud) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_shroud_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .shroud =
      KeywordAbility.countSimple ks .shroud +
        if (k == Keyword.shroud) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.shroud) = true
  · simp [Keyword.shroud] at hk ⊢
    simp [hk]
  · simp [Keyword.shroud] at hk ⊢
    simp [hk]

private theorem hasShroud_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud ks = ks.toList.any (· == Keyword.shroud) := by
  unfold KeywordAbility.hasShroud KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.shroud == x) =
      (fun x : KeywordAbility => x == Keyword.shroud) := by
    funext x
    exact keyword_beq_shroud_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem hasShroud_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (a.push k) =
      (KeywordAbility.hasShroud a || (k == Keyword.shroud)) := by
  rw [hasShroud_eq_any_list, hasShroud_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countShroud_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.shroud) = false) :
    xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_shroud_eq_zero_of_not_hasShroud
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShroud ks = false) :
    KeywordAbility.countSimple ks .shroud = 0 := by
  rw [hasShroud_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countShroud_eq_zero_of_any_false h

private theorem list_countShroud_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.shroud) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.shroud) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countShroud_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.shroud) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_shroud_pos_of_hasShroud {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShroud ks = true) :
    0 < KeywordAbility.countSimple ks .shroud := by
  rw [hasShroud_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countShroud_pos_of_any_true h

private theorem list_filter_countShroud_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.shroud) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countShroud_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.shroud) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countShroud_foldl (rest.filter p) 1,
          list_countShroud_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_shroud_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .shroud ≤
      KeywordAbility.countSimple ks .shroud := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countShroud_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_shroud (s : String)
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

/-! ### 1. CR 702.18a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.18a: Canonical Oracle text name of `SimpleKeyword.shroud`. -/
theorem shroud_oracleName :
    SimpleKeyword.shroud.oracleName = "shroud" := rfl

/-- CR 702.18a: `SimpleKeyword.shroud` belongs to `SimpleKeyword.all`. -/
theorem shroud_mem_all : SimpleKeyword.shroud ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.18a: `SimpleKeyword.ofName?` parses `"shroud"` to `some .shroud`. -/
theorem shroud_ofName? :
    SimpleKeyword.ofName? "shroud" = some .shroud := by
  unfold SimpleKeyword.ofName?
  have htr : "shroud".trimAscii.copy = "shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "shroud" (by decide)
  have hlow : "shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.18a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Shroud"` to
`some .shroud`. -/
theorem shroud_ofName?_title :
    SimpleKeyword.ofName? "Shroud" = some .shroud := by
  unfold SimpleKeyword.ofName?
  have htr : "Shroud".trimAscii.copy = "Shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "Shroud" (by decide)
  have hlow : "Shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.18b: Multiple instances of shroud on the same permanent are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem shroud_not_cumulative :
    SimpleKeyword.shroud.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects leave `Keyword.shroud`
unchanged. -/
theorem applyTextChanges_shroud (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.shroud = Keyword.shroud := by
  change (if tcs.isEmpty then Keyword.shroud else _) = Keyword.shroud
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.18a: `KeywordAbility.ofSimpleName?` parses `"shroud"` to `some Keyword.shroud`. -/
theorem ofSimpleName?_shroud :
    KeywordAbility.ofSimpleName? "shroud" = some Keyword.shroud := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "shroud".trimAscii.copy = "shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "shroud" (by decide)
  have hlow : "shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.shroud_ofName?]
  rfl

/-- CR 702.18a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Shroud"` to
`some Keyword.shroud`. -/
theorem ofSimpleName?_shroud_title :
    KeywordAbility.ofSimpleName? "Shroud" = some Keyword.shroud := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Shroud".trimAscii.copy = "Shroud" :=
    trimAscii_copy_eq_self_of_no_ws_shroud "Shroud" (by decide)
  have hlow : "Shroud".map Char.toLower = "shroud" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.shroud_ofName?]
  rfl

/-- CR 702.18a: `Keyword.shroud` matches the simple keyword tag `.simple sk` if and only if
`sk = .shroud`. -/
theorem matchesTag_shroud_simple_iff (sk : SimpleKeyword) :
    Keyword.shroud.matchesTag (.simple sk) = true ↔ sk = .shroud := by
  change (SimpleKeyword.shroud == sk) = true ↔ sk = .shroud
  exact shroud_beq_simpleKeyword_iff sk

/-- CR 702.18a: `Keyword.shroud` never matches any parameterized keyword tag (including
`.param .hexproof`, contrasting CR 702.18a shroud with CR 702.11a hexproof). -/
theorem matchesTag_shroud_param (pt : ParamKeywordTag) :
    Keyword.shroud.matchesTag (.param pt) = false := rfl

/-- CR 702.18a: A keyword `kw` matches `.simple .shroud` if and only if `kw = Keyword.shroud`. -/
theorem matchesTag_eq_simple_shroud_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .shroud) = true ↔ kw = Keyword.shroud := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.shroud) = true ↔ KeywordAbility.simple sk = Keyword.shroud
    rw [simpleKeyword_beq_shroud_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.18a: Shroud is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_shroud_empty :
    KeywordAbility.expand Keyword.shroud = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects neither add nor remove shroud
from any keyword array. -/
theorem hasShroud_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasShroud ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.shroud) =
        (k == Keyword.shroud) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.shroud) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasShroud
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasShroud ks
  split
  · rfl
  · rw [hasShroud_eq_any_list, hasShroud_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.shroud) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.shroud) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.18a: Layer-3 text-changing effects preserve the exact number of
shroud instances in any keyword array. -/
theorem countSimple_applyTextChanges_shroud (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .shroud =
      KeywordAbility.countSimple ks .shroud := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.shroud) =
        (k == Keyword.shroud) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.shroud) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .shroud =
    KeywordAbility.countSimple ks .shroud
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hfn : (fun n k =>
        if HasTextChange.applyTextChanges tcs k == Keyword.shroud then n + 1 else n) =
        (fun n k => if k == Keyword.shroud then n + 1 else n) := by
      funext n k
      rw [hsingle k]
    exact congrArg (fun f => ks.toList.foldl f 0) hfn

/-! ### 2. CR 702.18b — Redundancy of Multiple Shroud Instances -/

/-- CR 702.18b: `Keyword.shroud` is non-cumulative (`isCumulative = false`). -/
theorem shroud_not_cumulative : Keyword.shroud.isCumulative = false := rfl

/-- `KeywordAbility.hasShroud ks = true` iff `Keyword.shroud ∈ ks`. -/
theorem hasShroud_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud ks = true ↔ Keyword.shroud ∈ ks := by
  rw [hasShroud_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    have heq : k = Keyword.shroud := (keyword_beq_shroud_iff k).mp hbeq
    subst heq
    exact hk
  · intro hmem
    exact ⟨Keyword.shroud, hmem, rfl⟩

/-- `KeywordAbility.countSimple ks .shroud` is positive iff `KeywordAbility.hasShroud ks = true`. -/
theorem countSimple_shroud_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .shroud ↔ KeywordAbility.hasShroud ks = true := by
  constructor
  · intro hpos
    cases hs : KeywordAbility.hasShroud ks with
    | true => rfl
    | false =>
      have hz := countSimple_shroud_eq_zero_of_not_hasShroud hs
      omega
  · exact countSimple_shroud_pos_of_hasShroud

/-- CR 702.18b: Adding `Keyword.shroud` to an array that already has shroud is a no-op. -/
theorem add_shroud_of_hasShroud {ks : Array KeywordAbility}
    (h : KeywordAbility.hasShroud ks = true) :
    KeywordAbility.add ks Keyword.shroud = ks := by
  unfold add
  have hcont : ks.contains Keyword.shroud = true := h
  simp [shroud_not_cumulative, hcont]

/-- CR 702.18b: Adding `Keyword.shroud` twice equals adding it once. -/
theorem add_shroud_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.shroud) Keyword.shroud =
      KeywordAbility.add ks Keyword.shroud := by
  apply add_shroud_of_hasShroud
  unfold add
  by_cases h : ks.contains Keyword.shroud = true
  · simp [shroud_not_cumulative, h]; exact h
  · simp only [shroud_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasShroud_iff_mem _).mpr (Array.mem_push_self)

/-- Adding `Keyword.shroud` always yields an array with `hasShroud = true`. -/
theorem add_shroud_hasShroud (ks : Array KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.add ks Keyword.shroud) = true := by
  unfold add
  by_cases h : ks.contains Keyword.shroud = true
  · simp [shroud_not_cumulative, h]; exact h
  · simp only [shroud_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasShroud_iff_mem _).mpr (Array.mem_push_self)

/-- Adding any keyword `k` gives `hasShroud = true` iff `ks` already had shroud or
`k = Keyword.shroud`. -/
theorem add_hasShroud_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasShroud ks = true ∨ k = Keyword.shroud := by
  unfold add
  split
  · rw [hasShroud_iff_mem, hasShroud_iff_mem, Array.mem_push]
    exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
  · next hskip =>
    have hcont : ks.contains k = true := by
      cases hc : ks.contains k with
      | true => rfl
      | false =>
        simp [hc] at hskip
    constructor
    · exact Or.inl
    · rintro (hks | rfl)
      · exact hks
      · exact hcont

private theorem foldl_add_hasShroud_iff (xs : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasShroud (xs.foldl add acc) = true ↔
      KeywordAbility.hasShroud acc = true ∨ Keyword.shroud ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add acc k), add_hasShroud_iff]
    constructor
    · rintro ((hacc | rfl) | hrest)
      · exact Or.inl hacc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (hacc | (rfl | hrest))
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has shroud iff either input has shroud. -/
theorem merge_hasShroud_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasShroud (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasShroud a = true ∨ KeywordAbility.hasShroud b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasShroud_iff, Array.mem_toList_iff, ← hasShroud_iff_mem]

/-- CR 702.18b: Adding `Keyword.shroud` to an array with at most one shroud instance produces
exact count `1`. -/
theorem countSimple_add_shroud_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.shroud) .shroud = 1 := by
  by_cases h : KeywordAbility.hasShroud ks = true
  · rw [add_shroud_of_hasShroud h]
    have hpos := countSimple_shroud_pos_of_hasShroud h
    omega
  · have hfalse : KeywordAbility.hasShroud ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_shroud_eq_zero_of_not_hasShroud hfalse
    have hcont : ks.contains Keyword.shroud = false := hfalse
    unfold add
    simp only [shroud_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_shroud_push, hz]
    have hbeq : (Keyword.shroud == Keyword.shroud) = true := rfl
    simp [hbeq]

/-- CR 702.18b: Adding any keyword `k` to an array with at most one shroud instance preserves
`countSimple ... .shroud ≤ 1`. -/
theorem countSimple_add_shroud_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .shroud ≤ 1 := by
  by_cases hk : (k == Keyword.shroud) = true
  · have heq : k = Keyword.shroud := (keyword_beq_shroud_iff k).mp hk
    subst heq
    rw [countSimple_add_shroud_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_shroud_push]
      have hkF : (k == Keyword.shroud) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.18b: Merging any keyword array `b` (even containing repeated shroud entries) into
an array `a` with at most one shroud instance never exceeds one shroud instance. -/
theorem countSimple_merge_shroud_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .shroud ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .shroud ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_shroud_le_one a k hle)

private theorem foldl_merge_hasShroud_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasShroud (xss.foldl merge acc) = true ↔
      KeywordAbility.hasShroud acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasShroud ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasShroud_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hsh⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hsh⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hsh⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hsh)
      · exact Or.inr ⟨ys, hys, hsh⟩

/-- `KeywordAbility.mergeAll kss` has shroud iff some input array in `kss` has shroud. -/
theorem mergeAll_hasShroud_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasShroud (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasShroud ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasShroud_iff]
  have hempty : KeywordAbility.hasShroud #[] = false := by
    simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.18b: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.shroud` instance, regardless of how many shroud entries appear across `kss`. -/
theorem countSimple_mergeAll_shroud_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .shroud ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .shroud ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .shroud ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_shroud_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.18a / 113.7a: `EventObject.hasSimpleKeyword o .shroud` agrees with
`KeywordAbility.hasShroud` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_shroud_eq_hasShroud (o : EventObject) :
    o.hasSimpleKeyword .shroud = KeywordAbility.hasShroud o.keywords := rfl

/-- CR 702.18a / 113.7a: `EventObject.hasSimpleKeyword o .shroud = true` if and only if
`Keyword.shroud ∈ o.keywords`. -/
theorem hasSimpleKeyword_shroud_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .shroud = true ↔ Keyword.shroud ∈ o.keywords :=
  KeywordAbility.hasShroud_iff_mem o.keywords

/-- CR 702.18a / 113.7a: When an `EventObject` has no `printed` override (`o.printed = none`),
synthesizing its `CardDef` via `EventObject.toCardDef` preserves shroud (neither changeling
merging nor toxic injection alters shroud). -/
theorem hasSimpleKeyword_shroud_toCardDef_none (o : EventObject)
    (hnone : o.printed = none) :
    KeywordAbility.hasShroud o.toCardDef.keywords = o.hasSimpleKeyword .shroud := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasShroud (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasShroud kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasShroud_push]
      change (KeywordAbility.hasShroud kws || false) = KeywordAbility.hasShroud kws
      exact Bool.or_false _
  have hbase :
      KeywordAbility.hasShroud
        (if o.changeling then KeywordAbility.merge o.keywords #[Keyword.changeling]
         else o.keywords) = KeywordAbility.hasShroud o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasShroud_iff]
      have hno : KeywordAbility.hasShroud #[Keyword.changeling] = false :=
        Bool.eq_false_iff.mpr fun h => by
          have hm := (KeywordAbility.hasShroud_iff_mem _).mp h
          simp [Keyword.shroud, Keyword.changeling] at hm
      simp [hno]
  unfold toCardDef
  simp only [hnone]
  rw [htoxic, hbase]
  rfl

/-- CR 702.18a / 113.7a: When an `EventObject` carries `printed = some c`,
`o.toCardDef.keywords` has shroud iff `c.keywords` has shroud. -/
theorem hasSimpleKeyword_shroud_toCardDef_some (o : EventObject) (c : CardDef)
    (hsome : o.printed = some c) :
    KeywordAbility.hasShroud o.toCardDef.keywords = KeywordAbility.hasShroud c.keywords := by
  simp [toCardDef, hsome]

end EventObject

/-! ### 3. CR 122.1b — Absence of Shroud Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters (or any other `CounterKind`) grants
`Keyword.shroud`. -/
theorem grantedKeyword?_ne_shroud (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.shroud := by
  cases k <;> simp [grantedKeyword?, Keyword.shroud]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_no_shroud (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hno : ∀ p ∈ entries, p.2 ≠ Keyword.shroud)
    (hacc : KeywordAbility.hasShroud acc = false) :
    KeywordAbility.hasShroud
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
    have hkw : kw ≠ Keyword.shroud := hno (k, kw) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.shroud :=
      fun q hq => hno q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hsh
      rw [KeywordAbility.merge_hasShroud_iff] at hsh
      rcases hsh with h1 | h2
      · rw [hacc] at h1; exact Bool.noConfusion h1
      · rw [KeywordAbility.hasShroud_iff_mem] at h2
        split at h2
        · exact hkw (Array.eq_of_mem_replicate h2).symm
        · rw [← Array.mem_toList_iff] at h2
          simp only [List.mem_singleton] at h2
          exact hkw h2.symm
    · exact hacc

/-- CR 122.1b: `keywordCounterAbilities o` never grants `Keyword.shroud` for any permanent
or counter configuration. -/
theorem keywordCounterAbilities_hasShroud_false (o : GameObject) :
    KeywordAbility.hasShroud (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  split
  · simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple]
  · rw [← Array.foldl_toList]
    have hno : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.shroud := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        intro heq
        exact CounterKind.grantedKeyword?_ne_shroud k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_no_shroud o CounterKind.keywordCounters.toList #[] hno
      (by simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple])

/-- CR 122.1b: `keywordCounterAbilities o` always has `0` shroud instances. -/
theorem keywordCounterAbilities_shroud_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .shroud = 0 :=
  countSimple_shroud_eq_zero_of_not_hasShroud (keywordCounterAbilities_hasShroud_false o)

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.shroud` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_shroud (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.shroud = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.18a: Any multiplicity of `Keyword.shroud` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_shroud_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.shroud) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepShroud (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem resolveProtStepShroud_hasShroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasShroud (resolveProtStepShroud src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasShroud acc || (k == Keyword.shroud)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasShroud
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasShroud a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasShroud_push]
        change (KeywordAbility.hasShroud a || false) = KeywordAbility.hasShroud a
        exact Bool.or_false _
  unfold resolveProtStepShroud
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.shroud) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasShroud_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasShroud_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasShroud_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => dsimp only; exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasShroud_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.shroud) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasShroud_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasShroud_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasShroud_push]; exact Bool.or_false _
  | _ => exact hasShroud_push acc _

private theorem resolveProtectionKeywords_foldl_hasShroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasShroud
        (ks.foldl (resolveProtStepShroud src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasShroud acc || ks.any (· == Keyword.shroud)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepShroud_hasShroud, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords preserves `KeywordAbility.hasShroud`. -/
theorem resolveProtectionKeywords_hasShroud (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasShroud (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasShroud ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepShroud src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasShroud]
  have hemp : KeywordAbility.hasShroud #[] = false := by
    simp [KeywordAbility.hasShroud, KeywordAbility.hasSimple]
  rw [hemp, Bool.false_or, hasShroud_eq_any_list]

private theorem resolveProtStepShroud_countSimple_shroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepShroud src cmdId? dropUnchosen acc k) .shroud =
      KeywordAbility.countSimple acc .shroud +
        if (k == Keyword.shroud) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .shroud = KeywordAbility.countSimple a .shroud := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_shroud_push]
        exact Nat.add_zero _
  unfold resolveProtStepShroud
  cases k with
  | protection q =>
    have hneq : (KeywordAbility.protection q == Keyword.shroud) = false := rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_shroud_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_shroud_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_shroud_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => dsimp only; exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_shroud_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hneq : (KeywordAbility.hexproof q? == Keyword.shroud) = false := rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_shroud_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_shroud_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_shroud_push]; exact Nat.add_zero _
  | _ => exact countSimple_shroud_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_shroud (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepShroud src cmdId? dropUnchosen) acc) .shroud =
      KeywordAbility.countSimple acc .shroud +
        ks.foldl (fun n k => if k == Keyword.shroud then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepShroud_countSimple_shroud]
    by_cases hk : (k == Keyword.shroud) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countShroud_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.shroud`. -/
theorem resolveProtectionKeywords_countSimple_shroud (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .shroud =
      KeywordAbility.countSimple ks .shroud := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepShroud src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_shroud]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.18a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded shroud status. -/
theorem baseKeywordsWithCounters_lki_hasShroud (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShroud o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasShroud o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.18a: A face-down masked non-LKI object has no shroud in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
shroud). -/
theorem baseKeywordsWithCounters_faceDown_hasShroud_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasShroud_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.18a: A face-up non-LKI object has shroud in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has shroud (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasShroud (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasShroud (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasShroud (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasShroud_iff, resolveProtectionKeywords_hasShroud,
    keywordCounterAbilities_hasShroud_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasShroud_applyTextChanges, or_false]

/-- CR 113.7a / 702.18a: On an LKI snapshot, `Game.hasShroud` evaluates directly to
`KeywordAbility.hasShroud o.printed.keywords`. -/
theorem hasShroud_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasShroud o = KeywordAbility.hasShroud o.printed.keywords := by
  unfold hasShroud hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasShroud o o.printed.keywords false

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes shroud. -/
theorem applyLayer6Removal_all_hasShroud (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasShroud (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasShroud, KeywordAbility.hasSimple]

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
shroud unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_shroud (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasShroud st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasShroud_iff_mem, KeywordAbility.hasShroud_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` removes shroud when `Keyword.shroud ∈ ks`. -/
theorem applyLayer6Removal_loseShroud_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.shroud ∈ ks) :
    KeywordAbility.hasShroud
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hsh
  rw [KeywordAbility.hasShroud_iff_mem, Array.mem_filter] at hsh
  rcases hsh with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.shroud (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f: `"loses [keywords]"` leaves shroud untouched when `Keyword.shroud ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_shroud (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.shroud ∉ ks) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasShroud st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasShroud_iff_mem, KeywordAbility.hasShroud_iff_mem,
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
        have hsk : sk = .shroud := (simpleKeyword_beq_shroud_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | outlast _ => exact Bool.noConfusion hmatch
      | reinforce _ _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.18a: Removing hexproof (`#[.hexproof none]`) in Layer 6 does not
remove shroud. -/
theorem applyLayer6Removal_loseHexproof_preserves_shroud (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasShroud
        (applyLayer6Removal trackKw isOnBf (.loseKeywords #[.hexproof none]) st).kw =
      KeywordAbility.hasShroud st.kw := by
  apply applyLayer6Removal_loseKeywords_preserves_shroud
  intro hmem
  rw [← Array.mem_toList_iff] at hmem
  simp only [List.mem_singleton] at hmem
  exact nomatch hmem

/-- CR 613.1f / 702.18b: Layer-6 ability removals never increase the count of shroud
instances. -/
theorem applyLayer6Removal_countSimple_shroud_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .shroud ≤
      KeywordAbility.countSimple st.kw .shroud := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_shroud_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_shroud_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .shroud ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains shroud grants shroud to the resulting
`Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasShroud_of_addShroud (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasShroud e.addKw = true) :
    KeywordAbility.hasShroud
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShroud_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShroud_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasShroud_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.18b: Applying any Layer-6 entry preserves the single-instance shroud
bound `countSimple ... .shroud ≤ 1`. -/
theorem applyLayer6Entry_countSimple_shroud_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .shroud ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .shroud ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_shroud_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_shroud_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_shroud_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_shroud_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasShroud`. -/
theorem evalLayer6Fast_hasShroud_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasShroud (g.evalLayer6Fast o).kw =
      KeywordAbility.hasShroud (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasShroud (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed shroud. -/
theorem mkLayer6InitState_masked_hasShroud (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShroud
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasShroud, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasShroud bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasShroud (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasShroud
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasShroud bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasShroud]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasShroud_applyTextChanges]

/-- CR 613.1f / 702.18b: `mkLayer6InitState` produces at most as many shroud instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_shroud_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .shroud ≤
      KeywordAbility.countSimple bc.keywords .shroud := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_shroud]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_shroud]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.18b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of shroud instances. -/
theorem finalizeLayer6State_countSimple_shroud_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .shroud ≤
      KeywordAbility.countSimple st.kw .shroud := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_shroud_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_shroud_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_shroud_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.18b: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .shroud ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_shroud_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .shroud ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_shroud_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.18b: `runLayer6Entries` preserves `countSimple ... .shroud ≤ 1` whenever
`initState` has at most one shroud instance and `finalize` does not increase shroud count. -/
theorem runLayer6Entries_countSimple_shroud_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .shroud ≤
      KeywordAbility.countSimple s.kw .shroud)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .shroud ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .shroud ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_shroud_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_shroud_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.18b: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
shroud instance on any object whose base card (or LKI snapshot) has at most one printed
shroud instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous
effects in `g`. -/
theorem evalLayer6Aux_countSimple_shroud_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .shroud ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .shroud ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_shroud]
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
      apply runLayer6Entries_countSimple_shroud_le_one
      · intro s
        exact finalizeLayer6State_countSimple_shroud_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_shroud_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.18b / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.shroud`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance
(`hle`). -/
theorem evalLayer6Fast_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .shroud ≤ 1 :=
  evalLayer6Aux_countSimple_shroud_le_one g false .full 2 o hle

/-- CR 702.18b / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.shroud` instance
whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance (`hle`). -/
theorem evalLayer6_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .shroud ≤ 1 :=
  evalLayer6Aux_countSimple_shroud_le_one g true .full 2 o hle

/-- CR 702.18b / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.shroud`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed shroud instance
(`hle`). -/
theorem currentKeywords_shroud_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shroud ≤ 1 :=
  evalLayer6Aux_countSimple_shroud_le_one g false .keywords 2 o hle

/-- CR 702.18b / 613.1f: Exact shroud-instance count in `Game.currentKeywords g o` (`1` if
`g.hasShroud o = true` and `0` if `g.hasShroud o = false`) whenever `o`'s base card (or LKI
snapshot) has at most one printed shroud instance (`hle`). -/
theorem currentKeywords_shroud_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .shroud ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .shroud =
      if g.hasShroud o then 1 else 0 := by
  have hbound := currentKeywords_shroud_count_le_one g o hle
  cases hsh : g.hasShroud o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .shroud :=
      (KeywordAbility.countSimple_shroud_pos_iff _).mpr hsh
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_shroud_eq_zero_of_not_hasShroud hsh

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 shroud status of `o`
(`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasShroud_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .shroud = KeywordAbility.hasShroud (g.evalLayer6Fast o).kw :=
  rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on shroud. -/
theorem snapshot_hasShroud_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .shroud = KeywordAbility.hasShroud (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasShroud_eq_evalLayer6 g o

/-! ### 5. CR 702.18a / 115.1 / 702.11b / 102.3 — Direct Permanent Targeting Prohibition -/

/-- CR 702.18a / 115.1: A permanent with shroud cannot be targeted by any player (`caster`)
from any source (`sourceId`, whether `none` or `some sid`). -/
theorem canBeTargetedBy_false_of_hasShroud (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none)
    (hsh : g.hasShroud o = true) :
    g.canBeTargetedBy caster o sourceId = false := by
  unfold canBeTargetedBy
  simp [hsh]

/-- CR 702.18a / 115.1: Any permanent that can legally be targeted via `Game.canBeTargetedBy`
does not have shroud. -/
theorem canBeTargetedBy_true_implies_not_hasShroud (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (htgt : g.canBeTargetedBy caster o sourceId = true) :
    g.hasShroud o = false := by
  cases hsh : g.hasShroud o with
  | false => rfl
  | true =>
    rw [canBeTargetedBy_false_of_hasShroud g caster o sourceId hsh] at htgt
    exact Bool.noConfusion htgt

/-- CR 702.18a / 702.11b: Even a permanent's own controller cannot target it while it has
shroud (contrasting with Hexproof CR 702.11b, which permits targeting by the controller). -/
theorem canBeTargetedBy_false_of_hasShroud_controller (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (_hctrl : g.controlledBy o caster = true)
    (hsh : g.hasShroud o = true) :
    g.canBeTargetedBy caster o sourceId = false :=
  canBeTargetedBy_false_of_hasShroud g caster o sourceId hsh

/-- CR 702.18a / 702.11b / 102.3: Even a teammate of a permanent's controller
cannot target it while it has shroud (contrasting with Hexproof CR 702.11b / 102.3,
where teammates are not opponents). -/
theorem canBeTargetedBy_false_of_hasShroud_teammate (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (_hteam : (g.controllerOf o).any (g.areTeammates · caster) = true)
    (hsh : g.hasShroud o = true) :
    g.canBeTargetedBy caster o sourceId = false :=
  canBeTargetedBy_false_of_hasShroud g caster o sourceId hsh

/-- CR 702.18a / 115.1: Exact conjunct decomposition of `Game.canBeTargetedBy`, separating
`!g.hasShroud o` from the hexproof and protection/source-restriction conjuncts. -/
theorem canBeTargetedBy_shroud_clause_iff (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none) :
    g.canBeTargetedBy caster o sourceId = true ↔
      g.hasShroud o = false ∧
      let src? := g.targetingSourceObject? sourceId
      let srcBlocked :=
        match src? with
        | some src =>
          let isAb :=
            src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
              src.zone != .stack
          g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
        | none => (g.effectiveKeywords o).contains (.protection .everything)
      (!g.hasHexproofFrom o src? || g.controlledBy o caster ||
        (g.controllerOf o).any (g.areTeammates · caster)) = true ∧
      srcBlocked = false := by
  unfold canBeTargetedBy
  dsimp only
  simp [Bool.and_eq_true, and_assoc]
  intro _ _
  rfl

/-- CR 702.18a / 115.1: When a permanent lacks shroud (`g.hasShroud o = false`),
`Game.canBeTargetedBy` reduces purely to the hexproof and protection/source-restriction
conjuncts. -/
theorem canBeTargetedBy_eq_of_no_shroud (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none)
    (hno : g.hasShroud o = false) :
    g.canBeTargetedBy caster o sourceId =
      let src? := g.targetingSourceObject? sourceId
      let srcBlocked :=
        match src? with
        | some src =>
          let isAb :=
            src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
              src.zone != .stack
          g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
        | none => (g.effectiveKeywords o).contains (.protection .everything)
      (!g.hasHexproofFrom o src? || g.controlledBy o caster ||
        (g.controllerOf o).any (g.areTeammates · caster)) && !srcBlocked := by
  unfold canBeTargetedBy
  simp only [hno, Bool.not_false, Bool.true_and]
  rfl

/-! ### 6. CR 702.18a / 115.1 / 115.4 / 303.4a / 601.2c / 603.3d / 608.2b — Target Collection & Fizzling -/

private theorem findObject?_mem_objects (g : Game) (id : ObjectId) (o : GameObject)
    (h : g.findObject? id = some o) : o ∈ g.objects := by
  unfold findObject? at h
  cases hidx : g.findObjectIdx? id with
  | none =>
    simp [hidx] at h
  | some i =>
    simp only [hidx] at h
    exact Array.mem_of_getElem? h

/-- Every phased-in permanent in `g.battlefield` belongs to `g.objects`. -/
theorem battlefield_mem_objects (g : Game) {o : GameObject} (hbf : o ∈ g.battlefield) :
    o ∈ g.objects := by
  unfold battlefield at hbf
  have hz : o ∈ g.zoneObjects .battlefield := (Array.mem_filter.mp hbf).1
  unfold zoneObjects at hz
  dsimp only at hz
  split at hz
  · split at hz
    · obtain ⟨id, _, hres⟩ := Array.mem_filterMap.mp hz
      cases hfind : g.findObject? id with
      | none => simp [hfind] at hres
      | some obj =>
        simp only [hfind] at hres
        split at hres
        · simp only [Option.some.injEq] at hres
          subst hres
          exact findObject?_mem_objects g id obj hfind
        · simp at hres
    · exact (Array.mem_filter.mp hz).1
  · exact (Array.mem_filter.mp hz).1

/-- Under `DistinctObjectIds g.objects`, any battlefield permanent with the same `ObjectId` as
a given battlefield permanent `o` is equal to `o`. -/
private theorem battlefield_eq_of_distinctIds {g : Game}
    (hdist : DistinctObjectIds g.objects) {o x : GameObject}
    (ho : o ∈ g.battlefield) (hx : x ∈ g.battlefield) (hid : x.id = o.id) :
    x = o := by
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects g hx) with ⟨i, hi, rfl⟩
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects g ho) with ⟨j, hj, rfl⟩
  have hij : i = j := hdist i j hi hj hid
  subst hij
  rfl

/-- Exact membership characterization of `Game.legalPermanentTargets`. -/
theorem mem_legalPermanentTargets_iff (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (t : Target) :
    t ∈ g.legalPermanentTargets caster pred sourceId ↔
      ∃ o ∈ g.battlefield, pred o = true ∧ g.canBeTargetedBy caster o sourceId = true ∧
        t = Target.permanent o.id := by
  unfold legalPermanentTargets
  rw [Array.mem_map]
  constructor
  · rintro ⟨o, hfilt, rfl⟩
    rcases Array.mem_filter.mp hfilt with ⟨hbf, hand⟩
    rcases Bool.and_eq_true_iff.mp hand with ⟨hpred, htgt⟩
    exact ⟨o, hbf, hpred, htgt, rfl⟩
  · rintro ⟨o, hbf, hpred, htgt, rfl⟩
    refine ⟨o, Array.mem_filter.mpr ⟨hbf, Bool.and_eq_true_iff.mpr ⟨hpred, htgt⟩⟩, rfl⟩

/-- CR 702.18a / 115.1: Every `Target.permanent tid` returned by `Game.legalPermanentTargets`
witnesses a battlefield permanent with `o.id = tid`, `pred o = true`, `g.hasShroud o = false`,
and `g.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalPermanentTargets_implies_not_hasShroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hmem : Target.permanent tid ∈ g.legalPermanentTargets caster pred sourceId) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ pred o = true ∧
      g.hasShroud o = false ∧ g.canBeTargetedBy caster o sourceId = true := by
  rcases (mem_legalPermanentTargets_iff g caster pred sourceId (Target.permanent tid)).mp hmem with
    ⟨o, hbf, hpred, htgt, heq⟩
  have hid : o.id = tid := (Target.permanent.inj heq).symm
  exact ⟨o, hbf, hid, hpred, canBeTargetedBy_true_implies_not_hasShroud g caster o sourceId htgt,
    htgt⟩

/-- CR 702.18a / 115.1: If every battlefield permanent with id `tid` has shroud, then
`Target.permanent tid` is not in `Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_hasShroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalPermanentTargets caster pred sourceId := by
  intro hmem
  rcases mem_legalPermanentTargets_implies_not_hasShroud g caster pred sourceId tid hmem with
    ⟨o, hbf, hid, _, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1: Under `DistinctObjectIds g.objects`, a shrouded battlefield permanent
`o` never appears as `Target.permanent o.id` in `Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_distinctIds_hasShroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    Target.permanent o.id ∉ g.legalPermanentTargets caster pred sourceId := by
  apply not_mem_legalPermanentTargets_of_hasShroud
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- Predicate satisfied by every target `t` whose permanent targets all come from
shroud-free targetable battlefield permanents. -/
private def PermanentTargetNotShroud (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (t : Target) : Prop :=
  ∀ tid, t = Target.permanent tid →
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true

private theorem pushUniqueTarget_preserves {P : Target → Prop}
    {acc : Array Target} {t : Target}
    (hacc : ∀ x ∈ acc, P x) (ht : P t) :
    ∀ x ∈ (if acc.contains t then acc else acc.push t), P x := by
  split
  · exact hacc
  · intro x hx
    rcases Array.mem_push.mp hx with h1 | rfl
    · exact hacc x h1
    · exact ht

private theorem foldl_pushUniqueTarget_preserves {P : Target → Prop}
    (xs : List Target) (acc : Array Target)
    (hacc : ∀ x ∈ acc, P x) (hxs : ∀ x ∈ xs, P x) :
    ∀ x ∈ xs.foldl (fun a t => if a.contains t then a else a.push t) acc, P x := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (pushUniqueTarget_preserves hacc (hxs t List.mem_cons_self))
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private theorem legalPlayerTargets_permanent_not_shroud (g : Game) (caster : PlayerId)
    (ps : Array Player) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPlayerTargets caster ps sourceId,
      PermanentTargetNotShroud g caster sourceId t := by
  intro t ht tid hEq
  unfold legalPlayerTargets playerTargets at ht
  rcases Array.mem_map.mp ht with ⟨pl, _, hmap⟩
  rw [← hmap] at hEq
  exact nomatch hEq

private theorem legalPermanentTargets_permanent_not_shroud (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPermanentTargets caster pred sourceId,
      PermanentTargetNotShroud g caster sourceId t := by
  intro t ht tid hEq
  subst hEq
  rcases mem_legalPermanentTargets_implies_not_hasShroud g caster pred sourceId tid ht with
    ⟨o, hbf, hid, _, hno, htgt⟩
  exact ⟨o, hbf, hid, hno, htgt⟩

private theorem legalGraveyardCardTargets_no_permanent (g : Game) (p : PlayerId)
    (pred : GameObject → Bool) {t : Target}
    (ht : t ∈ g.legalGraveyardCardTargets p pred) (tid : ObjectId) :
    t ≠ Target.permanent tid := by
  unfold legalGraveyardCardTargets at ht
  rcases Array.mem_filterMap.mp ht with ⟨id, _, hres⟩
  cases hfind : g.findObject? id with
  | none => simp [hfind] at hres
  | some o =>
    simp only [hfind] at hres
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      exact Target.noConfusion
    · simp at hres

private theorem foldl_append_preserves {α : Type} {P : α → Prop}
    (xs : List α) (f : α → Array α) (acc : Array α)
    (hacc : ∀ y ∈ acc, P y) (hf : ∀ x ∈ xs, ∀ y ∈ f x, P y) :
    ∀ y ∈ xs.foldl (fun a x => a ++ f x) acc, P y := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    refine ih (acc ++ f x) ?_ (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    intro y hy
    rcases Array.mem_append.mp hy with h1 | h2
    · exact hacc y h1
    · exact hf x List.mem_cons_self y h2

private theorem foldl_append_preserves_gen {α β : Type} {P : β → Prop}
    (xs : List α) (f : α → Array β) (acc : Array β)
    (hacc : ∀ y ∈ acc, P y) (hf : ∀ x ∈ xs, ∀ y ∈ f x, P y) :
    ∀ y ∈ xs.foldl (fun a x => a ++ f x) acc, P y := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    refine ih (acc ++ f x) ?_ (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    intro y hy
    rcases Array.mem_append.mp hy with h1 | h2
    · exact hacc y h1
    · exact hf x List.mem_cons_self y h2

private theorem card_of_ite_some {c : Bool} {oid : ObjectId} {t : Target}
    (h : (if c then some (Target.card oid) else none) = some t) (tid : ObjectId) :
    t ≠ Target.permanent tid := by
  cases c <;> simp at h
  subst h
  exact Target.noConfusion

private theorem card_of_stackAbility_filter {c1 c2 : Bool} {opt : Option GameObject}
    {p : GameObject → Bool} {oid : ObjectId} {t : Target}
    (h : (if c1 then
            if c2 then some (Target.card oid)
            else match opt with
              | some src => if p src then some (Target.card oid) else none
              | none => none
          else none) = some t) (tid : ObjectId) :
    t ≠ Target.permanent tid := by
  cases c1 with
  | false => simp at h
  | true =>
    cases c2 with
    | true => simp at h; subst h; exact Target.noConfusion
    | false =>
      cases opt with
      | none => simp at h
      | some src =>
        cases hp : p src <;> simp [hp] at h
        subst h
        exact Target.noConfusion

private theorem array_foldl_pushUniqueTarget_zones {α : Type} {P : Target → Prop}
    (xs : Array α) (f : α → Array Target)
    (hf : ∀ x ∈ xs, ∀ t ∈ f x, P t) :
    ∀ t ∈ xs.foldl
      (fun acc x => (f x).foldl (fun a t => if a.contains t then a else a.push t) acc) #[],
      P t := by
  rw [← Array.foldl_toList]
  suffices ∀ (ls : List α) (acc : Array Target),
      (∀ y ∈ acc, P y) → (∀ x ∈ ls, ∀ t ∈ f x, P t) →
      ∀ t ∈ ls.foldl (fun acc x => (f x).foldl (fun a t => if a.contains t then a else a.push t) acc) acc,
        P t by
    exact this xs.toList #[] (fun y hy => by simp at hy)
      (fun x hx => hf x (Array.mem_toList_iff.mp hx))
  intro ls
  induction ls with
  | nil => intro acc hacc _; exact hacc
  | cons x rest ih =>
    intro acc hacc hls
    simp only [List.foldl_cons]
    apply ih
    · rw [← Array.foldl_toList]
      exact foldl_pushUniqueTarget_preserves (f x).toList acc hacc
        (fun t ht => hls x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    · exact fun y hy => hls y (List.mem_cons_of_mem _ hy)

private theorem legalTargetsForDomain_aux (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId)
    (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) :
    ∀ (n : Nat) (domain : TargetDomain), sizeOf domain ≤ n →
      ∀ t ∈ g.legalTargetsForDomain caster domain sourceId stackSelfId
          priorTargetSlots chosenXOverride,
        PermanentTargetNotShroud g caster sourceId t := by
  intro n
  induction n with
  | zero =>
    intro domain hle
    have hpos : 0 < sizeOf domain := by cases domain <;> simp <;> omega
    omega
  | succ m ih =>
    intro domain hle
    cases domain with
    | anyOf ds =>
      unfold legalTargetsForDomain
      dsimp only
      rw [← Array.foldl_toList]
      have hfold : ∀ (ls : List { d : TargetDomain // d ∈ ds }) (acc : Array Target),
          (∀ x ∈ acc, PermanentTargetNotShroud g caster sourceId x) →
          ∀ x ∈ ls.foldl (fun acc ⟨d, _⟩ =>
            (g.legalTargetsForDomain caster d sourceId stackSelfId
              priorTargetSlots chosenXOverride).foldl
              (fun a t => if a.contains t then a else a.push t) acc) acc,
            PermanentTargetNotShroud g caster sourceId x := by
        intro ls
        induction ls with
        | nil => intro acc hacc; exact hacc
        | cons hd rest ihr =>
          intro acc hacc
          rcases hd with ⟨d, hdMem⟩
          simp only [List.foldl_cons]
          apply ihr
          rw [← Array.foldl_toList]
          apply foldl_pushUniqueTarget_preserves _ acc hacc
          have hsz : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
            have h1 : sizeOf d < sizeOf ds := Array.sizeOf_lt_of_mem hdMem
            simp only [TargetDomain.anyOf.sizeOf_spec]
            omega
          intro x hx
          exact ih d (by omega) x (Array.mem_toList_iff.mp hx)
      exact hfold ds.attach.toList #[] (fun x hx => by simp at hx)
    | player pf =>
      unfold legalTargetsForDomain
      exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId
    | anyTarget rp =>
      unfold legalTargetsForDomain
      cases rp with
      | any =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId t h1
        · exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t h2
      | otherThan ref =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId t h1
        · exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t h2
      | filtered objPred pf =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_permanent_not_shroud g caster _ sourceId t h1
        · exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t h2
    | stackAbility ctrl srcPred kind singleOnly =>
      unfold legalTargetsForDomain
      intro t ht tid hEq
      rcases Array.mem_filterMap.mp ht with ⟨e, _, hres⟩
      cases hfind : g.findObject? e.objectId with
      | none => simp [hfind] at hres
      | some o =>
        simp only [hfind] at hres
        exact absurd hEq (card_of_stackAbility_filter hres tid)
    | object zs pred =>
      unfold legalTargetsForDomain
      intro t ht
      dsimp only at ht
      refine array_foldl_pushUniqueTarget_zones zs.zones _ ?_ t ht
      intro zk _ t htArr
      cases zk with
      | battlefield =>
        exact legalPermanentTargets_permanent_not_shroud g caster _ sourceId t htArr
      | stack =>
        intro tid hEq
        rcases Array.mem_filterMap.mp htArr with ⟨e, _, hres⟩
        cases hfind : g.findObject? e.objectId with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact absurd hEq (card_of_ite_some hres tid)
      | graveyard =>
        rw [← Array.foldl_toList] at htArr
        exact foldl_append_preserves_gen _ _ #[] (fun x hx => by simp at hx)
          (fun pid _ y hy tid hEq => absurd hEq (legalGraveyardCardTargets_no_permanent g pid _ hy tid))
          t htArr
      | hand =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy tid hEq
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact absurd hEq (card_of_ite_some hres tid)
      | library =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy tid hEq
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact absurd hEq (card_of_ite_some hres tid)
      | exile =>
        intro tid hEq
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact absurd hEq (card_of_ite_some hres tid)
      | command =>
        intro tid hEq
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact absurd hEq (card_of_ite_some hres tid)
      | ante | outside =>
        simp at htArr

/-- CR 702.18a / 115.1 / 115.4: For ANY `TargetDomain` (`.player`, `.anyTarget`,
`.stackAbility`, `.object`, or `.anyOf`), every `Target.permanent tid` returned by
`Game.legalTargetsForDomain` corresponds to a battlefield permanent with `o.id = tid`,
`g.hasShroud o = false`, and `g.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalTargetsForDomain_permanent_implies_not_hasShroud (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true :=
  legalTargetsForDomain_aux g caster sourceId stackSelfId priorTargetSlots chosenXOverride
    (sizeOf domain) domain (Nat.le_refl _) (Target.permanent tid) hmem tid rfl

/-- CR 702.18a / 115.1 / 115.4: If every battlefield permanent with id `tid` has shroud, then
`Target.permanent tid` never belongs to `Game.legalTargetsForDomain` for any `TargetDomain`. -/
theorem not_mem_legalTargetsForDomain_permanent_of_hasShroud (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForDomain_permanent_implies_not_hasShroud g caster domain sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1 / 115.4: Under `DistinctObjectIds g.objects`, a shrouded battlefield
permanent `o` is never returned as `Target.permanent o.id` by `Game.legalTargetsForDomain`. -/
theorem not_mem_legalTargetsForDomain_permanent_of_distinctIds_hasShroud (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    Target.permanent o.id ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  apply not_mem_legalTargetsForDomain_permanent_of_hasShroud
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- CR 702.18a / 115.1: Every `Target.permanent tid` returned by `Game.legalTargetsForSlot`
corresponds to a battlefield permanent without shroud. -/
theorem mem_legalTargetsForSlot_permanent_implies_not_hasShroud (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true := by
  unfold legalTargetsForSlot at hmem
  dsimp only at hmem
  cases honly : slot.onlyIf? with
  | none =>
    simp only [honly] at hmem
    exact mem_legalTargetsForDomain_permanent_implies_not_hasShroud g caster _ sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem
  | some cond =>
    simp only [honly] at hmem
    split at hmem
    · simp at hmem
    · exact mem_legalTargetsForDomain_permanent_implies_not_hasShroud g caster _ sourceId
        stackSelfId priorTargetSlots chosenXOverride tid hmem

/-- CR 702.18a / 115.1: If every battlefield permanent with id `tid` has shroud, then
`Target.permanent tid` never belongs to `Game.legalTargetsForSlot`. -/
theorem not_mem_legalTargetsForSlot_permanent_of_hasShroud (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster slot sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1: `contains (Target.permanent tid)` on `Game.legalTargetsForSlot` is
`false` whenever every battlefield permanent with id `tid` has shroud. -/
theorem legalTargetsForSlot_contains_permanent_false_of_hasShroud (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.permanent tid) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  exact not_mem_legalTargetsForSlot_permanent_of_hasShroud g caster slot sourceId stackSelfId
    priorTargetSlots chosenXOverride tid hsh ((array_contains_target_iff_mem _ _).mp hcont)

private theorem cands_of_slot_permanent_not_shroud (g : Game) (caster : PlayerId)
    (slot : TargetSlot) (sourceId stackSelfId : Option ObjectId)
    (priorSlots : Array (Array Target)) (chosenXOverride : Option Nat) :
    ∀ t ∈ (let raw := g.legalTargetsForSlot caster slot sourceId stackSelfId priorSlots chosenXOverride
           match slot.groupConstraint? with
           | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
           | none => raw),
      PermanentTargetNotShroud g caster sourceId t := by
  intro t ht tid hEq
  subst hEq
  cases hgc : slot.groupConstraint? with
  | none =>
    simp only [hgc] at ht
    exact mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster slot sourceId
      stackSelfId priorSlots chosenXOverride tid ht
  | some gc =>
    simp only [hgc] at ht
    exact mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster slot sourceId
      stackSelfId priorSlots chosenXOverride tid (Array.mem_filter.mp ht).1

private theorem list_forIn_opt_unit_preserves {α β : Type} {P : β → Prop}
    (xs : List α)
    (f : α → Option (Option β) × Unit → Id (ForInStep (Option (Option β) × Unit)))
    (hf : ∀ x ∈ xs,
      match (f x (none, ())).run with
      | .done (some (some b), ()) => P b
      | .done (some none, ()) => True
      | .done (none, ()) => True
      | .yield (none, ()) => True
      | .yield (some _, ()) => False)
    (ans : β)
    (hres : (forIn (m := Id) xs (none, ()) f).run.fst = some (some ans)) : P ans := by
  induction xs with
  | nil =>
    simp only [List.forIn_nil, Id.run_pure] at hres
    cases hres
  | cons hd rest ih =>
    simp only [List.forIn_cons] at hres
    rw [Id.run_bind] at hres
    have hhd := hf hd List.mem_cons_self
    cases hstep : (f hd (none, ())).run with
    | done st =>
      rw [hstep] at hhd hres
      rcases st with ⟨o, u⟩
      cases u
      cases o with
      | none =>
        simp only [Id.run_pure] at hres
        cases hres
      | some r =>
        cases r with
        | none =>
          simp only [Id.run_pure] at hres
          cases hres
        | some b =>
          simp only [Id.run_pure, Option.some.injEq] at hres
          subst hres
          exact hhd
    | yield st =>
      rw [hstep] at hhd hres
      rcases st with ⟨o, u⟩
      cases u
      cases o with
      | some _ => exact False.elim hhd
      | none =>
        exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hres

private theorem list_forIn_pushUniqueTarget_preserves {α : Type} {P : Target → Prop}
    (pushFn : Array Target → Target → Array Target)
    (hpush : ∀ acc t, (∀ z ∈ acc, P z) → P t → ∀ z ∈ pushFn acc t, P z)
    (xs : List α) (f : α → Target) (init : Array Target)
    (hinit : ∀ y ∈ init, P y) (hf : ∀ x ∈ xs, P (f x)) :
    ∀ y ∈ (forIn (m := Id) xs init fun (x : α) (acc : Array Target) =>
      pure (ForInStep.yield (pushFn acc (f x)))).run,
      P y := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.forIn_cons, pure_bind]
    exact ih _ (hpush init (f x) hinit (hf x List.mem_cons_self))
      (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem list_forIn_nested_pushUniqueTarget_preserves {α : Type} {P : Target → Prop}
    (pushFn : Array Target → Target → Array Target)
    (hpush : ∀ acc t, (∀ z ∈ acc, P z) → P t → ∀ z ∈ pushFn acc t, P z)
    (xs : List α) (f : α → Array Target) (init : Array Target)
    (hinit : ∀ y ∈ init, P y) (hf : ∀ x ∈ xs, ∀ t ∈ f x, P t) :
    ∀ y ∈ (forIn (m := Id) xs init fun (x : α) (acc : Array Target) => do
      let __s ← forIn (m := Id) (f x) acc fun (t : Target) (__s : Array Target) =>
        pure (ForInStep.yield (pushFn __s t))
      pure (ForInStep.yield __s)).run,
      P y := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.forIn_cons]
    rw [Id.run_bind]
    have hinner :
        ∀ y ∈ (forIn (m := Id) (f x) init fun (t : Target) (acc : Array Target) =>
          pure (ForInStep.yield (pushFn acc t))).run,
          P y := by
      rw [← Array.forIn_toList]
      exact list_forIn_pushUniqueTarget_preserves pushFn hpush (f x).toList id init hinit
        (fun t ht => hf x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    exact ih _ hinner (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem forIn_two_stage_pushUniqueTarget_preserves {P : Target → Prop}
    {n : Nat} {f : Nat → Array Target} {pushFn : Array Target → Target → Array Target}
    {ans : Array (Nat × Target)} {y : Target}
    (hmem : y ∈ (do
      let __s ← forIn (m := Id) [:n] #[] fun (si : Nat) (__s : Array Target) => do
        let __s ← forIn (m := Id) (f si) __s fun (t : Target) (__s : Array Target) =>
          pure (ForInStep.yield (pushFn __s t))
        pure (ForInStep.yield __s)
      let __s ← forIn (m := Id) ans __s fun (x : Nat × Target) (__s : Array Target) =>
        pure (ForInStep.yield (pushFn __s x.snd))
      pure __s).run)
    (hpush : ∀ acc t, (∀ z ∈ acc, P z) → P t → ∀ z ∈ pushFn acc t, P z)
    (hf : ∀ (si : Nat), ∀ t ∈ f si, P t)
    (hans : ∀ p ∈ ans, P p.2) : P y := by
  rw [Id.run_bind] at hmem
  have h1 : ∀ z ∈ (forIn (m := Id) [:n] #[] fun (si : Nat) (__s : Array Target) => do
      let __s ← forIn (m := Id) (f si) __s fun (t : Target) (__s : Array Target) =>
        pure (ForInStep.yield (pushFn __s t))
      pure (ForInStep.yield __s)).run, P z := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    exact list_forIn_nested_pushUniqueTarget_preserves pushFn hpush _ f #[]
      (fun z hz => by simp at hz)
      (fun si _ t ht => hf si t ht)
  rw [← Array.forIn_toList] at hmem
  exact list_forIn_pushUniqueTarget_preserves pushFn hpush ans.toList Prod.snd _ h1
    (fun p hp => hans p (Array.mem_toList_iff.mp hp)) y hmem

private theorem foldl_append_arrays_preserves {α : Type} {P : α → Prop}
    (xs : List (Array α)) (acc : Array α)
    (hacc : ∀ y ∈ acc, P y) (hxs : ∀ a ∈ xs, ∀ y ∈ a, P y) :
    ∀ y ∈ xs.foldl (· ++ ·) acc, P y := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a rest ih =>
    simp only [List.foldl_cons]
    refine ih (acc ++ a) ?_ (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
    intro y hy
    rcases Array.mem_append.mp hy with h1 | h2
    · exact hacc y h1
    · exact hxs a List.mem_cons_self y h2

private theorem staticSlotCands_preserves (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool) :
    ∀ (si : Nat), ∀ t ∈ (spec'.slots.map fun s =>
      if mentions s then #[]
      else
        let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
        match s.groupConstraint? with
        | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
        | none => raw)[si]?.getD #[],
      PermanentTargetNotShroud g caster sourceId t := by
  intro si t ht
  cases hget : spec'.slots[si]? with
  | none =>
    simp [Array.getElem?_map, hget] at ht
  | some s =>
    simp only [Array.getElem?_map, hget, Option.map_some, Option.getD_some] at ht
    split at ht
    · simp at ht
    · exact cands_of_slot_permanent_not_shroud g caster s sourceId stackSelfId #[]
        chosenXOverride t ht

private theorem candsForSlot_preserves (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool)
    (staticSlotCands : Array (Array Target))
    (hstat : ∀ (si : Nat), ∀ t ∈ staticSlotCands[si]?.getD #[], PermanentTargetNotShroud g caster sourceId t) :
    ∀ (si : Nat) (prior : Array (Array Target)), ∀ t ∈ (match spec'.slots[si]? with
      | none => #[]
      | some s =>
        if !mentions s then staticSlotCands[si]?.getD #[]
        else
          let raw := g.legalTargetsForSlot caster s sourceId stackSelfId prior chosenXOverride
          match s.groupConstraint? with
          | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
          | none => raw),
      PermanentTargetNotShroud g caster sourceId t := by
  intro si prior t ht
  cases hget : spec'.slots[si]? with
  | none => simp [hget] at ht
  | some s =>
    simp only [hget] at ht
    split at ht
    · exact hstat si t ht
    · exact cands_of_slot_permanent_not_shroud g caster s sourceId stackSelfId prior
        chosenXOverride t ht

private theorem legalTargetsForSpec_go_preserves {P : Target → Prop}
    (g : Game) (caster : PlayerId) (sourceId : Option ObjectId) (spec' : TargetSpec)
    (staticSlotCands : Array (Array Target))
    (candsForSlot : Nat → Array (Array Target) → Array Target)
    (bucketChosen : Array (Nat × Target) → Array (Array Target))
    (totalPos : Nat) (distinctGrps : Array (Array Nat))
    (rawConstraintGrps : Array (GroupTargetConstraint × Array Nat))
    (hstat : ∀ (si : Nat), ∀ t ∈ staticSlotCands[si]?.getD #[], P t)
    (hcands : ∀ (si : Nat) (prior : Array (Array Target)), ∀ t ∈ candsForSlot si prior, P t)
    (fuel : Nat) (pos : Nat) (chosen : Array (Nat × Target))
    (prevSym? : Option (Nat × Nat × Array Target × Nat))
    (ans : Array (Nat × Target))
    (hch : ∀ p ∈ chosen, P p.2)
    (hres : legalTargetsForSpec.go g caster sourceId spec' staticSlotCands candsForSlot
      bucketChosen totalPos distinctGrps rawConstraintGrps fuel pos chosen prevSym? = some ans) :
    ∀ p ∈ ans, P p.2 := by
  induction fuel generalizing pos chosen prevSym? ans with
  | zero =>
    unfold legalTargetsForSpec.go at hres
    cases hres
  | succ f ihf =>
    unfold legalTargetsForSpec.go at hres
    dsimp only at hres
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      exact hch
    · split at hres
      · next hskip =>
        simp only [Option.some.injEq] at hres
        subst hres
        split at hskip
        · exact ihf _ chosen none _ hch hskip
        · cases hskip
      · have hcur : ∀ (b : Bool), ∀ t ∈ (if b = true then
            candsForSlot (spec'.slotIndexOfPos pos) (bucketChosen chosen)
          else staticSlotCands[spec'.slotIndexOfPos pos]?.getD #[]), P t := by
          intro b t ht
          cases b with
          | false => exact hstat (spec'.slotIndexOfPos pos) t ht
          | true => exact hcands (spec'.slotIndexOfPos pos) (bucketChosen chosen) t ht
        rw [Id.run_bind] at hres
        rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hres
        split at hres
        · next r hloop =>
          cases r with
          | none =>
            simp only [Id.run_pure] at hres
            cases hres
          | some b =>
            simp only [Id.run_pure, Option.some.injEq] at hres
            subst hres
            refine list_forIn_opt_unit_preserves (P := fun a => ∀ p ∈ a, P p.2) _ _ ?_ b hloop
            intro idx _
            split
            · next ansStep hstep =>
              split at hstep
              · next t hget =>
                split at hstep
                · split at hstep
                  · next subAns hrec =>
                    simp only [Id.run_pure, ForInStep.done.injEq, Prod.mk.injEq,
                      Option.some.injEq] at hstep
                    rcases hstep with ⟨rfl, _⟩
                    refine ihf (pos + 1) (chosen.push (pos, t)) _ subAns ?_ hrec
                    intro p hp
                    rcases Array.mem_push.mp hp with hpOld | rfl
                    · exact hch p hpOld
                    · exact hcur _ t (Array.mem_of_getElem? hget)
                  · simp only [Id.run_pure] at hstep; cases hstep
                · simp only [Id.run_pure] at hstep; cases hstep
              · simp only [Id.run_pure] at hstep; cases hstep
            · trivial
            · trivial
            · trivial
            · next val hstep =>
              split at hstep
              · split at hstep
                · split at hstep
                  · simp only [Id.run_pure] at hstep; cases hstep
                  · simp only [Id.run_pure] at hstep; cases hstep
                · simp only [Id.run_pure] at hstep; cases hstep
              · simp only [Id.run_pure] at hstep; cases hstep
        · simp only [Id.run_pure] at hres
          cases hres

/-- CR 702.18a / 115.1 / 601.2c / 603.3d: For ANY `TargetSpec` (single-slot or multi-slot,
with or without `forEach?`, `onlyIf?`, `altDomainIf?`, `GroupTargetConstraint`s, or
cross-slot target dependencies), every `Target.permanent tid` returned by
`Game.legalTargetsForSpec` corresponds to a battlefield permanent without shroud. -/
theorem mem_legalTargetsForSpec_permanent_implies_not_hasShroud (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.hasShroud o = false ∧
      g.canBeTargetedBy caster o sourceId = true := by
  unfold legalTargetsForSpec at hmem
  dsimp only at hmem
  generalize g.pruneInactiveOnlyIfSpec caster
    (g.expandForEachSpec caster spec false stackSelfId sourceId)
    sourceId stackSelfId chosenXOverride = spec' at hmem
  cases hlist : spec'.slots.toList with
  | nil =>
    rw [hlist] at hmem
    simp at hmem
  | cons s0 rest =>
    cases rest with
    | nil =>
      rw [hlist] at hmem
      dsimp only at hmem
      have hraw : ∀ t ∈ g.legalTargetsForSlot caster s0 sourceId stackSelfId #[] chosenXOverride,
          PermanentTargetNotShroud g caster sourceId t := by
        intro t ht tid' hEq
        subst hEq
        exact mem_legalTargetsForSlot_permanent_implies_not_hasShroud g caster s0 sourceId
          stackSelfId #[] chosenXOverride tid' ht
      cases hgc : s0.groupConstraint? with
      | none =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw (Target.permanent tid) hmem tid rfl
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) hmem tid rfl
            · simp at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) hmem tid rfl
            · simp at hmem
      | some gc =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw (Target.permanent tid) (Array.mem_filter.mp hmem).1 tid rfl
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) (Array.mem_filter.mp hmem).1 tid rfl
            · simp at hmem
          · split at hmem
            · exact hraw (Target.permanent tid) (Array.mem_filter.mp hmem).1 tid rfl
            · simp at hmem
    | cons s1 tail =>
      rw [hlist] at hmem
      dsimp only at hmem
      split at hmem
      · split at hmem
        · rw [← Array.foldl_toList] at hmem
          have hsub := foldl_append_arrays_preserves
            (P := PermanentTargetNotShroud g caster sourceId)
            (spec'.slots.map fun s =>
              let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
              match s.groupConstraint? with
              | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
              | none => raw).toList #[]
            (fun y hy => by simp at hy)
            (fun cs hcs => by
              have hcsArr := Array.mem_toList_iff.mp hcs
              rcases Array.mem_map.mp hcsArr with ⟨s, _, rfl⟩
              exact cands_of_slot_permanent_not_shroud g caster s sourceId stackSelfId #[]
                chosenXOverride)
            (Target.permanent tid) hmem
          exact hsub tid rfl
        · simp at hmem
      · split at hmem
        · simp at hmem
        · next ans hgoRes =>
          have hans : ∀ p ∈ ans, PermanentTargetNotShroud g caster sourceId p.2 :=
            legalTargetsForSpec_go_preserves g caster sourceId spec' _ _ _ _ _ _
              (staticSlotCands_preserves g caster sourceId stackSelfId chosenXOverride spec' _)
              (candsForSlot_preserves g caster sourceId stackSelfId chosenXOverride spec' _ _
                (staticSlotCands_preserves g caster sourceId stackSelfId chosenXOverride spec' _))
              _ 0 #[] none ans (fun p hp => by simp at hp) hgoRes
          have hsub : PermanentTargetNotShroud g caster sourceId (Target.permanent tid) :=
            forIn_two_stage_pushUniqueTarget_preserves hmem
              (fun acc t hacc ht => pushUniqueTarget_preserves hacc ht)
              (fun si t ht =>
                candsForSlot_preserves g caster sourceId stackSelfId chosenXOverride spec' _ _
                  (staticSlotCands_preserves g caster sourceId stackSelfId chosenXOverride spec' _)
                  si _ t ht)
              hans
          exact hsub tid rfl

/-- CR 702.18a / 115.1 / 601.2c / 603.3d: If every battlefield permanent with id `tid` has
shroud, then `Target.permanent tid` never belongs to `Game.legalTargetsForSpec` for any
`TargetSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_hasShroud (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForSpec_permanent_implies_not_hasShroud g caster spec sourceId
      stackSelfId chosenXOverride tid hmem with ⟨o, hbf, hid, hno, _⟩
  rw [hsh o hbf hid] at hno
  exact Bool.noConfusion hno

/-- CR 702.18a / 115.1 / 601.2c / 603.3d: Under `DistinctObjectIds g.objects`, a shrouded
battlefield permanent `o` is never returned as `Target.permanent o.id` by
`Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_distinctIds_hasShroud (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    Target.permanent o.id ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  apply not_mem_legalTargetsForSpec_permanent_of_hasShroud
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- CR 702.18a / 601.2c: A shrouded permanent cannot be chosen as a legal spell/ability target
in `Game.legalTargets`. -/
theorem not_mem_legalTargets_permanent_of_hasShroud (g : Game) (caster : PlayerId)
    (effect : Effect) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalTargets caster effect sourceId :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g caster effect.effectiveTargetSpec
    sourceId none none tid hsh

/-- CR 702.18a / 303.4a: An Aura spell being cast cannot legally target a shrouded permanent
(`Game.legalAuraTargets`). -/
theorem not_mem_legalAuraTargets_permanent_of_hasShroud (g : Game) (caster : PlayerId)
    (aura : CardDef) (sourceId : Option ObjectId := none) (tcs : Array TextChange := #[])
    (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalAuraTargets caster aura sourceId tcs :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g caster (auraTargetSpec aura tcs)
    sourceId none none tid hsh

/-- CR 702.18a / 303.4a: An Aura object being cast cannot legally target a shrouded permanent
(`Game.legalAuraTargetsOf`). -/
theorem not_mem_legalAuraTargetsOf_permanent_of_hasShroud (g : Game) (caster : PlayerId)
    (obj : GameObject) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalAuraTargetsOf caster obj :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g caster (g.auraTargetSpecOf obj)
    (some obj.id) none none tid hsh

/-- CR 702.18a / 603.3d: A triggered ability cannot legally target a shrouded permanent
(`Game.legalTriggerTargets`). -/
theorem not_mem_legalTriggerTargets_permanent_of_hasShroud (g : Game) (p : PlayerId)
    (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (hsh : ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    Target.permanent tid ∉ g.legalTriggerTargets p ab sourceId stackSelfId :=
  not_mem_legalTargetsForSpec_permanent_of_hasShroud g p ab.targetSpec
    sourceId stackSelfId none tid hsh

private theorem filterMap_mapIdx_eq_empty_of_all_none {α β : Type} (xs : Array α)
    (f : Nat × α → Option β)
    (hall : ∀ i (hi : i < xs.size), f (i, xs[i]) = none) :
    ((xs.mapIdx fun i x => (i, x)).filterMap f).isEmpty = true := by
  apply Array.isEmpty_iff_size_eq_zero.mpr
  cases hsz : ((xs.mapIdx fun i x => (i, x)).filterMap f).size with
  | zero => rfl
  | succ n =>
    exfalso
    have hpos : 0 < ((xs.mapIdx fun i x => (i, x)).filterMap f).size := by omega
    have hmem := Array.getElem_mem hpos
    obtain ⟨⟨i, t⟩, hmi, hcp⟩ := Array.mem_filterMap.mp hmem
    obtain ⟨j, hj, hjEq⟩ := Array.mem_iff_getElem.mp hmi
    have hjLt : j < xs.size := by simpa using hj
    simp only [Array.getElem_mapIdx, Prod.mk.injEq] at hjEq
    obtain ⟨rfl, rfl⟩ := hjEq
    rw [hall j hjLt] at hcp
    cases hcp

/-- CR 702.18a / 608.2b: If a spell or ability has a non-empty `TargetSpec` and a non-empty
list of announced `targets`, and every announced target is `Target.permanent tid` where every
battlefield permanent with id `tid` currently has shroud, then every announced target is
illegal (`Game.targetsAllIllegalForSpec ... = true`, regardless of group constraints or
skipped optional slots). -/
theorem targetsAllIllegalForSpec_of_all_shroud_permanents (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets, ∃ tid, t = Target.permanent tid ∧
      ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    g.targetsAllIllegalForSpec controller spec targets skippedOptionalSlots sourceId stackSelfId =
      true := by
  unfold targetsAllIllegalForSpec
  simp only [hspec, htgts, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hemp :
      ((targets.mapIdx fun i t => (i, t)).filterMap fun (i, t) =>
        let pos := (activeTargetPosIndices spec targets skippedOptionalSlots)[i]?.getD i
        let slot := spec.slotAtPos pos
        let legal := g.legalTargetsForSlot controller slot sourceId stackSelfId
          (targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets)
        if legal.contains t then some (pos, t)
        else if skippedOptionalSlots.isEmpty && spec.isMultiSlot && slot.allowsZero &&
            ((targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets)[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty then
          let nextSi := spec.slotIndexOfPos pos + 1
          match spec.slots[nextSi]? with
          | some nextSlot =>
            let nextLegal := g.legalTargetsForSlot controller nextSlot sourceId stackSelfId
              (targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets)
            if nextLegal.contains t then some ((spec.posRangeOfSlot nextSi).1, t)
            else none
          | none => none
        else none).isEmpty = true := by
    apply filterMap_mapIdx_eq_empty_of_all_none
    intro i hi
    rcases hall targets[i] (Array.getElem_mem hi) with ⟨tid, htEq, hsh⟩
    dsimp only
    rw [htEq]
    let pos := (activeTargetPosIndices spec targets skippedOptionalSlots)[i]?.getD i
    let announcedSlots :=
      targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets
    have hnot1 := legalTargetsForSlot_contains_permanent_false_of_hasShroud g controller
      (spec.slotAtPos pos) sourceId stackSelfId announcedSlots none tid hsh
    change (if (g.legalTargetsForSlot controller (spec.slotAtPos pos) sourceId stackSelfId
        announcedSlots).contains (Target.permanent tid) then some (pos, Target.permanent tid)
      else if skippedOptionalSlots.isEmpty && spec.isMultiSlot && (spec.slotAtPos pos).allowsZero &&
          (announcedSlots[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty then
        let nextSi := spec.slotIndexOfPos pos + 1
        match spec.slots[nextSi]? with
        | some nextSlot =>
          let nextLegal := g.legalTargetsForSlot controller nextSlot sourceId stackSelfId announcedSlots
          if nextLegal.contains (Target.permanent tid) then some ((spec.posRangeOfSlot nextSi).1, Target.permanent tid)
          else none
        | none => none
      else none) = none
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte]
    split
    · cases hns : spec.slots[spec.slotIndexOfPos pos + 1]? with
      | none => rfl
      | some nextSlot =>
        dsimp only
        have hnot2 := legalTargetsForSlot_contains_permanent_false_of_hasShroud g controller nextSlot
          sourceId stackSelfId announcedSlots none tid hsh
        simp only [hnot2, Bool.false_eq_true, ↓reduceIte]
    · rfl
  exact ite_eq_left_iff.mpr (fun h => absurd hemp h)

/-- CR 702.18a / 608.2b: Under `DistinctObjectIds g.objects`, if a spell or ability has a
single announced target `Target.permanent o.id` for a battlefield permanent `o` that has
gained shroud before resolution, `Game.targetsAllIllegalForSpec` returns `true` (causing the
spell or ability to fail to resolve / fizzle under CR 608.2b). -/
theorem targetsAllIllegalForSpec_singleton_of_distinctIds_hasShroud (g : Game)
    (controller : PlayerId) (spec : TargetSpec)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield) (hsh : g.hasShroud o = true) :
    g.targetsAllIllegalForSpec controller spec #[Target.permanent o.id]
      skippedOptionalSlots sourceId stackSelfId = true := by
  apply targetsAllIllegalForSpec_of_all_shroud_permanents g controller spec #[Target.permanent o.id]
    skippedOptionalSlots sourceId stackSelfId hspec rfl
  intro t ht
  rw [← Array.mem_toList_iff] at ht
  simp only [List.mem_singleton] at ht
  refine ⟨o.id, ht, fun x hxbf hxid => ?_⟩
  rw [battlefield_eq_of_distinctIds hdist hbf hxbf hxid]
  exact hsh

/-- CR 702.18a / 608.2b: A targeted resolving effect (`effect.requiresTarget = true`,
non-empty `effectiveTargetSpec`) with non-empty `targets` all pointing to shrouded
permanents has all targets illegal (`Game.sequenceAllTargetsIllegal ... = true`). -/
theorem sequenceAllTargetsIllegal_of_all_shroud_permanents (g : Game) (controller : PlayerId)
    (effect : Effect) (targets : Array Target) (sourceId : Option ObjectId := none)
    (hreq : effect.requiresTarget = true)
    (hspec : effect.effectiveTargetSpec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets, ∃ tid, t = Target.permanent tid ∧
      ∀ o ∈ g.battlefield, o.id = tid → g.hasShroud o = true) :
    g.sequenceAllTargetsIllegal controller effect targets sourceId = true := by
  unfold sequenceAllTargetsIllegal
  have hallIll := targetsAllIllegalForSpec_of_all_shroud_permanents g controller
    effect.effectiveTargetSpec targets g.resolvingSkippedSlots sourceId
    (g.resolvingAbility.orElse (fun _ => g.resolvingSpell)) hspec htgts hall
  simp only [hreq, htgts, hallIll, Bool.and_false, Bool.not_false, Bool.true_and, Bool.or_true]

/-! ### 7. CR 113.6 / 115.10a / 301.5c / 303.4f / 702.18a — Off-Battlefield & Non-Targeted Scope -/

/-- CR 113.6 / 702.18a: Shroud functions only on the battlefield; a discardable card in a
player's graveyard matching `pred` remains a legal `Target.card` target in
`Game.legalGraveyardCardTargets` even if it has printed shroud (or `g.hasShroud o = true`). -/
theorem mem_legalGraveyardCardTargets_of_shroud (g : Game) (p : PlayerId) (pl : Player)
    (pred : GameObject → Bool) (id : ObjectId) (o : GameObject)
    (hpl : g.findPlayer? p = some pl)
    (hgy : id ∈ pl.graveyard)
    (hfind : g.findObject? id = some o)
    (hdisc : isDiscardableCard o = true)
    (hpred : pred o = true)
    (_hsh : KeywordAbility.hasShroud o.printed.keywords = true ∨ g.hasShroud o = true) :
    Target.card o.id ∈ g.legalGraveyardCardTargets p pred := by
  unfold legalGraveyardCardTargets
  simp only [hpl, Option.map_some, Option.getD_some]
  apply Array.mem_filterMap.mpr
  refine ⟨id, hgy, ?_⟩
  simp [hfind, hdisc, hpred]

/-- CR 113.6 / 702.18a: Shroud functions only on the battlefield; a spell on the stack
matching `pred` (and distinct from `selfId`) remains a legal `Target.card` target in
`Game.legalStackSpellTargets` even if it has printed shroud (or `g.hasShroud o = true`). -/
theorem mem_legalStackSpellTargets_of_shroud (g : Game) (pred : GameObject → Bool)
    (excludeId : Option ObjectId := none) (e : StackEntry) (o : GameObject)
    (hstk : e ∈ g.stack)
    (hfind : g.findObject? e.objectId = some o)
    (hnoAb : o.abilityEffect.isNone = true)
    (hnoTr : o.triggeredAbility.isNone = true)
    (hself : (some o.id != excludeId.orElse (fun _ => g.proposedSpell.map (·.spellId))) = true)
    (hpred : pred o = true)
    (_hsh : KeywordAbility.hasShroud o.printed.keywords = true ∨ g.hasShroud o = true) :
    Target.card o.id ∈ g.legalStackSpellTargets pred excludeId := by
  unfold legalStackSpellTargets stackSpells
  apply Array.mem_map.mpr
  refine ⟨o, ?_, rfl⟩
  apply Array.mem_filterMap.mpr
  refine ⟨e, hstk, ?_⟩
  simp only [hfind, hnoAb, hnoTr, hself, hpred, Bool.and_self, ↓reduceIte]

/-- CR 115.10a / 303.4f / 702.18a: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for a default `"Enchant creature"` Aura with `effectiveEnchantRestriction? = none`) does not
check `Game.hasShroud`; an Aura put onto the battlefield without being cast may attach to a
shrouded creature that is on the battlefield and lacks protection from the Aura. -/
theorem auraObjCanEnchant_default_of_shroud (g : Game) (host auraObj : GameObject)
    (hnoRes : g.effectiveEnchantRestriction? auraObj = none)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hcr : g.isCreature host = true)
    (_hsh : g.hasShroud host = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp [hnoRes, hbf, hnoProt, hcr]

/-- CR 115.10a / 303.4f / 702.18a: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for an Aura with an explicit `.object zs pred` enchant restriction targeting the battlefield)
does not check `Game.hasShroud`; a shrouded battlefield permanent matching `pred` and lacking
protection from the Aura can be enchanted without targeting (e.g., when an Aura enters the
battlefield without being cast). -/
theorem auraObjCanEnchant_object_of_shroud (g : Game) (host auraObj : GameObject)
    (slot : TargetSlot) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hres : g.effectiveEnchantRestriction? auraObj = some slot)
    (hdom : slot.domain = .object zs pred)
    (hzone : zs.zones.isEmpty = true ∨ zs.zones.contains .battlefield = true)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hpred : g.evalStaticPredFull auraObj (g.you auraObj) host pred = true)
    (_hsh : g.hasShroud host = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp only [hres, hdom, hbf, hnoProt, hpred, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.and_true]
  rcases hzone with hemp | hcont
  · simp [hemp]
  · simp [hcont]

/-- CR 115.10a / 303.4f / 702.18a: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle Aura to a shrouded battlefield permanent whenever
`Game.auraObjCanEnchant host auraObj = true`. -/
theorem canAttachSourceTo_aura_of_shroud (g : Game) (auraObj host : GameObject)
    (hauraBf : auraObj.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (auraObj.id != host.id) = true)
    (hnotCr : g.isCreature auraObj = false)
    (hnotBat : g.isBattle auraObj = false)
    (haura : g.isAura auraObj = true)
    (hcan : g.auraObjCanEnchant host auraObj = true)
    (_hsh : g.hasShroud host = true) :
    g.canAttachSourceTo auraObj host = true := by
  unfold canAttachSourceTo
  simp [hauraBf, hhostBf, hne, hnotCr, hnotBat, haura, hcan]

/-- CR 115.10a / 301.5c / 702.18a: Non-targeted Equipment attachment legality
(`Game.canAttachEquipmentTo`, e.g., an effect attaching an Equipment without targeting) does
not check `Game.hasShroud`, unlike Protection (CR 702.16d). -/
theorem canAttachEquipmentTo_of_shroud (g : Game) (eq host : GameObject)
    (heqBf : eq.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (eq.id != host.id) = true)
    (heq : g.isEquipment eq = true)
    (hcr : g.isCreature host = true)
    (hnotCr : g.isCreature eq = false)
    (hnotBat : g.isBattle eq = false)
    (hnoProt : g.protectedFrom host eq = false)
    (_hsh : g.hasShroud host = true) :
    g.canAttachEquipmentTo eq host = true := by
  unfold canAttachEquipmentTo
  simp [heqBf, hhostBf, hne, heq, hcr, hnotCr, hnotBat, hnoProt]

/-- CR 115.10a / 301.5c / 702.18a: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle, non-Aura Equipment to a shrouded creature
without protection from it. -/
theorem canAttachSourceTo_equipment_of_shroud (g : Game) (eq host : GameObject)
    (heqBf : eq.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (eq.id != host.id) = true)
    (hnotCr : g.isCreature eq = false)
    (hnotBat : g.isBattle eq = false)
    (hnotAura : g.isAura eq = false)
    (heq : g.isEquipment eq = true)
    (hcr : g.isCreature host = true)
    (hnoProt : g.protectedFrom host eq = false)
    (_hsh : g.hasShroud host = true) :
    g.canAttachSourceTo eq host = true := by
  unfold canAttachSourceTo
  simp [heqBf, hhostBf, hne, hnotCr, hnotBat, hnotAura, heq, hcr, hnoProt]

end Game
end Mtg.Engine
