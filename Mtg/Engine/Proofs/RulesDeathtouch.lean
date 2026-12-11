import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Damage
import Mtg.Engine.Game.Combat
import Mtg.Engine.Proofs.LayersLayer6
import Mtg.Engine.Proofs.RulesCombat
import Mtg.Engine.Proofs.RulesIndestructible

/-!
# CR 702.2 Deathtouch Rule Proofs (`Mtg.Engine.Proofs.RulesDeathtouch`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every subrule
of **CR 702.2 (Deathtouch)** and its interactions with CR 101.2, CR 113.6,
CR 113.7a, CR 120.4a, CR 120.8, CR 122.1b, CR 305.7, CR 510.1c, CR 608.2h,
CR 612.2 / 613.1c, CR 613.1a,f, CR 702.12b, CR 702.19b, CR 702.26b,
CR 702.178b, CR 704.3, CR 704.5f–h, and CR 708.2a:

- **CR 702.2a** (static ability AST / canonical name / `SimpleKeyword.ofName?`
  / `KeywordAbility.ofSimpleName?` / tag matching / direct empty
  `KeywordAbility.expand` / zero expanded triggers / Layer-3 text-change
  invariance / `EventObject.hasDeathtouch` & `EventObject.hasSimpleKeyword` LKI
  consistency)
- **CR 702.2f** (redundancy of multiple instances: `isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .deathtouch ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_deathtouch_count_le_one` / `currentKeywords_deathtouch_count`
  whenever the base card or LKI snapshot has at most one printed deathtouch
  instance)
- **CR 122.1b** (deathtouch keyword counters:
  `CounterKind.deathtouch.oracleName`,
  `CounterKind.deathtouch.grantedKeyword?`,
  `CounterKind.grantedKeyword?_eq_deathtouch_iff`,
  `CounterKind.deathtouch_mem_keywordCounters`,
  `keywordCounterAbilities_hasDeathtouch_iff`, and single-instance
  deduplication across arbitrary positive deathtouch-counter counts in
  `keywordCounterAbilities_deathtouch_count`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.2a,d,f / 702.178b / 708.2a**
  (CR 702.178b off-battlefield `Max speed —` grant scoping in
  `keywordFunctionsInZone`, `resolveProtectionKeywords` and
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents, and face-up objects across all zones, `hasDeathtouch_lkiSnapshot`,
  `mkLayer6InitState` masked/face-up/count bounds, `applyLayer6Removal`
  including `.loseIndestructible` non-interference, `applyLayer6Entry`,
  `finalizeLayer6State`, `evalLayer6Loop`, `runLayer6Entries`, `evalLayer6Aux`
  deathtouch semantics and `countSimple ≤ 1` preservation, and `evalLayer6Fast`
  vs. `evalLayer6` agreement)
- **CR 702.2d–e / CR 113.7a / CR 608.2h / CR 702.26b** (multi-zone and
  last-known-information damage-source lookup: `Game.snapshot` preserves
  Layer-6 deathtouch, `lkiEventObjectAsGameObject` /
  `damageSourceObjectFromLki` preserve `eo.hasDeathtouch`,
  `findLiveSourceObject?` treats non-battlefield sources in any zone as live
  while treating phased-out battlefield permanents as absent, and
  `damageSourceFromSnapshot`, `damageSourceById?`, `snapshotDamageSource`,
  `damageSourceEventById?`, and `refreshOrKeepDamageSnapshot` fall back to the
  departed source's LKI deathtouch status)
- **CR 702.2b,d / CR 120.8 / CR 704.3 / CR 704.5f–h / CR 702.12b** (event-journal
  tracking in `Game.deathtouchDealtSinceLastSba` and SBA creature-victim
  selection in `Game.runSingleSbaPassWith` via `SbaCreatureVictimsSpec`:
  positive damage from any source with `hasDeathtouch = true`—regardless of
  source zone or combat/noncombat flag—marks the creature for SBA destruction;
  zero damage, non-deathtouch sources, player damage, damage to other
  permanents, and unrelated events leave the predicate unchanged;
  `.engine .sbaChecked` clears the window; every non-indestructible
  positive-toughness creature with `deathtouchDealtSinceLastSba = true` is
  scheduled for destruction in `victims` with `verb = some .destroy`, while
  indestructible creatures remain exempt per CR 702.12b and creatures with
  neither lethal nor deathtouch damage and positive toughness are not scheduled)
- **CR 702.2c / CR 510.1c / CR 702.19b / CR 120.4a** (combat damage
  assignment, Trample, and excess damage: `Game.lethalRemaining` returns `0`
  whenever any prior assignment in `already` assigns positive damage from a
  deathtouch source, returns `1` for an incoming deathtouch source whenever
  remaining toughness is positive, and is bounded above by `1` and by the
  non-deathtouch value; `Game.trampleAssignStep` assigns at most `1` damage per
  blocker for a deathtouch attacker and exact `1` when toughness remains;
  `Game.checkCombatAssignment` accepts `1` damage per blocker plus excess to
  the defending player/planeswalker for a Trample + Deathtouch attacker
  regardless of blocker toughness; `Game.defaultCombatAssignment` assigns `1`
  to a single blocker and `dmg - 1` to the defending player/planeswalker; and
  `Game.lethalDamageThreshold` returns `0` after deathtouch damage since last
  SBA and caps non-planeswalker creature lethal damage at `1` for deathtouch
  sources).
-/

namespace Mtg.Engine

/-! ### Private `BEq`, `ObjectId`, String, Range & Array Helpers for `Keyword.deathtouch` -/

private theorem simpleKeyword_beq_deathtouch_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.deathtouch) = true ↔ sk = .deathtouch := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem deathtouch_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.deathtouch == sk) = true ↔ sk = .deathtouch := by
  cases sk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_deathtouch_iff (k : KeywordAbility) :
    (k == Keyword.deathtouch) = true ↔ k = Keyword.deathtouch := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.deathtouch) = true ↔
      KeywordAbility.simple sk = .simple .deathtouch
    rw [simpleKeyword_beq_deathtouch_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem deathtouch_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.deathtouch == k) = true ↔ k = Keyword.deathtouch := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.deathtouch == sk) = true ↔
      KeywordAbility.simple sk = .simple .deathtouch
    rw [deathtouch_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_deathtouch_symm (k : KeywordAbility) :
    (Keyword.deathtouch == k) = (k == Keyword.deathtouch) :=
  Bool.eq_iff_iff.mpr
    ((deathtouch_beq_keyword_iff k).trans (keyword_beq_deathtouch_iff k).symm)

private theorem objectId_beq_iff_deathtouch (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem objectId_beq_self_deathtouch (a : ObjectId) : (a == a) = true :=
  (objectId_beq_iff_deathtouch a a).mpr rfl

private theorem list_countDeathtouch_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.deathtouch) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_deathtouch_push (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch +
        if (k == Keyword.deathtouch) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.deathtouch) = true
  · simp [Keyword.deathtouch] at hk ⊢
    simp [hk]
  · simp [Keyword.deathtouch] at hk ⊢
    simp [hk]

private theorem hasDeathtouch_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch ks = ks.toList.any (· == Keyword.deathtouch) := by
  unfold KeywordAbility.hasDeathtouch KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.deathtouch == x) =
      (fun x : KeywordAbility => x == Keyword.deathtouch) := by
    funext x
    exact keyword_beq_deathtouch_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem list_countDeathtouch_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.deathtouch) = false) :
    xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_deathtouch_eq_zero_of_not_hasDeathtouch
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = false) :
    KeywordAbility.countSimple ks .deathtouch = 0 := by
  rw [hasDeathtouch_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDeathtouch_eq_zero_of_any_false h

private theorem list_countDeathtouch_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.deathtouch) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.deathtouch) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDeathtouch_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.deathtouch) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_deathtouch_pos_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    0 < KeywordAbility.countSimple ks .deathtouch := by
  rw [hasDeathtouch_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDeathtouch_pos_of_any_true h

private theorem list_filter_countDeathtouch_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.deathtouch) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDeathtouch_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.deathtouch) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDeathtouch_foldl (rest.filter p) 1,
          list_countDeathtouch_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_deathtouch_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) .deathtouch ≤
      KeywordAbility.countSimple ks .deathtouch := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countDeathtouch_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_deathtouch (s : String)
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

private theorem range_forIn'_zero_done_dt {β : Type} (n : Nat) (init : β)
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

private theorem list_forIn'_range'_shift_dt {β : Type} (s m : Nat) (init : β)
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

private theorem range_forIn'_succ_yield_dt {β : Type} (m : Nat) (init : β)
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
  exact list_forIn'_range'_shift_dt 0 m init _ _ fun j _ _ b => hshift j _ _ b

/-! ### 1. CR 702.2a — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.2a: Canonical Oracle text name of `SimpleKeyword.deathtouch`. -/
theorem deathtouch_oracleName :
    SimpleKeyword.deathtouch.oracleName = "deathtouch" := rfl

/-- CR 702.2a: `SimpleKeyword.deathtouch` belongs to `SimpleKeyword.all`. -/
theorem deathtouch_mem_all : SimpleKeyword.deathtouch ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all]

/-- CR 702.2a: `SimpleKeyword.ofName?` parses `"deathtouch"` to `some .deathtouch`. -/
theorem deathtouch_ofName? :
    SimpleKeyword.ofName? "deathtouch" = some .deathtouch := by
  unfold SimpleKeyword.ofName?
  have htr : "deathtouch".trimAscii.copy = "deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "deathtouch" (by decide)
  have hlow : "deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.2a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Deathtouch"` to
`some .deathtouch`. -/
theorem deathtouch_ofName?_title :
    SimpleKeyword.ofName? "Deathtouch" = some .deathtouch := by
  unfold SimpleKeyword.ofName?
  have htr : "Deathtouch".trimAscii.copy = "Deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "Deathtouch" (by decide)
  have hlow : "Deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.2f: Multiple instances of deathtouch on the same object are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem deathtouch_not_cumulative :
    SimpleKeyword.deathtouch.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects leave `Keyword.deathtouch`
unchanged. -/
theorem applyTextChanges_deathtouch (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.deathtouch = Keyword.deathtouch := by
  change (if tcs.isEmpty then Keyword.deathtouch else _) = Keyword.deathtouch
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.2a: `KeywordAbility.ofSimpleName?` parses `"deathtouch"` to
`some Keyword.deathtouch`. -/
theorem ofSimpleName?_deathtouch :
    KeywordAbility.ofSimpleName? "deathtouch" = some Keyword.deathtouch := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "deathtouch".trimAscii.copy = "deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "deathtouch" (by decide)
  have hlow : "deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.deathtouch_ofName?]
  rfl

/-- CR 702.2a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Deathtouch"` to
`some Keyword.deathtouch`. -/
theorem ofSimpleName?_deathtouch_title :
    KeywordAbility.ofSimpleName? "Deathtouch" = some Keyword.deathtouch := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Deathtouch".trimAscii.copy = "Deathtouch" :=
    trimAscii_copy_eq_self_of_no_ws_deathtouch "Deathtouch" (by decide)
  have hlow : "Deathtouch".map Char.toLower = "deathtouch" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.deathtouch_ofName?]
  rfl

/-- CR 702.2a: `Keyword.deathtouch` matches the simple keyword tag `.simple sk` if and only if
`sk = .deathtouch`. -/
theorem matchesTag_deathtouch_simple_iff (sk : SimpleKeyword) :
    Keyword.deathtouch.matchesTag (.simple sk) = true ↔ sk = .deathtouch := by
  change (SimpleKeyword.deathtouch == sk) = true ↔ sk = .deathtouch
  exact deathtouch_beq_simpleKeyword_iff sk

/-- CR 702.2a: `Keyword.deathtouch` never matches any parameterized keyword tag. -/
theorem matchesTag_deathtouch_param (pt : ParamKeywordTag) :
    Keyword.deathtouch.matchesTag (.param pt) = false := rfl

/-- CR 702.2a: Deathtouch is a static ability with an empty `KeywordAbility.expand` (no expanded
triggered, static, activated, special-action, or spell-instruction abilities). -/
theorem expand_deathtouch_empty :
    KeywordAbility.expand Keyword.deathtouch = ExpandedKeyword.empty := rfl

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects neither add nor remove deathtouch
from any keyword array. -/
theorem hasDeathtouch_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDeathtouch ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) =
        (k == Keyword.deathtouch) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.deathtouch) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasDeathtouch
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasDeathtouch ks
  split
  · rfl
  · rw [hasDeathtouch_eq_any_list, hasDeathtouch_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.deathtouch) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.deathtouch) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.2a: Layer-3 text-changing effects preserve the exact number of
deathtouch instances in any keyword array. -/
theorem countSimple_applyTextChanges_deathtouch (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) =
        (k == Keyword.deathtouch) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.deathtouch) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      .deathtouch =
    KeywordAbility.countSimple ks .deathtouch
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) = true then n + 1
          else n) =
        (if (k == Keyword.deathtouch) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.deathtouch) = true then n + 1
          else n) =
        (fun n k => if (k == Keyword.deathtouch) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 702.2f — Redundancy & Deduplication of Multiple Deathtouch Instances -/

/-- CR 702.2f: Multiple instances of deathtouch on the same object are redundant. -/
theorem deathtouch_not_cumulative : Keyword.deathtouch.isCumulative = false := rfl

/-- `KeywordAbility.hasDeathtouch ks = true` if and only if `Keyword.deathtouch ∈ ks`. -/
theorem hasDeathtouch_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch ks = true ↔ Keyword.deathtouch ∈ ks := by
  rw [hasDeathtouch_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_deathtouch_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.deathtouch, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks .deathtouch` if and only if
`KeywordAbility.hasDeathtouch ks = true`. -/
theorem countSimple_deathtouch_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .deathtouch ↔
      KeywordAbility.hasDeathtouch ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasDeathtouch ks with
    | true => rfl
    | false =>
      have hz := countSimple_deathtouch_eq_zero_of_not_hasDeathtouch h
      omega
  · exact countSimple_deathtouch_pos_of_hasDeathtouch

/-- CR 702.2f: Adding `Keyword.deathtouch` to a keyword array that already has deathtouch is a
no-op. -/
theorem add_deathtouch_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    KeywordAbility.add ks Keyword.deathtouch = ks := by
  unfold add
  have hcont : ks.contains Keyword.deathtouch = true := h
  simp [deathtouch_not_cumulative, hcont]

/-- Adding `Keyword.deathtouch` guarantees `hasDeathtouch = true`. -/
theorem add_deathtouch_hasDeathtouch (ks : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.add ks Keyword.deathtouch) = true := by
  by_cases h : KeywordAbility.hasDeathtouch ks = true
  · rw [add_deathtouch_of_hasDeathtouch h]; exact h
  · have hfalse : ks.contains Keyword.deathtouch = false := Bool.eq_false_iff.mpr h
    rw [hasDeathtouch_iff_mem]
    unfold add
    simp only [deathtouch_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- Adding any keyword `k` yields `hasDeathtouch = true` iff `ks` already had deathtouch or
`k = Keyword.deathtouch`. -/
theorem add_hasDeathtouch_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDeathtouch ks = true ∨ k = Keyword.deathtouch := by
  rw [hasDeathtouch_iff_mem, hasDeathtouch_iff_mem]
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
      · exact (hasDeathtouch_iff_mem ks).mp hcont

/-- CR 702.2f: Merging two deathtouch instances deduplicates to a single instance. -/
theorem merge_deathtouch_dup :
    KeywordAbility.merge #[Keyword.deathtouch] #[Keyword.deathtouch] =
      #[Keyword.deathtouch] := by
  have hdt : KeywordAbility.hasDeathtouch #[Keyword.deathtouch] = true :=
    (hasDeathtouch_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_deathtouch_of_hasDeathtouch hdt]

/-- CR 702.2f: Merging `#[Keyword.deathtouch]` into an array that already has deathtouch is a
no-op. -/
theorem merge_deathtouch_of_hasDeathtouch {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDeathtouch ks = true) :
    KeywordAbility.merge ks #[Keyword.deathtouch] = ks := by
  unfold merge
  simp [add_deathtouch_of_hasDeathtouch h]

private theorem foldl_add_hasDeathtouch_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (xs.foldl add a) = true ↔
      KeywordAbility.hasDeathtouch a = true ∨ Keyword.deathtouch ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasDeathtouch_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has deathtouch iff either input array has deathtouch. -/
theorem merge_hasDeathtouch_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDeathtouch a = true ∨ KeywordAbility.hasDeathtouch b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasDeathtouch_iff, Array.mem_toList_iff,
    ← hasDeathtouch_iff_mem]

/-- CR 702.2f: Adding `Keyword.deathtouch` to an array with at most one deathtouch instance
produces exactly one deathtouch instance (never two). -/
theorem countSimple_add_deathtouch_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.deathtouch) .deathtouch = 1 := by
  by_cases h : KeywordAbility.hasDeathtouch ks = true
  · rw [add_deathtouch_of_hasDeathtouch h]
    have hpos := countSimple_deathtouch_pos_of_hasDeathtouch h
    omega
  · have hfalse : KeywordAbility.hasDeathtouch ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_deathtouch_eq_zero_of_not_hasDeathtouch hfalse
    have hcont : ks.contains Keyword.deathtouch = false := hfalse
    unfold add
    simp only [deathtouch_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_deathtouch_push, hz]
    have hbeq : (Keyword.deathtouch == Keyword.deathtouch) = true := rfl
    simp [hbeq]

/-- CR 702.2f: Adding any keyword `k` to an array with at most one deathtouch instance preserves
`countSimple ... .deathtouch ≤ 1`. -/
theorem countSimple_add_deathtouch_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .deathtouch ≤ 1 := by
  by_cases hk : (k == Keyword.deathtouch) = true
  · have heq : k = Keyword.deathtouch := (keyword_beq_deathtouch_iff k).mp hk
    subst heq
    rw [countSimple_add_deathtouch_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_deathtouch_push]
      have hkF : (k == Keyword.deathtouch) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.2f: Merging any keyword array `b` (even containing repeated deathtouch entries) into
an array `a` with at most one deathtouch instance never exceeds one deathtouch instance. -/
theorem countSimple_merge_deathtouch_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .deathtouch ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .deathtouch ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_deathtouch_le_one a k hle)

private theorem foldl_merge_hasDeathtouch_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch (xss.foldl merge acc) = true ↔
      KeywordAbility.hasDeathtouch acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasDeathtouch ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasDeathtouch_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hdt⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hdt⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hdt⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hdt)
      · exact Or.inr ⟨ys, hys, hdt⟩

/-- `KeywordAbility.mergeAll kss` has deathtouch iff some input array in `kss` has deathtouch. -/
theorem mergeAll_hasDeathtouch_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDeathtouch (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDeathtouch ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasDeathtouch_iff]
  have hempty : KeywordAbility.hasDeathtouch #[] = false := by
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.2f: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.deathtouch` instance, regardless of how many deathtouch entries appear across `kss`. -/
theorem countSimple_mergeAll_deathtouch_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .deathtouch ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc .deathtouch ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) .deathtouch ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_deathtouch_le_one acc ks hacc)

end KeywordAbility

namespace EventObject

/-- CR 702.2a / 113.7a: `EventObject.hasDeathtouch o` agrees with
`o.hasSimpleKeyword .deathtouch`. -/
theorem hasDeathtouch_eq_hasSimpleKeyword (o : EventObject) :
    o.hasDeathtouch = o.hasSimpleKeyword .deathtouch := rfl

/-- CR 702.2a / 113.7a: `EventObject.hasSimpleKeyword o .deathtouch` agrees with
`KeywordAbility.hasDeathtouch` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_deathtouch_eq_hasDeathtouch (o : EventObject) :
    o.hasSimpleKeyword .deathtouch = KeywordAbility.hasDeathtouch o.keywords := rfl

/-- CR 702.2a / 113.7a: `EventObject.hasDeathtouch o = true` if and only if
`Keyword.deathtouch ∈ o.keywords`. -/
theorem hasDeathtouch_iff_mem (o : EventObject) :
    o.hasDeathtouch = true ↔ Keyword.deathtouch ∈ o.keywords :=
  KeywordAbility.hasDeathtouch_iff_mem o.keywords

end EventObject

/-! ### 3. CR 122.1b — Deathtouch Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.2a: Canonical Oracle name of `CounterKind.deathtouch`. -/
theorem deathtouch_oracleName :
    CounterKind.deathtouch.oracleName = "deathtouch" := rfl

/-- CR 122.1b / 702.2a: A deathtouch counter grants `Keyword.deathtouch`. -/
theorem deathtouch_grantedKeyword? :
    CounterKind.deathtouch.grantedKeyword? = some Keyword.deathtouch := rfl

/-- CR 122.1b: Only `CounterKind.deathtouch` grants `Keyword.deathtouch` among all counter
kinds. -/
theorem grantedKeyword?_eq_deathtouch_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.deathtouch ↔ k = .deathtouch := by
  cases k <;> simp [grantedKeyword?, Keyword.deathtouch]

/-- CR 122.1b: `(.deathtouch, Keyword.deathtouch)` is present in
`CounterKind.keywordCounters`. -/
theorem deathtouch_mem_keywordCounters :
    (CounterKind.deathtouch, Keyword.deathtouch) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.deathtouch]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_deathtouch {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasDeathtouch (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.deathtouch ↔ p.1 = .deathtouch) :
    KeywordAbility.hasDeathtouch
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasDeathtouch acc = true ∨
        ((.deathtouch, Keyword.deathtouch) ∈ entries ∧
          0 < o.status.counterCount .deathtouch) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.deathtouch ↔ q.1 = .deathtouch :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.deathtouch ↔ k = .deathtouch :=
      huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasDeathtouch_iff]
      by_cases hk : k = .deathtouch
      · subst hk
        have hkw : kw = Keyword.deathtouch := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasDeathtouch #[Keyword.deathtouch] = true :=
          (KeywordAbility.hasDeathtouch_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.deathtouch_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.deathtouch := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.deathtouch, Keyword.deathtouch) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoDt : KeywordAbility.hasDeathtouch
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hdt
          rw [KeywordAbility.hasDeathtouch_iff_mem] at hdt
          split at hdt
          · exact hkw (Array.eq_of_mem_replicate hdt).symm
          · rw [← Array.mem_toList_iff] at hdt
            simp only [List.mem_singleton] at hdt
            exact hkw hdt.symm
        simp only [hnoDt, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .deathtouch
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .deathtouch) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.deathtouch, Keyword.deathtouch) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.2a: `keywordCounterAbilities o` grants `Keyword.deathtouch` if and only if
`o` has at least one deathtouch counter. -/
theorem keywordCounterAbilities_hasDeathtouch_iff (o : GameObject) :
    KeywordAbility.hasDeathtouch (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .deathtouch := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .deathtouch = 0 :=
      counterBag_count_eq_zero_of_isEmpty_deathtouch hemp .deathtouch
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.deathtouch ↔ p.1 = .deathtouch := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.deathtouch])
    rw [foldl_keywordCounters_hasDeathtouch o CounterKind.keywordCounters.toList #[] huniq]
    have hmem :
        (CounterKind.deathtouch, Keyword.deathtouch) ∈
          CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.deathtouch_mem_keywordCounters
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple, hmem]

/-- CR 122.1b / 702.2f: Regardless of how many deathtouch counters are on `o`,
`keywordCounterAbilities o` contains `1` deathtouch instance when `o` has at least one
deathtouch counter and `0` otherwise. -/
theorem keywordCounterAbilities_deathtouch_count (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .deathtouch =
      if 0 < o.status.counterCount .deathtouch then 1 else 0 := by
  have hle : KeywordAbility.countSimple (keywordCounterAbilities o) .deathtouch ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countSimple]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countSimple acc .deathtouch ≤ 1 →
          KeywordAbility.countSimple
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) .deathtouch ≤ 1 by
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
        · exact KeywordAbility.countSimple_merge_deathtouch_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .deathtouch
  · simp only [hpos, ↓reduceIte]
    have hdt : KeywordAbility.hasDeathtouch (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasDeathtouch_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countSimple (keywordCounterAbilities o) .deathtouch :=
      (KeywordAbility.countSimple_deathtouch_pos_iff _).mpr hdt
    omega
  · simp only [hpos, ↓reduceIte]
    have hdt : KeywordAbility.hasDeathtouch (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr
        (fun h => hpos ((keywordCounterAbilities_hasDeathtouch_iff o).mp h))
    exact countSimple_deathtouch_eq_zero_of_not_hasDeathtouch hdt

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.2a,d,f / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies `Keyword.deathtouch` as
battlefield-only for off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`).
Printed/copied deathtouch on non-battlefield objects is preserved separately by
`baseKeywordsWithCounters` and `mkLayer6InitState` (CR 702.2d). -/
theorem keywordFunctionsInZone_deathtouch (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.deathtouch = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.2a: Any multiplicity of `Keyword.deathtouch` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_deathtouch_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.deathtouch) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepDeathtouch (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem hasDeathtouch_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch (a.push k) =
      (KeywordAbility.hasDeathtouch a || (k == Keyword.deathtouch)) := by
  rw [hasDeathtouch_eq_any_list, hasDeathtouch_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem resolveProtStepDeathtouch_hasDeathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasDeathtouch
        (resolveProtStepDeathtouch src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasDeathtouch acc || (k == Keyword.deathtouch)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasDeathtouch
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasDeathtouch a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasDeathtouch_push]
        change (KeywordAbility.hasDeathtouch a || false) = KeywordAbility.hasDeathtouch a
        exact Bool.or_false _
  unfold resolveProtStepDeathtouch
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.deathtouch) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDeathtouch_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDeathtouch_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasDeathtouch_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasDeathtouch_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.deathtouch) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDeathtouch_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasDeathtouch_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasDeathtouch_push]; exact Bool.or_false _
  | _ => exact hasDeathtouch_push acc _

private theorem resolveProtectionKeywords_foldl_hasDeathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasDeathtouch
        (ks.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasDeathtouch acc || ks.any (· == Keyword.deathtouch)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepDeathtouch_hasDeathtouch, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.deathtouch`. -/
theorem resolveProtectionKeywords_hasDeathtouch (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDeathtouch (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDeathtouch ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasDeathtouch, hasDeathtouch_eq_any_list ks]
  have hempty : KeywordAbility.hasDeathtouch #[] = false := by
    simp [KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepDeathtouch_countSimple_deathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepDeathtouch src cmdId? dropUnchosen acc k) .deathtouch =
      KeywordAbility.countSimple acc .deathtouch +
        if (k == Keyword.deathtouch) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        .deathtouch =
        KeywordAbility.countSimple a .deathtouch := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_deathtouch_push]
        change KeywordAbility.countSimple a .deathtouch +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepDeathtouch
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.deathtouch) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.deathtouch) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_deathtouch_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_deathtouch_push]; exact Nat.add_zero _
  | _ => exact countSimple_deathtouch_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_deathtouch (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (ks.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) acc) .deathtouch =
      KeywordAbility.countSimple acc .deathtouch +
        ks.foldl (fun n k => if k == Keyword.deathtouch then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepDeathtouch_countSimple_deathtouch]
    by_cases hk : (k == Keyword.deathtouch) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDeathtouch_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.deathtouch`. -/
theorem resolveProtectionKeywords_countSimple_deathtouch (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .deathtouch =
      KeywordAbility.countSimple ks .deathtouch := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDeathtouch src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_deathtouch]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.2a,e: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded deathtouch status. -/
theorem baseKeywordsWithCounters_lki_hasDeathtouch (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDeathtouch o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasDeathtouch o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.2a: A face-down masked non-LKI object has no printed deathtouch in
`baseKeywordsWithCounters`; it has deathtouch there iff it has a deathtouch counter. -/
theorem baseKeywordsWithCounters_faceDown_hasDeathtouch_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .deathtouch := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasDeathtouch_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.2a,d: A face-up non-LKI object in ANY zone (`o.zone`
unconstrained) has deathtouch in `baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base
card has deathtouch or it has a deathtouch counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasDeathtouch_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDeathtouch (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasDeathtouch (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .deathtouch := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasDeathtouch_iff, resolveProtectionKeywords_hasDeathtouch,
    keywordCounterAbilities_hasDeathtouch_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDeathtouch_applyTextChanges]

/-- CR 113.7a / 702.2a,e: On an LKI snapshot, `Game.hasDeathtouch` evaluates directly to
`KeywordAbility.hasDeathtouch o.printed.keywords`. -/
theorem hasDeathtouch_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasDeathtouch o = KeywordAbility.hasDeathtouch o.printed.keywords := by
  unfold hasDeathtouch hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasDeathtouch o o.printed.keywords false

/-- CR 613.1f / 702.2a: `"loses all abilities"` (`AbilityRemoval.all`) removes deathtouch. -/
theorem applyLayer6Removal_all_hasDeathtouch (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDeathtouch (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.2a: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
deathtouch unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_deathtouch (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDeathtouch st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDeathtouch_iff_mem, KeywordAbility.hasDeathtouch_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.2a: `"loses [keywords]"` removes deathtouch when
`Keyword.deathtouch ∈ ks`. -/
theorem applyLayer6Removal_loseDeathtouch_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.deathtouch ∈ ks) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hdt
  rw [KeywordAbility.hasDeathtouch_iff_mem, Array.mem_filter] at hdt
  rcases hdt with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.deathtouch (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.2a: `"loses [keywords]"` leaves deathtouch untouched when
`Keyword.deathtouch ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_deathtouch (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.deathtouch ∉ ks) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDeathtouch st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDeathtouch_iff_mem, KeywordAbility.hasDeathtouch_iff_mem,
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
        have hsk : sk = .deathtouch := (simpleKeyword_beq_deathtouch_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.2f: Layer-6 ability removals never increase the count of deathtouch
instances. -/
theorem applyLayer6Removal_countSimple_deathtouch_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .deathtouch ≤
      KeywordAbility.countSimple st.kw .deathtouch := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_deathtouch_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_deathtouch_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] .deathtouch ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.2a: Any Layer-6 entry whose `addKw` contains deathtouch grants deathtouch
to the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDeathtouch_of_addDeathtouch (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDeathtouch e.addKw = true) :
    KeywordAbility.hasDeathtouch
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDeathtouch_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDeathtouch_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDeathtouch_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.2f: Applying any Layer-6 entry preserves the single-instance deathtouch
bound `countSimple ... .deathtouch ≤ 1`. -/
theorem applyLayer6Entry_countSimple_deathtouch_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .deathtouch ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw .deathtouch ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_deathtouch_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_deathtouch_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_deathtouch_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_deathtouch_le_one _ _ hbase

/-- CR 613.1f / 702.2a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasDeathtouch`. -/
theorem evalLayer6Fast_hasDeathtouch_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDeathtouch (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDeathtouch (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDeathtouch (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed deathtouch. -/
theorem mkLayer6InitState_masked_hasDeathtouch (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDeathtouch
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasDeathtouch, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f / 702.2a,d: For any unmasked, unstripped object in ANY zone (`o.zone`
unconstrained), `mkLayer6InitState` preserves `KeywordAbility.hasDeathtouch bc.keywords` when
tracking keywords (`trackKw = true`), regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasDeathtouch (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDeathtouch
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasDeathtouch bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasDeathtouch]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDeathtouch_applyTextChanges]

/-- CR 613.1f / 702.2f: `mkLayer6InitState` produces at most as many deathtouch instances as
the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_deathtouch_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .deathtouch ≤
      KeywordAbility.countSimple bc.keywords .deathtouch := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_deathtouch]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_deathtouch]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.2f: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of deathtouch instances. -/
theorem finalizeLayer6State_countSimple_deathtouch_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .deathtouch ≤
      KeywordAbility.countSimple st.kw .deathtouch := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_deathtouch_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_deathtouch_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_deathtouch_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.2f: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... .deathtouch ≤ 1` across arbitrary numbers of grants, counters, and
removals. -/
theorem evalLayer6Loop_countSimple_deathtouch_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .deathtouch ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_deathtouch_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.2f: `runLayer6Entries` preserves `countSimple ... .deathtouch ≤ 1` whenever
`initState` has at most one deathtouch instance and `finalize` does not increase deathtouch
count. -/
theorem runLayer6Entries_countSimple_deathtouch_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .deathtouch ≤
      KeywordAbility.countSimple s.kw .deathtouch)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .deathtouch ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .deathtouch ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_deathtouch_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_deathtouch_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.2f: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one
deathtouch instance on any object whose base card (or LKI snapshot) has at most one printed
deathtouch instance (`hle`), regardless of deathtouch counters, Auras, Equipment, static
abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_deathtouch_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .deathtouch ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw .deathtouch ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_deathtouch]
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
      apply runLayer6Entries_countSimple_deathtouch_le_one
      · intro s
        exact finalizeLayer6State_countSimple_deathtouch_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_deathtouch_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.2f / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem evalLayer6Fast_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .deathtouch ≤ 1 :=
  evalLayer6Aux_countSimple_deathtouch_le_one g false .full 2 o hle

/-- CR 702.2f / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem evalLayer6_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .deathtouch ≤ 1 :=
  evalLayer6Aux_countSimple_deathtouch_le_one g true .full 2 o hle

/-- CR 702.2f / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.deathtouch`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed deathtouch
instance (`hle`). -/
theorem currentKeywords_deathtouch_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .deathtouch ≤ 1 :=
  evalLayer6Aux_countSimple_deathtouch_le_one g false .keywords 2 o hle

/-- CR 702.2f / 613.1f: Exact deathtouch-instance count in `Game.currentKeywords g o` (`1` if
`g.hasDeathtouch o = true` and `0` if `g.hasDeathtouch o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed deathtouch instance (`hle`). -/
theorem currentKeywords_deathtouch_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .deathtouch ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .deathtouch =
      if g.hasDeathtouch o then 1 else 0 := by
  have hbound := currentKeywords_deathtouch_count_le_one g o hle
  cases hdt : g.hasDeathtouch o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) .deathtouch :=
      (KeywordAbility.countSimple_deathtouch_pos_iff _).mpr hdt
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_deathtouch_eq_zero_of_not_hasDeathtouch hdt

/-! ### 5. CR 702.2d–e / CR 113.7a / CR 608.2h / CR 702.26b — Multi-Zone & LKI Damage Sources -/

/-- CR 113.7a / 613.1f / 702.2e: `Game.snapshot g o` records the exact Layer-6 deathtouch
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasDeathtouch_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasDeathtouch = KeywordAbility.hasDeathtouch (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.2e: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on deathtouch. -/
theorem snapshot_hasDeathtouch_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasDeathtouch = KeywordAbility.hasDeathtouch (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasDeathtouch_eq_evalLayer6 g o

/-- CR 702.2e / 113.7a / 608.2h: Reconstructing an LKI `GameObject` from an `EventObject`
snapshot via `lkiEventObjectAsGameObject` preserves its exact `hasDeathtouch` status
(neither changeling merging nor toxic injection alters deathtouch). -/
theorem hasDeathtouch_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasDeathtouch (lkiEventObjectAsGameObject eo prepared) = eo.hasDeathtouch := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  rw [hasDeathtouch_lkiSnapshot g _ hlki]
  change KeywordAbility.hasDeathtouch
      (let kws := if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
                  else eo.keywords
       if eo.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic eo.toxic)
       else kws) =
    KeywordAbility.hasDeathtouch eo.keywords
  have hchg : KeywordAbility.hasDeathtouch
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasDeathtouch eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasDeathtouch_iff]
      have hno : KeywordAbility.hasDeathtouch #[Keyword.changeling] = false := by
        rw [hasDeathtouch_eq_any_list]
        rfl
      simp [hno]
  generalize hkws :
      (if eo.changeling then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = kws at hchg ⊢
  dsimp only
  split
  · rw [hasDeathtouch_push]
    have htox : (KeywordAbility.toxic eo.toxic == Keyword.deathtouch) = false := rfl
    rw [htox, Bool.or_false]
    exact hchg
  · exact hchg

/-- CR 702.2e / 113.7a / 608.2h: `damageSourceObjectFromLki` preserves `eo.hasDeathtouch`. -/
theorem hasDeathtouch_damageSourceObjectFromLki (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasDeathtouch (damageSourceObjectFromLki eo prepared) = eo.hasDeathtouch :=
  hasDeathtouch_lkiEventObjectAsGameObject g eo prepared

/-- CR 702.2d: Any non-battlefield object present at `sid` (on the stack, in a graveyard, in
exile, in hand, in command zone, etc.) is resolved live by `Game.findLiveSourceObject?`. -/
theorem findLiveSourceObject?_some_of_nonBattlefield (g : Game) (sid : ObjectId)
    (o : GameObject) (hfind : g.findObject? sid = some o)
    (hnonBf : o.zone ≠ .battlefield) :
    g.findLiveSourceObject? sid = some o := by
  unfold findLiveSourceObject?
  rw [hfind]
  have hne : (o.zone == .battlefield) = false := by
    cases h : o.zone with
    | battlefield => exact absurd h hnonBf
    | _ => rfl
  simp [Option.filter, hne]

/-- CR 702.26b / 702.2e: A phased-out battlefield permanent is treated as absent by
`Game.findLiveSourceObject?` so callers fall back to its pre-departure LKI snapshot. -/
theorem findLiveSourceObject?_none_of_phasedOut (g : Game) (sid : ObjectId)
    (o : GameObject) (hfind : g.findObject? sid = some o)
    (hbf : o.zone = .battlefield) (hph : o.status.phasedOut = true) :
    g.findLiveSourceObject? sid = none := by
  unfold findLiveSourceObject?
  rw [hfind]
  have hzb : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp [Option.filter, hbf, hph, hzb]

/-- CR 702.2e / 113.7a / 608.2h: When the damage source recorded in `eo` is no longer live
(having changed zones or phased out), `Game.damageSourceFromSnapshot` reconstructs an LKI
`GameObject` whose `hasDeathtouch` equals `eo.hasDeathtouch`. -/
theorem hasDeathtouch_damageSourceFromSnapshot_departed (g : Game) (eo : EventObject)
    (hdep : eo.id.bind g.findLiveSourceObject? = none) :
    g.hasDeathtouch (g.damageSourceFromSnapshot eo) = eo.hasDeathtouch := by
  unfold damageSourceFromSnapshot
  rw [hdep]
  exact hasDeathtouch_damageSourceObjectFromLki g eo _

/-- When the damage source recorded in `eo` is still live, `Game.damageSourceFromSnapshot`
returns that live `GameObject`. -/
theorem damageSourceFromSnapshot_live (g : Game) (eo : EventObject) (live : GameObject)
    (hlive : eo.id.bind g.findLiveSourceObject? = some live) :
    g.damageSourceFromSnapshot eo = live := by
  unfold damageSourceFromSnapshot
  rw [hlive]

/-- CR 702.2e / 113.7a / 608.2h: When `sid` is no longer live and has LKI snapshot `eo`,
`Game.damageSourceById? sid` returns an LKI object with `hasDeathtouch = eo.hasDeathtouch`. -/
theorem hasDeathtouch_damageSourceById?_departed (g : Game) (sid : ObjectId)
    (eo : EventObject) (hdep : g.findLiveSourceObject? sid = none)
    (hlki : g.lastKnownBefore? sid = some eo) :
    ∃ lki : GameObject,
      g.damageSourceById? sid = some lki ∧ g.hasDeathtouch lki = eo.hasDeathtouch := by
  unfold damageSourceById?
  rw [hdep]
  dsimp only [Option.orElse]
  rw [hlki]
  exact ⟨_, rfl, hasDeathtouch_damageSourceObjectFromLki g eo _⟩

/-- CR 702.2e / 113.7a / 608.2h: When `src` is no longer live and has LKI snapshot `eo`,
`Game.snapshotDamageSource` uses `eo`, preserving `eo.hasDeathtouch`. -/
theorem snapshotDamageSource_departed_hasDeathtouch (g : Game) (src : GameObject)
    (eo : EventObject) (hdep : g.findLiveSourceObject? src.id = none)
    (hlki : g.lastKnownBefore? src.id = some eo) :
    (g.snapshotDamageSource src).hasDeathtouch = eo.hasDeathtouch := by
  unfold snapshotDamageSource
  simp [hdep, hlki]

/-- CR 702.2e / 113.7a / 608.2h: When `sid` is no longer live, `Game.damageSourceEventById?`
falls back directly to `g.lastKnownBefore? sid`. -/
theorem damageSourceEventById?_departed (g : Game) (sid : ObjectId)
    (hdep : g.findLiveSourceObject? sid = none) :
    g.damageSourceEventById? sid = g.lastKnownBefore? sid := by
  unfold damageSourceEventById?
  rw [hdep]

/-- CR 702.2e / 113.7a / 608.2h: When the source in `eo` is no longer live,
`Game.refreshOrKeepDamageSnapshot` preserves `eo` unchanged (including `eo.hasDeathtouch`). -/
theorem refreshOrKeepDamageSnapshot_departed (g : Game) (eo : EventObject)
    (hdep : eo.id.bind g.findLiveSourceObject? = none) :
    g.refreshOrKeepDamageSnapshot eo = eo := by
  unfold refreshOrKeepDamageSnapshot
  rw [hdep]

/-! ### 6. CR 702.2b,d / CR 120.8 / CR 704.3 / CR 704.5f–h / CR 702.12b — Event Tracking & SBA Destruction -/

/-- Base case: with an empty event journal, no permanent has been dealt deathtouch damage
since the last SBA check. -/
theorem deathtouchDealtSinceLastSba_empty_events (g : Game) (id : ObjectId)
    (hemp : g.events = #[]) :
    g.deathtouchDealtSinceLastSba id = false := by
  unfold deathtouchDealtSinceLastSba
  simp only [hemp, Array.size_empty, Std.Legacy.Range.forIn'_eq_forIn'_range']
  rfl

/-- CR 702.2b / 704.5h: Once `.engine .sbaChecked` is appended as the latest event in
`g.events`, `Game.deathtouchDealtSinceLastSba` resets to `false` for every permanent. -/
theorem deathtouchDealtSinceLastSba_of_last_sbaChecked (g : Game) (id : ObjectId)
    (prev : Array GameEvent) (ev : GameEvent)
    (hevs : g.events = prev.push ev)
    (hch : ev.change = .engine .sbaChecked) :
    g.deathtouchDealtSinceLastSba id = false := by
  unfold deathtouchDealtSinceLastSba
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done_dt g.events.size (none, ()) _ (by omega) (some false, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]

/-- CR 702.2b,d / 704.5h: Whenever the latest event in `g.events` is a damage-dealt batch
containing a packet `pkt` with `pkt.amount > 0`, `pkt.source.hasDeathtouch = true`, and
`pkt.recipient = .permanent c` with `c.id = some id`—regardless of `pkt.source.zone`
(CR 702.2d) or `pkt.combat`—`Game.deathtouchDealtSinceLastSba g id = true`. -/
theorem deathtouchDealtSinceLastSba_of_last_dealt_pos (g : Game) (id : ObjectId)
    (prev : Array GameEvent) (ev : GameEvent) (pkts : Array DamagePacket)
    (pkt : DamagePacket) (c : EventObject)
    (hevs : g.events = prev.push ev)
    (hch : ev.change = .rules (.damage (.dealt pkts)))
    (hpkt : pkt ∈ pkts)
    (hamt : pkt.amount > 0)
    (hdt : pkt.source.hasDeathtouch = true)
    (hrec : pkt.recipient = .permanent c)
    (hid : c.id = some id) :
    g.deathtouchDealtSinceLastSba id = true := by
  unfold deathtouchDealtSinceLastSba
  have hsz : g.events.size = prev.size + 1 := by rw [hevs, Array.size_push]
  have hlast : g.events[g.events.size - 1]'(by omega) = ev := by simp [hevs]
  rw [range_forIn'_zero_done_dt g.events.size (none, ()) _ (by omega) (some true, ())]
  · rfl
  · intro _
    have h0 : g.events[g.events.size - 1 - 0]'(by omega) = ev := hlast
    dsimp only
    rw [h0, hch]
    dsimp only
    split
    · rfl
    · rename_i hnot
      exfalso
      apply hnot
      rw [← Array.any_toList, List.any_eq_true]
      refine ⟨pkt, Array.mem_toList_iff.mpr hpkt, ?_⟩
      simp only [hamt, decide_true, hdt, hrec, hid, Bool.and_self, Bool.true_and]
      change (id == id) = true
      exact objectId_beq_self_deathtouch id

/-- CR 702.2b,d / 704.5h: Appending `GameEvent.damaged turn src target amt combat cause` with
`amt > 0`, `src.hasDeathtouch = true`, and `target.id = some id` sets
`Game.deathtouchDealtSinceLastSba g id = true` (for any `src.zone` and either combat or
noncombat damage). -/
theorem deathtouchDealtSinceLastSba_of_last_damaged_pos (g : Game) (id : ObjectId)
    (prev : Array GameEvent) (turn amt : Nat) (src target : EventObject)
    (combat : Bool) (cause : EventCause)
    (hevs : g.events = prev.push (GameEvent.damaged turn src target amt combat cause))
    (hamt : amt > 0)
    (hdt : src.hasDeathtouch = true)
    (hid : target.id = some id) :
    g.deathtouchDealtSinceLastSba id = true :=
  deathtouchDealtSinceLastSba_of_last_dealt_pos g id prev _
    #[{ source := src, recipient := .permanent target, amount := amt, combat := combat }]
    { source := src, recipient := .permanent target, amount := amt, combat := combat }
    target hevs rfl (by simp) hamt hdt rfl hid

private theorem deathtouchDealtSinceLastSba_push_skip (g g' : Game) (id : ObjectId)
    (ev : GameEvent) (hevs : g'.events = g.events.push ev)
    (hskip :
      match ev.change with
      | .engine .sbaChecked => False
      | .rules (.damage (.dealt pkts)) =>
        ∀ pkt ∈ pkts,
          pkt.amount > 0 → pkt.source.hasDeathtouch = true →
            ∀ c, pkt.recipient = .permanent c → c.id ≠ some id
      | _ => True) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  unfold deathtouchDealtSinceLastSba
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
    exact range_forIn'_succ_yield_dt g.events.size (none, ()) f f' h0 hsh
  rw [hrew g'.events.size hsz]
  · intro _
    dsimp only
    have h0 : g'.events[g'.events.size - 1 - 0]'(by omega) = ev := by simp [hevs]
    rw [h0]
    cases hch : ev.change with
    | engine ec =>
      cases ec with
      | sbaChecked => rw [hch] at hskip; exact False.elim hskip
      | _ => rfl
    | rules rc =>
      cases rc with
      | damage dc =>
        cases dc with
        | dealt pkts =>
          rw [hch] at hskip
          dsimp only at hskip ⊢
          split
          · rename_i hany
            exfalso
            rw [← Array.any_toList, List.any_eq_true] at hany
            rcases hany with ⟨pkt, hpktMem, hcond⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨hamt, hdt⟩, hrec⟩
            cases hr : pkt.recipient with
            | permanent c =>
              rw [hr] at hrec
              dsimp only at hrec
              have hcid : c.id = some id := by
                cases hco : c.id with
                | none => rw [hco] at hrec; exact Bool.noConfusion hrec
                | some cid =>
                  rw [hco] at hrec
                  exact congrArg some ((objectId_beq_iff_deathtouch cid id).mp hrec)
              exact hskip pkt (Array.mem_toList_iff.mp hpktMem) hamt hdt c hr hcid
            | player _ => rw [hr] at hrec; exact Bool.noConfusion hrec
            | battle _ => rw [hr] at hrec; exact Bool.noConfusion hrec
          · rfl
        | _ => rfl
      | _ => rfl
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

/-- CR 120.8 / 702.2b: Recording `0` damage from any source (even one with deathtouch) leaves
`Game.deathtouchDealtSinceLastSba` unchanged. -/
theorem deathtouchDealtSinceLastSba_push_zero_damage_eq (g g' : Game) (id : ObjectId)
    (turn : Nat) (src target : EventObject) (combat : Bool) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damaged turn src target 0 combat cause)) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id _ hevs
  intro pkt hpkt hamt
  rw [← Array.mem_toList_iff] at hpkt
  change pkt ∈ [{ source := src, recipient := .permanent target, amount := 0, combat := combat }] at hpkt
  rw [List.mem_singleton] at hpkt
  subst hpkt
  dsimp only at hamt
  omega

/-- CR 702.2b: Recording a damage-dealt batch where every packet's source lacks deathtouch leaves
`Game.deathtouchDealtSinceLastSba` unchanged. -/
theorem deathtouchDealtSinceLastSba_push_non_deathtouch_eq (g g' : Game) (id : ObjectId)
    (ev : GameEvent) (pkts : Array DamagePacket)
    (hevs : g'.events = g.events.push ev)
    (hch : ev.change = .rules (.damage (.dealt pkts)))
    (hnoDt : ∀ pkt ∈ pkts, pkt.source.hasDeathtouch = false) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id ev hevs
  rw [hch]
  intro pkt hpkt _ hdt
  exact absurd (hdt.symm.trans (hnoDt pkt hpkt)) (by decide)

/-- CR 702.2b: Recording damage dealt to a player (`GameEvent.damagedPlayer`) leaves
`Game.deathtouchDealtSinceLastSba` unchanged for every permanent. -/
theorem deathtouchDealtSinceLastSba_push_damagedPlayer_eq (g g' : Game) (id : ObjectId)
    (turn amt : Nat) (src : EventObject) (p : PlayerId) (combat : Bool) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damagedPlayer turn src p amt combat cause)) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id _ hevs
  intro pkt hpkt _ _ c hrec
  rw [← Array.mem_toList_iff] at hpkt
  change pkt ∈ [{ source := src, recipient := .player p, amount := amt, combat := combat }] at hpkt
  rw [List.mem_singleton] at hpkt
  subst hpkt
  exact DamageRecipient.noConfusion hrec

/-- CR 702.2b: Recording damage dealt to a different permanent (`target.id ≠ some id`) leaves
`Game.deathtouchDealtSinceLastSba g id` unchanged. -/
theorem deathtouchDealtSinceLastSba_push_other_permanent_eq (g g' : Game) (id : ObjectId)
    (turn amt : Nat) (src target : EventObject) (combat : Bool) (cause : EventCause)
    (hevs : g'.events = g.events.push (GameEvent.damaged turn src target amt combat cause))
    (hne : target.id ≠ some id) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id _ hevs
  intro pkt hpkt _ _ c hrec
  rw [← Array.mem_toList_iff] at hpkt
  change pkt ∈ [{ source := src, recipient := .permanent target, amount := amt, combat := combat }] at hpkt
  rw [List.mem_singleton] at hpkt
  subst hpkt
  cases hrec
  exact hne

/-- Appending any event that is neither `.engine .sbaChecked` nor `.rules (.damage (.dealt _))`
(such as `GameEvent.damageMarked`, `GameEvent.putCounters`, or `.logMsg`) preserves
`Game.deathtouchDealtSinceLastSba`. -/
theorem deathtouchDealtSinceLastSba_push_other_event_eq (g g' : Game) (id : ObjectId)
    (ev : GameEvent) (hevs : g'.events = g.events.push ev)
    (hnotSba : ev.change ≠ .engine .sbaChecked)
    (hnotDealt : ∀ pkts, ev.change ≠ .rules (.damage (.dealt pkts))) :
    g'.deathtouchDealtSinceLastSba id = g.deathtouchDealtSinceLastSba id := by
  apply deathtouchDealtSinceLastSba_push_skip g g' id ev hevs
  cases hch : ev.change with
  | engine ec =>
    cases ec with
    | sbaChecked => exact absurd hch hnotSba
    | _ => trivial
  | rules rc =>
    cases rc with
    | damage dc =>
      cases dc with
      | dealt pkts => exact absurd hch (hnotDealt pkts)
      | _ => trivial
    | _ => trivial

/-- CR 702.2b / 704.5g–h: Every non-indestructible battlefield creature with positive toughness
that has been dealt damage by a source with deathtouch since the last SBA check is scheduled
for destruction (`verb = some .destroy`) in `SbaCreatureVictimsSpec`—as `.deathtouchDamage`
when marked damage is below toughness, or as `.lethalDamage` when marked damage already meets
or exceeds toughness. -/
theorem SbaCreatureVictimsSpec.deathtouch_destroys_non_indestructible_creature {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htpos : 0 < g.toughness o)
    (hdt : g.deathtouchDealtSinceLastSba o.id = true)
    (hnoInd : g.hasIndestructible o = false) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧
      (m.sba = .deathtouchDamage ∨ m.sba = .lethalDamage) ∧
      m.verb = some .destroy := by
  by_cases hdmg : o.status.damage ≥ g.toughness o
  · rcases hspec.lethalDamage_included o hbf hcr htpos hdmg hnoInd with ⟨m, hm, hid, hsba, hverb⟩
    exact ⟨m, hm, hid, Or.inr hsba, hverb⟩
  · rcases hspec.deathtouchDamage_included o hbf hcr htpos hdmg hdt hnoInd with
      ⟨m, hm, hid, hsba, hverb⟩
    exact ⟨m, hm, hid, Or.inl hsba, hverb⟩

/-- CR 702.2b / 704.5h / 702.12b: Every `.deathtouchDamage` move in a valid SBA creature-victim
list is backed by a non-indestructible positive-toughness battlefield creature `o` with
`g.deathtouchDealtSinceLastSba o.id = true`, marked damage below toughness, and
`m.verb = some .destroy`. -/
theorem SbaCreatureVictimsSpec.deathtouch_sba_requires_witness {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    {m : SbaGraveyardMove} (hm : m ∈ victims) (hsba : m.sba = .deathtouchDamage) :
    ∃ o ∈ g.battlefield,
      o.id = m.objectId ∧ g.isCreature o = true ∧ 0 < g.toughness o ∧
      ¬(o.status.damage ≥ g.toughness o) ∧
      g.deathtouchDealtSinceLastSba o.id = true ∧
      g.hasIndestructible o = false ∧
      m.verb = some .destroy := by
  rcases hspec.sound m hm with ⟨o, hbf, hid, hcr, hcase⟩
  rcases hcase with ⟨_, hz, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨ht, hnodmg, hdt, hind, _, hverb⟩
  · rw [hz] at hsba; exact StateBasedAction.noConfusion hsba
  · rw [hl] at hsba; exact StateBasedAction.noConfusion hsba
  · exact ⟨o, hbf, hid, hcr, ht, hnodmg, hdt, hind, hverb⟩

/-- CR 702.2b / 702.12b / 704.5h (under `Game.DistinctObjectIds`): An indestructible battlefield
creature `o` with positive toughness is exempt from CR 704.5h deathtouch SBA destruction even
when `g.deathtouchDealtSinceLastSba o.id = true`. -/
theorem SbaCreatureVictimsSpec.deathtouch_exempt_of_indestructible {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o) (hind : g.hasIndestructible o = true)
    (_hdt : g.deathtouchDealtSinceLastSba o.id = true)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id :=
  hspec.indestructible_creature_excluded_of_distinctIds hdist o hbf htpos hind hbfSub

/-- CR 702.2b / 704.5f: A battlefield creature with toughness `≤ 0` (even if dealt deathtouch
damage) dies via CR 704.5f (`sba = .zeroOrLessToughness`, `verb = some .put`) rather than
CR 704.5h deathtouch destruction (matching CR 702.2b's "toughness greater than 0" clause). -/
theorem SbaCreatureVictimsSpec.deathtouch_zero_toughness_uses_zeroOrLessToughness {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (hcr : g.isCreature o = true) (htle : g.toughness o ≤ 0)
    (_hdt : g.deathtouchDealtSinceLastSba o.id = true) :
    ∃ m ∈ victims,
      m.objectId = o.id ∧ m.sba = .zeroOrLessToughness ∧ m.verb = some .put :=
  hspec.zeroToughness_included o hbf hcr htle

/-- CR 704.5f–h / 702.2b (under `Game.DistinctObjectIds`): A battlefield creature with positive
toughness, marked damage strictly less than toughness, and
`g.deathtouchDealtSinceLastSba o.id = false` is NOT scheduled in SBA `victims`. -/
theorem SbaCreatureVictimsSpec.not_mem_of_no_deathtouch_and_nonlethal {g : Game}
    {victims : Array SbaGraveyardMove} (hspec : SbaCreatureVictimsSpec g victims)
    (hdist : DistinctObjectIds g.objects)
    (o : GameObject) (hbf : o ∈ g.battlefield)
    (htpos : 0 < g.toughness o)
    (hnodmg : o.status.damage < g.toughness o)
    (hnoDt : g.deathtouchDealtSinceLastSba o.id = false)
    (hbfSub : ∀ x ∈ g.battlefield, x ∈ g.objects) :
    ∀ m ∈ victims, m.objectId ≠ o.id := by
  intro m hm heq
  rcases hspec.sound m hm with ⟨x, hxbf, hxid, _, hcase⟩
  have hxeq : x = o := by
    rcases Array.mem_iff_getElem.mp (hbfSub x hxbf) with ⟨i, hi, rfl⟩
    rcases Array.mem_iff_getElem.mp (hbfSub o hbf) with ⟨j, hj, rfl⟩
    have hij : i = j := hdist i j hi hj (hxid.trans heq)
    subst hij
    rfl
  subst hxeq
  rcases hcase with ⟨htle, _, _⟩ | ⟨_, hdmg, _, _, _⟩ | ⟨_, _, hdt, _, _, _⟩
  · omega
  · omega
  · exact Bool.noConfusion (hnoDt.symm.trans hdt)

/-- CR 702.2b / 704.3 / 704.5g–h: Direct assumption-guarantee theorem on
`Game.runSingleSbaPassWith`: whenever `runSweep` and `runSweep'` agree on every `victims`
array that includes a destruction move (`verb = some .destroy`, `.deathtouchDamage` or
`.lethalDamage`) for every non-indestructible positive-toughness battlefield creature with
`deathtouchDealtSinceLastSba o.id = true`, `Game.runSingleSbaPassWith` produces the exact same
result under both callbacks. -/
theorem runSingleSbaPassWith_congr_of_deathtouch_victims (g : Game)
    (flushLinkedExile : Game → Game)
    (runSweep runSweep' : Game → Array SbaGraveyardMove → Array GameObject →
      Array SbaGraveyardMove → Array SbaGraveyardMove → Array ObjectId →
      Array ObjectId → Array ObjectId → Array (ObjectId × ObjectId) →
      Array (ObjectId × ObjectId) → Array (PlayerId × String × Array ObjectId) →
      Bool → Game × (Bool × Bool))
    (hcongr : ∀ (g0 st : Game) victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed,
      (∀ o ∈ g0.battlefield,
        g0.isCreature o = true → 0 < g0.toughness o →
        g0.deathtouchDealtSinceLastSba o.id = true → g0.hasIndestructible o = false →
        ∃ m ∈ victims,
          m.objectId = o.id ∧
          (m.sba = .deathtouchDamage ∨ m.sba = .lethalDamage) ∧
          m.verb = some .destroy) →
      runSweep st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed =
      runSweep' st victims g0.battlefield pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed) :
    g.runSingleSbaPassWith flushLinkedExile runSweep =
      g.runSingleSbaPassWith flushLinkedExile runSweep' :=
  runSingleSbaPassWith_congr_of_victims_spec g flushLinkedExile runSweep runSweep'
    (fun g0 st victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed hspec =>
      hcongr g0 st victims pwMoves sagaMoves tokensOutsideBf copiesOutside
        illegalAuras illegalEquips illegalCreatureAtts legendGroups changed
        (fun o hbf hcr htpos hdt hnoInd =>
          hspec.deathtouch_destroys_non_indestructible_creature o hbf hcr htpos hdt hnoInd))

/-! ### 7. CR 702.2c / CR 510.1c / CR 702.19b / CR 120.4a — Combat Assignment, Trample & Excess Damage -/

/-- CR 702.2c / 702.19b: Once any combat-damage assignment `a ∈ already` from a live source with
`g.hasDeathtouch src = true` assigns a positive amount of damage to `o.id`, `Game.lethalRemaining`
for `o` is `0`—regardless of `o`'s toughness, marked damage, or whether the next assigning
source has deathtouch. -/
theorem lethalRemaining_zero_of_already_deathtouch (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool)
    (a : CreatureCombatAssignment) (src : GameObject) (amt : Int)
    (ha : a ∈ already)
    (hpair : (o.id, amt) ∈ a.toCreatures)
    (hamt : 0 < amt)
    (hfind : g.findObject? a.source = some src)
    (hdt : g.hasDeathtouch src = true) :
    g.lethalRemaining o already fromDeathtouch = 0 := by
  unfold lethalRemaining
  dsimp only
  split
  · rfl
  · rename_i hnot
    exfalso
    apply hnot
    rw [Bool.or_eq_true]
    right
    rw [← Array.any_toList, List.any_eq_true]
    refine ⟨a, Array.mem_toList_iff.mpr ha, ?_⟩
    rw [Bool.and_eq_true]
    constructor
    · rw [← Array.any_toList, List.any_eq_true]
      refine ⟨(o.id, amt), Array.mem_toList_iff.mpr hpair, ?_⟩
      simp only [objectId_beq_self_deathtouch, Bool.true_and, decide_eq_true_eq]
      omega
    · rw [hfind]
      exact hdt

/-- CR 702.2c / 702.19b: When `o` still has positive remaining toughness and no prior deathtouch
assignment in `already`, an incoming source with deathtouch (`fromDeathtouch = true`) needs
only `1` damage to satisfy `Game.lethalRemaining` (regardless of how large `g.toughness o`
is). -/
theorem lethalRemaining_one_of_fromDeathtouch (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment)
    (hpos : 0 < g.toughness o - o.status.damage - damageAssignedTo already o.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == o.id && decide (p.2 > 0)) &&
          match g.findObject? a.source with
          | some src => g.hasDeathtouch src
          | none => false) = false) :
    g.lethalRemaining o already true = 1 := by
  simpa using lethalRemaining_indestructible_independent g o already true hpos hnoDt

/-- CR 702.2c / 702.19b: For any incoming source with deathtouch (`fromDeathtouch = true`),
`Game.lethalRemaining` is unconditionally at most `1`. -/
theorem lethalRemaining_le_one_of_fromDeathtouch (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) :
    g.lethalRemaining o already true ≤ 1 := by
  unfold lethalRemaining
  dsimp only
  split
  · omega
  · simp

/-- CR 702.2c / 702.19b: Having deathtouch (`fromDeathtouch = true`) never increases
`Game.lethalRemaining` relative to lacking deathtouch (`fromDeathtouch = false`). -/
theorem lethalRemaining_deathtouch_le_without (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) :
    g.lethalRemaining o already true ≤ g.lethalRemaining o already false := by
  unfold lethalRemaining
  dsimp only
  split
  · omega
  · rename_i hnot
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnot
    simp only [↓reduceIte, Bool.false_eq_true]
    have hnonneg : 0 ≤ max (g.toughness o - o.status.damage - damageAssignedTo already o.id) 0 :=
      Int.le_max_right _ 0
    have hne0 : max (g.toughness o - o.status.damage - damageAssignedTo already o.id) 0 ≠ 0 :=
      hnot.1
    omega

/-- CR 510.1c / 702.19b: When marked and already-assigned damage already cover `o`'s toughness,
`Game.lethalRemaining` is `0` regardless of `fromDeathtouch`. -/
theorem lethalRemaining_zero_of_toughness_covered (g : Game) (o : GameObject)
    (already : Array CreatureCombatAssignment) (fromDeathtouch : Bool)
    (hcov : g.toughness o - o.status.damage - damageAssignedTo already o.id ≤ 0) :
    g.lethalRemaining o already fromDeathtouch = 0 := by
  unfold lethalRemaining
  dsimp only
  have hmax : max (g.toughness o - o.status.damage - damageAssignedTo already o.id) 0 = 0 := by
    omega
  simp [hmax]

/-- CR 702.2c / 702.19b: For a deathtouch attacker (`hasDeathtouch = true`), a single
`Game.trampleAssignStep` assigns at most `1` damage to blocker `b` (never exceeding `1`). -/
theorem trampleAssignStep_deathtouch_amt_le_one (g : Game) (srcId : ObjectId)
    (rem : Int) (toCreatures : Array (ObjectId × Int))
    (already : Array CreatureCombatAssignment) (b : GameObject) :
    ((trampleAssignStep g srcId true (rem, toCreatures, already) b).2.1[toCreatures.size]'(by
      simp [trampleAssignStep])).2 ≤ 1 := by
  unfold trampleAssignStep
  simp only [Array.getElem_push_eq]
  exact Int.le_trans (Int.min_le_right _ _) (lethalRemaining_le_one_of_fromDeathtouch g b already)

/-- CR 702.2c / 702.19b: For a deathtouch attacker (`hasDeathtouch = true`) with `1 ≤ rem`
remaining combat damage and a blocker `b` with positive remaining toughness and no prior
deathtouch assignment in `already`, `Game.trampleAssignStep` assigns exactly `1` damage to `b`
and leaves `rem - 1` remaining for subsequent blockers or the defending player/planeswalker. -/
theorem trampleAssignStep_deathtouch_exact_one (g : Game) (srcId : ObjectId)
    (rem : Int) (toCreatures : Array (ObjectId × Int))
    (already : Array CreatureCombatAssignment) (b : GameObject)
    (hrem : 1 ≤ rem)
    (hpos : 0 < g.toughness b - b.status.damage - damageAssignedTo already b.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == b.id && decide (p.2 > 0)) &&
          match g.findObject? a.source with
          | some src => g.hasDeathtouch src
          | none => false) = false) :
    trampleAssignStep g srcId true (rem, toCreatures, already) b =
      (rem - 1,
       toCreatures.push (b.id, 1),
       already.push { source := srcId, toCreatures := #[(b.id, 1)] }) := by
  unfold trampleAssignStep
  dsimp only
  rw [lethalRemaining_one_of_fromDeathtouch g b already hpos hnoDt]
  have hmin : min rem 1 = 1 := by omega
  simp [hmin]

private theorem creatureDamageTotal_map_one (bs : Array GameObject) :
    creatureDamageTotal { source := ⟨0⟩, toCreatures := bs.map (fun b => (b.id, (1 : Int))) } =
      Int.ofNat bs.size := by
  unfold creatureDamageTotal
  dsimp only
  rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
  suffices ∀ (xs : List GameObject) (init : Int),
      xs.foldl (fun acc _ => acc + (1 : Int)) init = init + Int.ofNat xs.length by
    have h := this bs.toList 0
    simpa [Array.length_toList] using h
  intro xs
  induction xs with
  | nil => intro init; simp
  | cons x rest ih =>
    intro init
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (init + 1)]
    change init + 1 + Int.ofNat rest.length = init + (Int.ofNat rest.length + 1)
    omega

/-- CR 702.2c / 510.1c / 702.19b (Trample + Deathtouch): For an attacking creature `src` with
both Trample (`g.hasTrample src = true`) and Deathtouch (`g.hasDeathtouch src = true`), a live
attack destination (`g.hasLiveAttackDestination src = true`), and a nonempty blocker list
`blockers := g.blockersOf src.id` with distinct object IDs, assigning `1` combat damage to each
blocker and `g.combatDamageAmount src - blockers.size` to the defending player/planeswalker is
accepted as legal (`.ok ()`) by `Game.checkCombatAssignment` whenever `asgn ∈ batch` and
`Int.ofNat blockers.size ≤ g.combatDamageAmount src`—regardless of every blocker's toughness. -/
theorem checkCombatAssignment_trample_deathtouch_one_per_blocker_ok (g : Game)
    (src : GameObject) (batch : Array CreatureCombatAssignment)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true)
    (hatk : src.status.attacking = true)
    (htramp : g.hasTrample src = true)
    (hdt : g.hasDeathtouch src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hne : (g.blockersOf src.id).isEmpty = false)
    (hnodup : ((g.blockersOf src.id).toList.map (·.id)).Nodup)
    (hdmg : Int.ofNat (g.blockersOf src.id).size ≤ g.combatDamageAmount src)
    (hmemBatch :
      ({ source := src.id
         toCreatures := (g.blockersOf src.id).map (fun b => (b.id, (1 : Int)))
         toPlayer := g.combatDamageAmount src - Int.ofNat (g.blockersOf src.id).size }
        : CreatureCombatAssignment) ∈ batch) :
    g.checkCombatAssignment
      { source := src.id
        toCreatures := (g.blockersOf src.id).map (fun b => (b.id, (1 : Int)))
        toPlayer := g.combatDamageAmount src - Int.ofNat (g.blockersOf src.id).size }
      true batch = .ok () := by
  let blockers := g.blockersOf src.id
  let asgn : CreatureCombatAssignment :=
    { source := src.id
      toCreatures := blockers.map (fun b => (b.id, (1 : Int)))
      toPlayer := g.combatDamageAmount src - Int.ofNat blockers.size }
  rw [checkCombatAssignment_ok_iff]
  refine ⟨src, hfind, hbf, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    omega
  · intro entry hentry
    rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hentry
    rcases hentry with ⟨_, _, rfl⟩
    omega
  · change ((blockers.map (fun b => (b.id, (1 : Int)))).toList.map Prod.fst).Nodup
    rw [Array.toList_map, List.map_map]
    exact hnodup
  · intro entry hentry
    rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map] at hentry
    rcases hentry with ⟨b, hbMem, rfl⟩
    exact ⟨b, Array.mem_toList_iff.mp hbMem, rfl⟩
  · simp only [↓reduceIte, legalCombatDamageRecipients, hatk, hne, hlive, Bool.not_true,
      Bool.false_eq_true, true_and]
    have htot : creatureDamageTotal asgn = Int.ofNat blockers.size :=
      creatureDamageTotal_map_one blockers
    refine ⟨by change creatureDamageTotal asgn + (g.combatDamageAmount src - Int.ofNat blockers.size) =
          g.combatDamageAmount src; omega, ?_⟩
    intro _
    refine Or.inr ⟨htramp, fun b hb => ?_⟩
    have hpair : (b.id, (1 : Int)) ∈ asgn.toCreatures := by
      rw [← Array.mem_toList_iff, Array.toList_map, List.mem_map]
      exact ⟨b, Array.mem_toList_iff.mpr hb, rfl⟩
    have hzero : g.lethalRemaining b batch false = 0 :=
      lethalRemaining_zero_of_already_deathtouch g b batch false asgn src 1
        hmemBatch hpair (by omega) hfind hdt
    omega

/-- CR 702.2c / 702.19b: For a single blocker `b` with positive remaining toughness and no prior
deathtouch assignment in `already`, `Game.defaultCombatAssignment` for a Trample + Deathtouch
attacker with `1 ≤ g.combatDamageAmount src` and a live attack destination assigns `1` damage
to `b` and `g.combatDamageAmount src - 1` to the defending player/planeswalker (regardless of
`b`'s toughness). -/
theorem defaultCombatAssignment_deathtouch_trample_single_blocker (g : Game)
    (src b : GameObject) (already : Array CreatureCombatAssignment)
    (hblk : g.blockersOf src.id = #[b])
    (htramp : g.hasTrample src = true)
    (hdt : g.hasDeathtouch src = true)
    (hlive : g.hasLiveAttackDestination src = true)
    (hdmg : 1 ≤ g.combatDamageAmount src)
    (hpos : 0 < g.toughness b - b.status.damage - damageAssignedTo already b.id)
    (hnoDt :
      already.any (fun a =>
        a.toCreatures.any (fun p => p.1 == b.id && decide (p.2 > 0)) &&
          match g.findObject? a.source with
          | some s => g.hasDeathtouch s
          | none => false) = false) :
    g.defaultCombatAssignment src true already =
      { source := src.id
        toCreatures := #[(b.id, 1)]
        toPlayer := g.combatDamageAmount src - 1 } := by
  have hfold :
      #[b].foldl (trampleAssignStep g src.id true) (g.combatDamageAmount src, #[], already) =
        (g.combatDamageAmount src - 1,
         #[(b.id, 1)],
         already.push { source := src.id, toCreatures := #[(b.id, 1)] }) := by
    rw [← Array.foldl_toList]
    change [b].foldl (trampleAssignStep g src.id true) (g.combatDamageAmount src, #[], already) = _
    simp only [List.foldl_cons, List.foldl_nil]
    exact trampleAssignStep_deathtouch_exact_one g src.id (g.combatDamageAmount src) #[] already b
      hdmg hpos hnoDt
  unfold defaultCombatAssignment
  simp only [↓reduceIte, hblk, htramp, hdt, hlive]
  have hpos1 : 0 < (#[b] : Array GameObject).size := by simp
  simp only [hpos1, ↓reduceDIte, hfold]

/-- CR 120.4a / 702.2c: For a non-planeswalker creature that has already been dealt deathtouch
damage since the last SBA check (`g.deathtouchDealtSinceLastSba o.id = true`),
`Game.lethalDamageThreshold` is `0` (all additional damage is excess damage). -/
theorem lethalDamageThreshold_zero_of_deathtouchDealt_nonPW (g : Game) (o : GameObject)
    (deathtouch : Bool)
    (hcr : g.isCreature o = true) (hnpw : g.isPlaneswalker o = false)
    (hdt : g.deathtouchDealtSinceLastSba o.id = true) :
    g.lethalDamageThreshold o deathtouch = 0 := by
  unfold lethalDamageThreshold
  simp [hcr, hnpw, hdt]

/-- CR 120.4a / 702.2c: For any non-planeswalker creature, an incoming source with deathtouch
(`deathtouch = true`) has `Game.lethalDamageThreshold o true ≤ 1`. -/
theorem lethalDamageThreshold_deathtouch_le_one_nonPW (g : Game) (o : GameObject)
    (hnpw : g.isPlaneswalker o = false) :
    g.lethalDamageThreshold o true ≤ 1 := by
  unfold lethalDamageThreshold
  simp only [hnpw, Bool.false_eq_true, ↓reduceIte, Nat.max_def]
  cases g.isCreature o with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    cases g.deathtouchDealtSinceLastSba o.id with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.min_def]
      generalize (g.toughness o - o.status.damage).toNat = rem
      by_cases h1 : rem ≤ 1
      · simp only [h1, ↓reduceIte]
        split <;> omega
      · simp only [h1, ↓reduceIte]
        split <;> omega

/-- CR 120.4a / 702.2c: For a non-planeswalker creature with remaining toughness
(`o.status.damage < g.toughness o`) and no prior deathtouch damage since the last SBA check,
`Game.lethalDamageThreshold o true = 1` (regardless of how large `g.toughness o` is). -/
theorem lethalDamageThreshold_deathtouch_one_nonPW (g : Game) (o : GameObject)
    (hcr : g.isCreature o = true) (hnpw : g.isPlaneswalker o = false)
    (hrem : o.status.damage < g.toughness o)
    (hndt : g.deathtouchDealtSinceLastSba o.id = false) :
    g.lethalDamageThreshold o true = 1 := by
  rw [lethalDamageThreshold_creature_nonPW g o true hcr hnpw hndt]
  dsimp only
  simp only [↓reduceIte, Nat.min_def]
  have hpos : 1 ≤ (g.toughness o - o.status.damage).toNat := by omega
  generalize (g.toughness o - o.status.damage).toNat = rem at hpos ⊢
  by_cases h1 : rem ≤ 1 <;> simp [h1] <;> omega

/-- CR 120.4a / 702.2c: Having deathtouch (`deathtouch = true`) never increases
`Game.lethalDamageThreshold` relative to `deathtouch = false`. -/
theorem lethalDamageThreshold_deathtouch_le_without (g : Game) (o : GameObject) :
    g.lethalDamageThreshold o true ≤ g.lethalDamageThreshold o false := by
  have hmax : ∀ a b c : Nat, a ≤ b → Nat.max a c ≤ Nat.max b c := by
    intro a b c h
    simp only [Nat.max_def]
    split <;> split <;> omega
  have hmin : ∀ a : Nat, Nat.min a 1 ≤ a := by
    intro a
    simp only [Nat.min_def]
    split <;> omega
  unfold lethalDamageThreshold
  dsimp only
  apply hmax
  cases g.isCreature o with
  | false => exact Nat.le_refl 0
  | true =>
    simp only [↓reduceIte]
    cases g.deathtouchDealtSinceLastSba o.id with
    | true => exact Nat.le_refl 0
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hmin _

/-- CR 120.4a / 702.2c: For a permanent that is both a creature and a planeswalker,
`Game.lethalDamageThreshold o true` is the maximum of the deathtouch-capped creature threshold
and its loyalty counters (deathtouch does not lower planeswalker loyalty lethal damage). -/
theorem lethalDamageThreshold_creature_planeswalker_deathtouch (g : Game) (o : GameObject)
    (hcr : g.isCreature o = true) (hpw : g.isPlaneswalker o = true) :
    g.lethalDamageThreshold o true =
      Nat.max
        (if g.deathtouchDealtSinceLastSba o.id then 0
         else Nat.min (g.toughness o - o.status.damage).toNat 1)
        o.status.loyaltyCounters := by
  unfold lethalDamageThreshold
  simp [hcr, hpw]

end Game
end Mtg.Engine
