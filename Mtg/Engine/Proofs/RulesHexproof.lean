import Mtg.Engine.Game.SpellTargets
import Mtg.Engine.Game.Attachments
import Mtg.Engine.Proofs.LayersLayer6

/-!
# CR 702.11 Hexproof Rule Proofs (`Mtg.Engine.Proofs.RulesHexproof`)

Non-precompiled Tier-B kernel-checked formal proof suite for **CR 702.11a–e,h (Hexproof)**
and its interactions with CR 101.2, CR 102.2, CR 102.3, CR 113.6, CR 113.7a, CR 114.4,
CR 115.1, CR 115.4, CR 115.10a, CR 122.1b, CR 301.5c, CR 303.4a/f, CR 305.7,
CR 601.2c, CR 603.3d, CR 608.2b, CR 611.2c, CR 612.2 / 613.1c, CR 613.1a/f,
CR 702.18a, CR 702.178b, and CR 708.2a:

- **CR 702.11a / 702.11d / 702.11e (third sentence)** (static ability AST, canonical Oracle names
  `ParamKeywordTag.hexproof.oracleName` / `ParamKeywordTag.ofOracle?` /
  `KeywordAbility.ofSimpleName?`, tag matching where both bare `Keyword.hexproof`
  and every `"hexproof from [quality]"` variant match `.param .hexproof` per
  CR 702.11d and CR 702.11e third sentence, empty `KeywordAbility.expand`, zero
  expanded triggers, Layer-3 text-change invariance for bare `Keyword.hexproof`
  plus exact color/subtype substitution for `.hexproof (some q)` under
  CR 612.2 / 613.1c, and LKI `EventObject.hasHexproof` / `EventObject.toCardDef`
  consistency)
- **CR 702.11h** (redundancy of multiple instances of the same hexproof ability:
  `isCumulative = false` for both `.hexproof none` and `.hexproof (some q)`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `KeywordAbility.countHexproof ≤ 1` preservation, variant deduplication for
  reflexive `QualityFilter` values, and end-to-end Layer-6
  `currentKeywords_hexproof_count_le_one` / `currentKeywords_hexproof_count`
  whenever the base card or LKI snapshot has at most one printed bare hexproof
  instance)
- **CR 122.1b** (hexproof keyword counters: `CounterKind.hexproof.oracleName`,
  `CounterKind.hexproof.grantedKeyword?`, `CounterKind.grantedKeyword?_eq_hexproof_iff`,
  `CounterKind.hexproof_mem_keywordCounters`,
  `keywordCounterAbilities_hasHexproof_iff`, and single-instance deduplication
  across arbitrary positive hexproof counter counts in
  `keywordCounterAbilities_hexproof_count`)
- **CR 101.2 / 113.6 / 113.7a / 122.1b / 305.7 / 613.1a,c,f / 702.11e,h /
  702.178b / 708.2a** (battlefield-only zone scope in `keywordFunctionsInZone`
  for off-battlefield `Max speed —` self-grants across both bare and quality-filtered
  hexproof, `resolveProtectionKeywords` preservation of bare hexproof and resolution
  of source-bound chosen-color / chosen-creature-type hexproof variants,
  `baseKeywordsWithCounters` characterizations for LKI snapshots, face-down
  permanents retaining CR 122.1b hexproof counters while masking printed abilities,
  and face-up permanents, `hasHexproof_lkiSnapshot`, `mkLayer6InitState`
  masked/face-up/count bounds, `applyLayer6Removal` — including CR 702.11e (first
  sentence) / CR 613.1f removal of ALL `.hexproof q?` variants when `.hexproof none`
  is removed, preservation of bare hexproof under `.loseIndestructible` and
  `.loseKeywords` omitting `Keyword.hexproof` (such as `#[Keyword.shroud]` or a
  single quality variant), CR 613.1f preservation of an already-separate color
  hexproof variant when a different color variant is removed, and
  `finalizeLayer6State_countHexproof_le` (including CR 101.2 `cantHaveKeywords`
  filtering) — `applyLayer6Entry`, `evalLayer6Loop` / `runLayer6Entries` /
  `evalLayer6Aux` `countHexproof ≤ 1` preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement, and `Game.snapshot` agreement on hexproof)
- **CR 702.11b,d / 102.2 / 102.3 / 115.1 / 702.18a** (permanent-level
  targeting in `Game.matchesQualityFilter`, `Game.hasHexproofFrom`, and
  `Game.canBeTargetedBy`:
  - quality-filter evaluation for literal colors, card types, literal subtypes,
    object predicates, multicolored, and CR 702.11d `"hexproof from each of its
    colors"` equivalence (`matchesQualityFilter_eachOfItsColors_iff`, which holds
    iff some `c ∈ Color.all` is both a color of `holder` — `(g.colors holder).contains c = true` —
    and a color of `src`)
  - exact `hasHexproofFrom` decompositions for `none` and `some src`
  - unconditional hexproof and matching `"hexproof from [quality]"` block any
    opponent (neither controller nor teammate per CR 102.2 / 102.3), while
    permitting the permanent's controller and teammates (contrasting with Shroud
    CR 702.18a), and non-matching sources are not blocked by `"hexproof from
    [quality]"` alone)
- **CR 702.11c / 102.2 / 102.3 / 114.4 / 115.1 / 611.2c** (player-level hexproof
  in `Game.playerHasHexproof`, `Game.playerCanBeTargetedBy`, and
  `Game.legalPlayerTargets`: battlefield permanent & command-zone emblem static
  abilities per CR 114.4, active `PlayerRule.hexproof` continuous effects per
  CR 611.2c, opponent targeting prohibition with self and teammate permission
  per CR 102.3, exact conjunct decomposition, and `legalPlayerTargets` exclusion)
- **CR 702.11b–d / 115.1 / 115.4 / 303.4a / 601.2c / 603.3d / 608.2b** (unified
  permanent and player target collection and resolution fizzling across
  `Targeting.lean` and `SpellTargets.lean`:
  - `legalPermanentTargets`, `legalTargetsForDomain`, `legalTargetsForSlot`, and
    `legalTargetsForSpec` exclude opponent-blocked hexproof / `hexproof from
    [quality]` permanents and opponent-blocked hexproof players (with
    `DistinctObjectIds` permanent corollaries derived via `battlefield_mem_objects`)
  - direct corollaries for spells/effects (`legalTargets`), Aura spell casting
    targets (`legalAuraTargets`, `legalAuraTargetsOf`, CR 303.4a), and triggered
    abilities (`legalTriggerTargets`, CR 603.3d)
  - CR 608.2b target recheck / fizzling: `targetsAllIllegalForSpec` and
    `sequenceAllTargetsIllegal` return `true` whenever every announced target in
    a non-empty target list is an opponent-blocked hexproof permanent or player)
- **CR 113.6 / 115.10a / 301.5c / 303.4f / 702.11b** (non-battlefield targeting
  and non-targeted attachment independence: `legalGraveyardCardTargets` and
  `legalStackSpellTargets` do not block cards in graveyards or spells on the
  stack with hexproof, and non-targeted attachment checks `auraObjCanEnchant`,
  `canAttachEquipmentTo`, and `canAttachSourceTo` do not consult hexproof).

Scope notes against the 6 November 2026 Comprehensive Rules:
- **CR 702.11e (second sentence)**: Unmodeled. `Mtg.Engine` does not model an
  `"as though it didn't have hexproof"` targeting bypass that lets a player
  target a permanent with hexproof while leaving hexproof intact against other
  spells and abilities. The Layer-6 removal theorems (`applyLayer6Removal_loseHexproof_*`)
  cover CR 702.11e's first sentence (losing hexproof removes bare hexproof and
  every `"hexproof from [quality]"` ability) and CR 613.1f, while the tag-matching
  theorems (`matchesTag_hexproof_*`, `hasTag_hexproof_*`) cover CR 702.11e's third
  sentence.
- **CR 702.11d**: The 6 November 2026 text defines `"hexproof from [quality]"` on
  a permanent; `Mtg.Engine` additionally supports quality-filtered player hexproof
  (`Option QualityFilter`) in `Game.playerHasHexproof`, and the player-quality
  theorems below cover that engine generalization alongside CR 702.11c.
  `QualityFilter.eachOfItsColors` represents the CR 702.11d phrase `"hexproof from
  each of its colors"` (true iff some `c ∈ Color.all` is both a color of `holder`,
  `(g.colors holder).contains c = true`, and a color of `src`).
- **CR 702.11f**: Not proved here. `Mtg.Engine`'s `parseKeywordLine` splits
  `"and from"` only for protection, not hexproof; while already-separate
  `KeywordAbility.hexproof (some _)` entries reside independently in
  `Array KeywordAbility`, this suite does not prove expansion of the CR 702.11f
  `"hexproof from [quality A] and from [quality B]"` shorthand.
- **CR 702.11g**: Unmodeled / not proved here. CR 702.11g covers `"hexproof from
  each [characteristic]"` (every possible quality of that characteristic,
  independent of the permanent's own colors); no matching hexproof `QualityFilter`
  (analogous to protection's `.allColors`) exists in the engine.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- Count occurrences of bare `Keyword.hexproof` (`.hexproof none`) in `ks`. -/
def countHexproof (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) 0

end KeywordAbility

/-! ### Private `BEq`, `ObjectId`, `Target`, String & Array Helpers for `Keyword.hexproof` -/

private theorem keyword_beq_hexproof_iff (k : KeywordAbility) :
    (k == Keyword.hexproof) = true ↔ k = Keyword.hexproof := by
  cases k with
  | hexproof q? =>
    cases q? with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem hexproof_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.hexproof == k) = true ↔ k = Keyword.hexproof := by
  cases k with
  | hexproof q? =>
    cases q? with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_hexproof_symm (k : KeywordAbility) :
    (Keyword.hexproof == k) = (k == Keyword.hexproof) :=
  Bool.eq_iff_iff.mpr
    ((hexproof_beq_keyword_iff k).trans (keyword_beq_hexproof_iff k).symm)

private theorem isHexproofNone_eq_beq (k : KeywordAbility) :
    (match k with | .hexproof none => true | _ => false) = (k == Keyword.hexproof) := by
  cases k with
  | hexproof q? => cases q? <;> rfl
  | _ => rfl

private theorem paramKeywordTag_beq_hexproof_iff (pt : ParamKeywordTag) :
    (pt == ParamKeywordTag.hexproof) = true ↔ pt = .hexproof := by
  cases pt <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem objectId_beq_iff_hexproof (a b : ObjectId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ ObjectId.mk r1 = ObjectId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg ObjectId.mk h, fun h => ObjectId.mk.inj h⟩

private theorem playerId_beq_iff_hexproof (a b : PlayerId) :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true ↔ PlayerId.mk r1 = PlayerId.mk r2
  rw [beq_iff_eq]
  exact ⟨fun h => congrArg PlayerId.mk h, fun h => PlayerId.mk.inj h⟩

private theorem target_beq_iff_hexproof (a b : Target) :
    (a == b) = true ↔ a = b := by
  cases a with
  | player p1 =>
    cases b with
    | player p2 =>
      change (p1 == p2) = true ↔ Target.player p1 = Target.player p2
      rw [playerId_beq_iff_hexproof]
      exact ⟨fun h => congrArg Target.player h, fun h => Target.player.inj h⟩
    | permanent _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | permanent o1 =>
    cases b with
    | permanent o2 =>
      change (o1 == o2) = true ↔ Target.permanent o1 = Target.permanent o2
      rw [objectId_beq_iff_hexproof]
      exact ⟨fun h => congrArg Target.permanent h, fun h => Target.permanent.inj h⟩
    | player _ | card _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | card o1 =>
    cases b with
    | card o2 =>
      change (o1 == o2) = true ↔ Target.card o1 = Target.card o2
      rw [objectId_beq_iff_hexproof]
      exact ⟨fun h => congrArg Target.card h, fun h => Target.card.inj h⟩
    | player _ | permanent _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_target_iff_mem_hexproof (ts : Array Target) (t : Target) :
    ts.contains t = true ↔ t ∈ ts := by
  rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have hxt : t = x := (target_beq_iff_hexproof t x).mp hbeq
    subst hxt
    exact hx
  · intro hmem
    exact ⟨t, hmem, (target_beq_iff_hexproof t t).mpr rfl⟩

private theorem color_beq_self_hexproof (c : Color) : (c == c) = true := by
  cases c <;> rfl

private theorem color_beq_iff_hexproof (c1 c2 : Color) :
    (c1 == c2) = true ↔ c1 = c2 := by
  cases c1 <;> cases c2 <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem colorRef_beq_self_hexproof (cr : ColorRef) : (cr == cr) = true := by
  cases cr with
  | literal c => exact color_beq_self_hexproof c
  | chosenOnSource | commanderIdentity => rfl
  | fromStep v =>
    cases v
    rename_i n
    change (n == n) = true
    exact beq_self_eq_true n

private theorem cardType_beq_self_hexproof (ct : CardType) : (ct == ct) = true := by
  cases ct <;> rfl

private theorem cardSubtype_beq_self_hexproof (s : CardSubtype) : (s == s) = true := by
  cases s
  rename_i v
  change (v == v) = true
  exact beq_self_eq_true v

private theorem subtypeRef_beq_self_hexproof (sr : SubtypeRef) : (sr == sr) = true := by
  cases sr with
  | literal s => exact cardSubtype_beq_self_hexproof s
  | chosenOnSource => rfl
  | fromStep v =>
    cases v
    rename_i n
    change (n == n) = true
    exact beq_self_eq_true n

private theorem list_countHexproof_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.hexproof) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countHexproof_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countHexproof (ks.push k) =
      KeywordAbility.countHexproof ks + if (k == Keyword.hexproof) then 1 else 0 := by
  unfold KeywordAbility.countHexproof
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.hexproof) = true
  · simp [hk]
  · simp [hk]

private theorem hasHexproof_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasHexproof ks = ks.toList.any (· == Keyword.hexproof) := by
  unfold KeywordAbility.hasHexproof
  rw [← Array.any_toList]
  have hfun : (fun k : KeywordAbility => match k with | .hexproof none => true | _ => false) =
      (fun k : KeywordAbility => k == Keyword.hexproof) := by
    funext k
    exact isHexproofNone_eq_beq k
  exact congrArg (List.any ks.toList) hfun

private theorem hasHexproof_eq_contains (ks : Array KeywordAbility) :
    KeywordAbility.hasHexproof ks = ks.contains Keyword.hexproof := by
  rw [hasHexproof_eq_any_list, Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => x == Keyword.hexproof) =
      (fun x : KeywordAbility => Keyword.hexproof == x) := by
    funext x
    exact (keyword_beq_hexproof_symm x).symm
  exact congrArg (List.any ks.toList) hfun

private theorem hasHexproof_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHexproof (a.push k) =
      (KeywordAbility.hasHexproof a || (k == Keyword.hexproof)) := by
  rw [hasHexproof_eq_any_list, hasHexproof_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countHexproof_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.hexproof) = false) :
    xs.foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countHexproof_eq_zero_of_not_hasHexproof
    {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHexproof ks = false) :
    KeywordAbility.countHexproof ks = 0 := by
  rw [hasHexproof_eq_any_list] at h
  unfold KeywordAbility.countHexproof
  rw [← Array.foldl_toList]
  exact list_countHexproof_eq_zero_of_any_false h

private theorem list_countHexproof_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.hexproof) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.hexproof) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countHexproof_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.hexproof) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countHexproof_pos_of_hasHexproof {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHexproof ks = true) :
    0 < KeywordAbility.countHexproof ks := by
  rw [hasHexproof_eq_any_list] at h
  unfold KeywordAbility.countHexproof
  rw [← Array.foldl_toList]
  exact list_countHexproof_pos_of_any_true h

private theorem list_filter_countHexproof_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.hexproof) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countHexproof_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.hexproof) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countHexproof_foldl (rest.filter p) 1,
          list_countHexproof_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countHexproof_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countHexproof (ks.filter p) ≤ KeywordAbility.countHexproof ks := by
  unfold KeywordAbility.countHexproof
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countHexproof_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_hexproof (s : String)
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

private theorem simpleKeyword_ofName?_hexproof_none :
    SimpleKeyword.ofName? "hexproof" = none := by
  unfold SimpleKeyword.ofName?
  have htr : "hexproof".trimAscii.copy = "hexproof" :=
    trimAscii_copy_eq_self_of_no_ws_hexproof "hexproof" (by decide)
  have hlow : "hexproof".map Char.toLower = "hexproof" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-! ### 1. CR 702.11a,d,e — Static Ability AST, Canonical Name, Tag Matching, Expansion & Layer 3 -/

namespace ParamKeywordTag

/-- CR 702.11a: Canonical Oracle text name of `ParamKeywordTag.hexproof`. -/
theorem hexproof_oracleName :
    ParamKeywordTag.hexproof.oracleName = "hexproof" := rfl

/-- CR 702.11a: `ParamKeywordTag.ofOracle?` parses `"hexproof"` to `some .hexproof`. -/
theorem hexproof_ofOracle? :
    ParamKeywordTag.ofOracle? "hexproof" = some .hexproof := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "hexproof".trimAscii.copy = "hexproof" :=
    trimAscii_copy_eq_self_of_no_ws_hexproof "hexproof" (by decide)
  have hlow : "hexproof".map Char.toLower = "hexproof" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.11a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Hexproof"` to
`some .hexproof`. -/
theorem hexproof_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Hexproof" = some .hexproof := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Hexproof".trimAscii.copy = "Hexproof" :=
    trimAscii_copy_eq_self_of_no_ws_hexproof "Hexproof" (by decide)
  have hlow : "Hexproof".map Char.toLower = "hexproof" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.11a: Layer-3 text-changing effects leave bare `Keyword.hexproof`
unchanged. -/
theorem applyTextChanges_hexproof (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.hexproof = Keyword.hexproof := by
  change (if tcs.isEmpty then Keyword.hexproof else Keyword.hexproof) = Keyword.hexproof
  split <;> rfl

/-- CR 612.2 / 613.1c / 702.11d: A Layer-3 color-word text change replacing `fromCol` with
`toCol` rewrites `"hexproof from [fromCol]"` into `"hexproof from [toCol]"`. -/
theorem applyTextChanges_hexproof_color_literal (fromCol toCol : Color) :
    HasTextChange.applyTextChanges #[TextChange.replaceColorWord fromCol toCol]
      (KeywordAbility.hexproof (some (.color (.literal fromCol)))) =
      KeywordAbility.hexproof (some (.color (.literal toCol))) := by
  cases fromCol <;> cases toCol <;> rfl

/-- CR 612.2 / 613.1c / 702.11d: A Layer-3 creature-type text change replacing `fromSub` with
`toSub` rewrites `"hexproof from [fromSub]"` into `"hexproof from [toSub]"`. -/
theorem applyTextChanges_hexproof_subtype_literal (fromSub toSub : CardSubtype) :
    HasTextChange.applyTextChanges #[TextChange.replaceCreatureType fromSub toSub]
      (KeywordAbility.hexproof (some (.subtype (.literal fromSub)))) =
      KeywordAbility.hexproof (some (.subtype (.literal toSub))) := by
  change KeywordAbility.hexproof
    (some (.subtype (.literal (if fromSub == fromSub then toSub else fromSub)))) = _
  rw [cardSubtype_beq_self_hexproof fromSub]
  rfl

/-- CR 612.2 / 613.1c / 702.11d: Layer-3 text changes leave `"hexproof from [cardType]"`
unchanged. -/
theorem applyTextChanges_hexproof_cardType (tcs : Array TextChange) (ct : CardType) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.hexproof (some (.cardType ct))) =
      KeywordAbility.hexproof (some (.cardType ct)) := by
  change (if tcs.isEmpty then KeywordAbility.hexproof (some (.cardType ct)) else
      KeywordAbility.hexproof (some (if tcs.isEmpty then QualityFilter.cardType ct else .cardType ct))) = _
  split <;> rfl

/-- CR 612.2 / 613.1c / 702.11d: Layer-3 text changes leave `"hexproof from multicolored"`
unchanged. -/
theorem applyTextChanges_hexproof_multicolored (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.hexproof (some .multicolored)) =
      KeywordAbility.hexproof (some .multicolored) := by
  change (if tcs.isEmpty then KeywordAbility.hexproof (some .multicolored) else
      KeywordAbility.hexproof (some (if tcs.isEmpty then QualityFilter.multicolored else .multicolored))) = _
  split <;> rfl

/-- CR 612.2 / 613.1c / 702.11d: Layer-3 text changes leave `"hexproof from each of its
colors"` unchanged. -/
theorem applyTextChanges_hexproof_eachOfItsColors (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.hexproof (some .eachOfItsColors)) =
      KeywordAbility.hexproof (some .eachOfItsColors) := by
  change (if tcs.isEmpty then KeywordAbility.hexproof (some .eachOfItsColors) else
      KeywordAbility.hexproof (some (if tcs.isEmpty then QualityFilter.eachOfItsColors else .eachOfItsColors))) = _
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.11a: `KeywordAbility.ofSimpleName?` parses `"hexproof"` to `some Keyword.hexproof`. -/
theorem ofSimpleName?_hexproof :
    KeywordAbility.ofSimpleName? "hexproof" = some Keyword.hexproof := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "hexproof".trimAscii.copy = "hexproof" :=
    trimAscii_copy_eq_self_of_no_ws_hexproof "hexproof" (by decide)
  have hlow : "hexproof".map Char.toLower = "hexproof" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [simpleKeyword_ofName?_hexproof_none]
  rfl

/-- CR 702.11a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Hexproof"` to
`some Keyword.hexproof`. -/
theorem ofSimpleName?_hexproof_title :
    KeywordAbility.ofSimpleName? "Hexproof" = some Keyword.hexproof := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Hexproof".trimAscii.copy = "Hexproof" :=
    trimAscii_copy_eq_self_of_no_ws_hexproof "Hexproof" (by decide)
  have hlow : "Hexproof".map Char.toLower = "hexproof" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [simpleKeyword_ofName?_hexproof_none]
  rfl

/-- CR 702.11a / 702.11d / 702.11e: Both bare `Keyword.hexproof` and every `"hexproof from
[quality]"` variant match the parameterized keyword tag `.param pt` if and only if
`pt = .hexproof`. -/
theorem matchesTag_hexproof_param_iff (q? : Option QualityFilter) (pt : ParamKeywordTag) :
    (KeywordAbility.hexproof q?).matchesTag (.param pt) = true ↔ pt = .hexproof := by
  cases pt <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.11d / 702.11e: Every hexproof ability (bare `.hexproof none` and every
`.hexproof (some q)`) is a hexproof ability and matches `KeywordTag.param .hexproof`. -/
theorem matchesTag_hexproof_param_hexproof (q? : Option QualityFilter) :
    (KeywordAbility.hexproof q?).matchesTag (.param .hexproof) = true := rfl

/-- CR 702.11a: No hexproof ability matches any `SimpleKeyword` tag (including `.simple .shroud`,
contrasting CR 702.11a hexproof with CR 702.18a shroud). -/
theorem matchesTag_hexproof_simple (q? : Option QualityFilter) (sk : SimpleKeyword) :
    (KeywordAbility.hexproof q?).matchesTag (.simple sk) = false := rfl

/-- CR 702.11a / 702.11d / 702.11e: A keyword `kw` matches `.param .hexproof` if and only if
`kw` is `.hexproof q?` for some `q? : Option QualityFilter` (finding both bare hexproof and
every `"hexproof from [quality]"` ability). -/
theorem matchesTag_eq_param_hexproof_iff (kw : KeywordAbility) :
    kw.matchesTag (.param .hexproof) = true ↔ ∃ q?, kw = .hexproof q? := by
  cases kw with
  | hexproof q? =>
    exact ⟨fun _ => ⟨q?, rfl⟩, fun _ => rfl⟩
  | simple sk =>
    cases sk with
    | mechanic m =>
      cases m <;> exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

/-- CR 702.11e: Any keyword array containing bare hexproof or any `"hexproof from [quality]"`
variant satisfies `KeywordAbility.hasTag ks (.param .hexproof) = true` ("Any effect that looks
for a card with hexproof will find a card with a 'hexproof from [quality]' ability"). -/
theorem hasTag_hexproof_of_mem_variant (ks : Array KeywordAbility) (q? : Option QualityFilter)
    (hmem : KeywordAbility.hexproof q? ∈ ks) :
    KeywordAbility.hasTag ks (.param .hexproof) = true := by
  unfold hasTag
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨.hexproof q?, Array.mem_toList_iff.mpr hmem, rfl⟩

/-- CR 702.11e: `KeywordAbility.hasTag ks (.param .hexproof) = true` if and only if `ks`
contains `.hexproof q?` for some `q? : Option QualityFilter`. -/
theorem hasTag_hexproof_iff (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param .hexproof) = true ↔
      ∃ q?, KeywordAbility.hexproof q? ∈ ks := by
  unfold hasTag
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hmatch⟩
    rcases (matchesTag_eq_param_hexproof_iff k).mp hmatch with ⟨q?, rfl⟩
    exact ⟨q?, Array.mem_toList_iff.mp hk⟩
  · rintro ⟨q?, hmem⟩
    exact ⟨.hexproof q?, Array.mem_toList_iff.mpr hmem, rfl⟩

/-- CR 702.11a / 702.11d: Every hexproof ability (bare or quality-filtered) is a static ability
with an empty `KeywordAbility.expand` (no expanded triggered, static, activated, special-action,
or spell-instruction abilities). -/
theorem expand_hexproof_empty (q? : Option QualityFilter) :
    KeywordAbility.expand (.hexproof q?) = ExpandedKeyword.empty := rfl

private theorem applyTextChanges_beq_hexproof (tcs : Array TextChange) (k : KeywordAbility) :
    (HasTextChange.applyTextChanges tcs k == Keyword.hexproof) =
      (k == Keyword.hexproof) := by
  cases k with
  | hexproof q? =>
    cases q? with
    | none =>
      exact congrArg (· == Keyword.hexproof) (HasTextChange.applyTextChanges_hexproof tcs)
    | some q =>
      change ((if tcs.isEmpty then KeywordAbility.hexproof (some q) else
          KeywordAbility.hexproof (some (HasTextChange.applyTextChanges tcs q))) ==
        Keyword.hexproof) = false
      split <;> rfl
  | _ =>
    change ((if tcs.isEmpty then _ else _) == Keyword.hexproof) = _
    split <;> rfl

/-- CR 612.2 / 613.1c / 702.11a: Layer-3 text-changing effects neither add nor remove bare
hexproof from any keyword array. -/
theorem hasHexproof_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasHexproof (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasHexproof ks := by
  change KeywordAbility.hasHexproof
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasHexproof ks
  split
  · rfl
  · rw [hasHexproof_eq_any_list, hasHexproof_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.hexproof) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.hexproof) := by
      funext k
      exact applyTextChanges_beq_hexproof tcs k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.11a: Layer-3 text-changing effects preserve the exact number of bare
hexproof instances in any keyword array. -/
theorem countHexproof_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.countHexproof (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.countHexproof ks := by
  change KeywordAbility.countHexproof
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.countHexproof ks
  split
  · rfl
  · unfold KeywordAbility.countHexproof
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hfn : (fun n k =>
        if HasTextChange.applyTextChanges tcs k == Keyword.hexproof then n + 1 else n) =
        (fun n k => if k == Keyword.hexproof then n + 1 else n) := by
      funext n k
      rw [applyTextChanges_beq_hexproof tcs k]
    exact congrArg (fun f => ks.toList.foldl f 0) hfn

/-! ### 2. CR 702.11h — Redundancy & Deduplication of Multiple Hexproof Instances -/

/-- CR 702.11h: Every hexproof ability (bare or quality-filtered) is non-cumulative
(`isCumulative = false`). -/
theorem hexproof_not_cumulative (q? : Option QualityFilter) :
    (KeywordAbility.hexproof q?).isCumulative = false := rfl

/-- CR 702.11h: Bare `Keyword.hexproof` is non-cumulative (`isCumulative = false`). -/
theorem keyword_hexproof_not_cumulative : Keyword.hexproof.isCumulative = false := rfl

/-- `KeywordAbility.hasHexproof ks = true` iff `Keyword.hexproof ∈ ks`. -/
theorem hasHexproof_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasHexproof ks = true ↔ Keyword.hexproof ∈ ks := by
  rw [hasHexproof_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    have heq : k = Keyword.hexproof := (keyword_beq_hexproof_iff k).mp hbeq
    subst heq
    exact hk
  · intro hmem
    exact ⟨Keyword.hexproof, hmem, rfl⟩

/-- `0 < KeywordAbility.countHexproof ks` iff `KeywordAbility.hasHexproof ks = true`. -/
theorem countHexproof_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countHexproof ks ↔ KeywordAbility.hasHexproof ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasHexproof ks with
    | true => rfl
    | false =>
      have hz := countHexproof_eq_zero_of_not_hasHexproof h
      omega
  · exact countHexproof_pos_of_hasHexproof

/-- CR 702.11h: Adding `Keyword.hexproof` to an array that already has bare hexproof is a
no-op. -/
theorem add_hexproof_of_hasHexproof {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHexproof ks = true) :
    KeywordAbility.add ks Keyword.hexproof = ks := by
  unfold add
  have hcont : ks.contains Keyword.hexproof = true := by
    rw [← hasHexproof_eq_contains]; exact h
  simp [keyword_hexproof_not_cumulative, hcont]

/-- CR 702.11h: Adding `Keyword.hexproof` twice equals adding it once. -/
theorem add_hexproof_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.hexproof) Keyword.hexproof =
      KeywordAbility.add ks Keyword.hexproof := by
  apply add_hexproof_of_hasHexproof
  unfold add
  by_cases h : ks.contains Keyword.hexproof = true
  · simp [keyword_hexproof_not_cumulative, h]
    rw [hasHexproof_eq_contains]; exact h
  · simp only [keyword_hexproof_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasHexproof_iff_mem _).mpr Array.mem_push_self

/-- Adding `Keyword.hexproof` always yields an array with `hasHexproof = true`. -/
theorem add_hexproof_hasHexproof (ks : Array KeywordAbility) :
    KeywordAbility.hasHexproof (KeywordAbility.add ks Keyword.hexproof) = true := by
  unfold add
  by_cases h : ks.contains Keyword.hexproof = true
  · simp [keyword_hexproof_not_cumulative, h]
    rw [hasHexproof_eq_contains]; exact h
  · simp only [keyword_hexproof_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasHexproof_iff_mem _).mpr Array.mem_push_self

/-- Adding any keyword `k` gives `hasHexproof = true` iff `ks` already had bare hexproof or
`k = Keyword.hexproof`. -/
theorem add_hasHexproof_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHexproof (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasHexproof ks = true ∨ k = Keyword.hexproof := by
  unfold add
  split
  · rw [hasHexproof_iff_mem, hasHexproof_iff_mem, Array.mem_push]
    exact ⟨fun h => h.imp id Eq.symm, fun h => h.imp id Eq.symm⟩
  · next hskip =>
    have hcont : ks.contains k = true := by
      cases hc : ks.contains k with
      | true => rfl
      | false => simp [hc] at hskip
    constructor
    · exact Or.inl
    · rintro (hks | rfl)
      · exact hks
      · rw [hasHexproof_eq_contains]; exact hcont

/-- CR 702.11h: Merging two bare hexproof instances deduplicates to a single instance. -/
theorem merge_hexproof_dup :
    KeywordAbility.merge #[Keyword.hexproof] #[Keyword.hexproof] = #[Keyword.hexproof] := by
  have hh : KeywordAbility.hasHexproof #[Keyword.hexproof] = true :=
    (hasHexproof_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_hexproof_of_hasHexproof hh]

/-- CR 702.11h: Merging `#[Keyword.hexproof]` into an array that already has bare hexproof is a
no-op. -/
theorem merge_hexproof_of_hasHexproof {ks : Array KeywordAbility}
    (h : KeywordAbility.hasHexproof ks = true) :
    KeywordAbility.merge ks #[Keyword.hexproof] = ks := by
  unfold merge
  simp [add_hexproof_of_hasHexproof h]

private theorem foldl_add_hasHexproof_iff (xs : List KeywordAbility)
    (acc : Array KeywordAbility) :
    KeywordAbility.hasHexproof (xs.foldl add acc) = true ↔
      KeywordAbility.hasHexproof acc = true ∨ Keyword.hexproof ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add acc k), add_hasHexproof_iff]
    constructor
    · rintro ((hacc | rfl) | hrest)
      · exact Or.inl hacc
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (hacc | (rfl | hrest))
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has bare hexproof iff either input has bare hexproof. -/
theorem merge_hasHexproof_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasHexproof (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasHexproof a = true ∨ KeywordAbility.hasHexproof b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasHexproof_iff, Array.mem_toList_iff,
    ← hasHexproof_iff_mem]

/-- CR 702.11h: Adding `Keyword.hexproof` to an array with at most one bare hexproof instance
produces exact count `1`. -/
theorem countHexproof_add_hexproof_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countHexproof ks ≤ 1) :
    KeywordAbility.countHexproof (KeywordAbility.add ks Keyword.hexproof) = 1 := by
  by_cases h : KeywordAbility.hasHexproof ks = true
  · rw [add_hexproof_of_hasHexproof h]
    have hpos := countHexproof_pos_of_hasHexproof h
    omega
  · have hfalse : KeywordAbility.hasHexproof ks = false := Bool.eq_false_iff.mpr h
    have hz := countHexproof_eq_zero_of_not_hasHexproof hfalse
    have hcont : ks.contains Keyword.hexproof = false := by
      rw [← hasHexproof_eq_contains]; exact hfalse
    unfold add
    simp only [keyword_hexproof_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countHexproof_push, hz]
    have hbeq : (Keyword.hexproof == Keyword.hexproof) = true := rfl
    simp [hbeq]

/-- CR 702.11h: Adding any keyword `k` to an array with at most one bare hexproof instance
preserves `countHexproof ≤ 1`. -/
theorem countHexproof_add_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countHexproof ks ≤ 1) :
    KeywordAbility.countHexproof (KeywordAbility.add ks k) ≤ 1 := by
  by_cases hk : (k == Keyword.hexproof) = true
  · have heq : k = Keyword.hexproof := (keyword_beq_hexproof_iff k).mp hk
    subst heq
    rw [countHexproof_add_hexproof_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countHexproof_push]
      have hkF : (k == Keyword.hexproof) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 702.11h: Merging any keyword array `b` (even containing repeated bare hexproof entries)
into an array `a` with at most one bare hexproof instance never exceeds one bare hexproof
instance. -/
theorem countHexproof_merge_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countHexproof a ≤ 1) :
    KeywordAbility.countHexproof (KeywordAbility.merge a b) ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countHexproof_add_le_one a k hle)

private theorem foldl_merge_hasHexproof_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasHexproof (xss.foldl merge acc) = true ↔
      KeywordAbility.hasHexproof acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasHexproof ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasHexproof_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hh⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hh⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hh⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hh)
      · exact Or.inr ⟨ys, hys, hh⟩

/-- `KeywordAbility.mergeAll kss` has bare hexproof iff some input array in `kss` has bare
hexproof. -/
theorem mergeAll_hasHexproof_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasHexproof (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasHexproof ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasHexproof_iff]
  have hempty : KeywordAbility.hasHexproof #[] = false := by simp [KeywordAbility.hasHexproof]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 702.11h: `KeywordAbility.mergeAll kss` unconditionally contains at most one bare
`Keyword.hexproof` instance, regardless of how many hexproof entries appear across `kss`. -/
theorem countHexproof_mergeAll_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countHexproof (KeywordAbility.mergeAll kss) ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countHexproof acc ≤ 1 →
      KeywordAbility.countHexproof (xss.foldl merge acc) ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countHexproof_merge_le_one acc ks hacc)

/-- Reflexivity of `BEq` on non-predicate `QualityFilter` constructors (color, cardType,
subtype, multicolored, eachOfItsColors). -/
theorem qualityFilter_beq_self_nonPred (q : QualityFilter)
    (hnp : ∀ p, q ≠ .objectPred p) : (q == q) = true := by
  cases q with
  | color cr => exact colorRef_beq_self_hexproof cr
  | cardType ct => exact cardType_beq_self_hexproof ct
  | subtype sr => exact subtypeRef_beq_self_hexproof sr
  | objectPred p => exact absurd rfl (hnp p)
  | multicolored => rfl
  | eachOfItsColors => rfl

/-- CR 702.11h: Adding any `"hexproof from [quality]"` variant that is already contained in `ks`
is a no-op. -/
theorem add_hexproof_variant_of_contains (ks : Array KeywordAbility) (q : QualityFilter)
    (hcont : ks.contains (.hexproof (some q)) = true) :
    KeywordAbility.add ks (.hexproof (some q)) = ks := by
  unfold add
  simp [hexproof_not_cumulative, hcont]

/-- CR 702.11h: Adding the same reflexive `"hexproof from [quality]"` variant twice equals
adding it once. -/
theorem add_hexproof_variant_twice (ks : Array KeywordAbility) (q : QualityFilter)
    (hrefl : (q == q) = true) :
    KeywordAbility.add (KeywordAbility.add ks (.hexproof (some q))) (.hexproof (some q)) =
      KeywordAbility.add ks (.hexproof (some q)) := by
  apply add_hexproof_variant_of_contains
  unfold add
  by_cases h : ks.contains (.hexproof (some q)) = true
  · simp [hexproof_not_cumulative, h]
  · simp only [hexproof_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true]
    refine ⟨.hexproof (some q), Array.mem_toList_iff.mpr Array.mem_push_self, ?_⟩
    exact hrefl

/-- CR 702.11h: Merging duplicate instances of the same reflexive `"hexproof from [quality]"`
variant deduplicates to a single instance. -/
theorem merge_hexproof_variant_dup (q : QualityFilter) (hrefl : (q == q) = true) :
    KeywordAbility.merge #[.hexproof (some q)] #[.hexproof (some q)] = #[.hexproof (some q)] := by
  have hcont : (#[KeywordAbility.hexproof (some q)]).contains (.hexproof (some q)) = true := by
    rw [Array.contains_eq_any_beq, ← Array.any_toList, List.any_eq_true]
    exact ⟨.hexproof (some q), by simp, hrefl⟩
  unfold merge
  simp [add_hexproof_variant_of_contains _ _ hcont]

end KeywordAbility

namespace EventObject

/-- CR 702.11a / 113.7a: `EventObject.hasHexproof o` agrees with
`KeywordAbility.hasHexproof o.keywords`. -/
theorem hasHexproof_eq (o : EventObject) :
    o.hasHexproof = KeywordAbility.hasHexproof o.keywords := rfl

/-- CR 702.11a / 113.7a: `EventObject.hasHexproof o = true` if and only if
`Keyword.hexproof ∈ o.keywords`. -/
theorem hasHexproof_iff_mem (o : EventObject) :
    o.hasHexproof = true ↔ Keyword.hexproof ∈ o.keywords :=
  KeywordAbility.hasHexproof_iff_mem o.keywords

/-- CR 702.11a / 113.7a: When an `EventObject` has no `printed` override (`o.printed = none`),
synthesizing its `CardDef` via `EventObject.toCardDef` preserves bare hexproof (neither
changeling merging nor toxic injection alters bare hexproof). -/
theorem hasHexproof_toCardDef_none (o : EventObject) (hnone : o.printed = none) :
    KeywordAbility.hasHexproof o.toCardDef.keywords = o.hasHexproof := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasHexproof (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasHexproof kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasHexproof_push]
      change (KeywordAbility.hasHexproof kws || false) = KeywordAbility.hasHexproof kws
      exact Bool.or_false _
  have hbase :
      KeywordAbility.hasHexproof
        (if o.changeling then KeywordAbility.merge o.keywords #[Keyword.changeling]
         else o.keywords) = KeywordAbility.hasHexproof o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasHexproof_iff]
      have hno : KeywordAbility.hasHexproof #[Keyword.changeling] = false :=
        Bool.eq_false_iff.mpr fun h => by
          have hm := (KeywordAbility.hasHexproof_iff_mem _).mp h
          simp [Keyword.hexproof, Keyword.changeling] at hm
      simp [hno]
  unfold toCardDef
  simp only [hnone]
  rw [htoxic, hbase]
  rfl

/-- CR 702.11a / 113.7a: When an `EventObject` carries `printed = some c`,
`o.toCardDef.keywords` has bare hexproof iff `c.keywords` has bare hexproof. -/
theorem hasHexproof_toCardDef_some (o : EventObject) (c : CardDef)
    (hsome : o.printed = some c) :
    KeywordAbility.hasHexproof o.toCardDef.keywords = KeywordAbility.hasHexproof c.keywords := by
  simp [toCardDef, hsome]

end EventObject

/-! ### 3. CR 122.1b — Hexproof Keyword Counters -/

namespace CounterKind

/-- CR 122.1b / 702.11a: Canonical Oracle name of `CounterKind.hexproof`. -/
theorem hexproof_oracleName :
    CounterKind.hexproof.oracleName = "hexproof" := rfl

/-- CR 122.1b / 702.11a: A hexproof counter grants `Keyword.hexproof` (`.hexproof none`). -/
theorem hexproof_grantedKeyword? :
    CounterKind.hexproof.grantedKeyword? = some Keyword.hexproof := rfl

/-- CR 122.1b: Only `CounterKind.hexproof` grants `Keyword.hexproof` among all counter kinds. -/
theorem grantedKeyword?_eq_hexproof_iff (k : CounterKind) :
    k.grantedKeyword? = some Keyword.hexproof ↔ k = .hexproof := by
  cases k <;> simp [grantedKeyword?, Keyword.hexproof]

/-- CR 122.1b: `(.hexproof, Keyword.hexproof)` is present in `CounterKind.keywordCounters`. -/
theorem hexproof_mem_keywordCounters :
    (CounterKind.hexproof, Keyword.hexproof) ∈ CounterKind.keywordCounters := by
  rw [← Array.mem_toList_iff]
  simp [CounterKind.keywordCounters, CounterKind.all, CounterKind.grantedKeyword?,
    Keyword.hexproof]

end CounterKind

namespace Game

private theorem counterBag_count_eq_zero_of_isEmpty_hexproof {bag : CounterBag}
    (hemp : bag.isEmpty = true) (k : CounterKind) :
    bag.count k = 0 := by
  have hsz : bag.size = 0 := by simpa [Array.isEmpty] using hemp
  have hnil : bag = #[] := Array.eq_empty_of_size_eq_zero hsz
  subst hnil
  rfl

private theorem foldl_keywordCounters_hasHexproof (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (huniq : ∀ p ∈ entries, p.2 = Keyword.hexproof ↔ p.1 = .hexproof) :
    KeywordAbility.hasHexproof
      (entries.foldl (fun acc (k, kw) =>
        let cnt := o.status.counterCount k
        if cnt > 0 then
          let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
          KeywordAbility.merge acc kwArr
        else acc) acc) = true ↔
      KeywordAbility.hasHexproof acc = true ∨
        ((.hexproof, Keyword.hexproof) ∈ entries ∧
          0 < o.status.counterCount .hexproof) := by
  induction entries generalizing acc with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨k, kw⟩
    have hrest : ∀ q ∈ rest, q.2 = Keyword.hexproof ↔ q.1 = .hexproof :=
      fun q hq => huniq q (List.mem_cons_of_mem _ hq)
    have hp : kw = Keyword.hexproof ↔ k = .hexproof :=
      huniq (k, kw) List.mem_cons_self
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih _ hrest]
    by_cases hcnt : o.status.counterCount k > 0
    · simp only [hcnt, ↓reduceIte]
      rw [KeywordAbility.merge_hasHexproof_iff]
      by_cases hk : k = .hexproof
      · subst hk
        have hkw : kw = Keyword.hexproof := hp.mpr rfl
        subst hkw
        have hsing : KeywordAbility.hasHexproof #[Keyword.hexproof] = true :=
          (KeywordAbility.hasHexproof_iff_mem _).mpr (by simp)
        simp only [KeywordAbility.keyword_hexproof_not_cumulative, Bool.false_eq_true, ↓reduceIte,
          hsing, hcnt, true_or, or_true, and_true]
      · have hkw : kw ≠ Keyword.hexproof := fun h => hk (hp.mp h)
        have hnePair : (CounterKind.hexproof, Keyword.hexproof) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        have hnoHx : KeywordAbility.hasHexproof
            (if kw.isCumulative then Array.replicate (o.status.counterCount k) kw else #[kw]) =
            false := by
          apply Bool.eq_false_iff.mpr
          intro hhx
          rw [KeywordAbility.hasHexproof_iff_mem] at hhx
          split at hhx
          · exact hkw (Array.eq_of_mem_replicate hhx).symm
          · rw [← Array.mem_toList_iff] at hhx
            simp only [List.mem_singleton] at hhx
            exact hkw hhx.symm
        simp only [hnoHx, Bool.false_eq_true, or_false, hnePair, false_or]
    · simp only [hcnt, ↓reduceIte]
      by_cases hk : k = .hexproof
      · subst hk
        have hnotpos : ¬(0 < o.status.counterCount .hexproof) := hcnt
        simp [hnotpos]
      · have hnePair : (CounterKind.hexproof, Keyword.hexproof) ≠ (k, kw) := by
          intro heq; injection heq with h1 _; exact hk h1.symm
        simp [hnePair]

/-- CR 122.1b / 702.11a: `keywordCounterAbilities o` grants `Keyword.hexproof` if and only if
`o` has at least one hexproof counter. -/
theorem keywordCounterAbilities_hasHexproof_iff (o : GameObject) :
    KeywordAbility.hasHexproof (keywordCounterAbilities o) = true ↔
      0 < o.status.counterCount .hexproof := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp only [hemp, ↓reduceIte]
    have hz : o.status.counterCount .hexproof = 0 :=
      counterBag_count_eq_zero_of_isEmpty_hexproof hemp .hexproof
    simp [KeywordAbility.hasHexproof, hz]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have huniq : ∀ p ∈ CounterKind.keywordCounters.toList,
        p.2 = Keyword.hexproof ↔ p.1 = .hexproof := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases k <;> simp [CounterKind.grantedKeyword?] at hmap
      all_goals (rcases hmap with rfl; simp [Keyword.hexproof])
    rw [foldl_keywordCounters_hasHexproof o CounterKind.keywordCounters.toList #[] huniq]
    have hmem :
        (CounterKind.hexproof, Keyword.hexproof) ∈ CounterKind.keywordCounters.toList :=
      Array.mem_toList_iff.mpr CounterKind.hexproof_mem_keywordCounters
    simp [KeywordAbility.hasHexproof, hmem]

/-- CR 122.1b / 702.11h: Regardless of how many hexproof counters are on `o`,
`keywordCounterAbilities o` contains `1` bare hexproof instance when `o` has at least one
hexproof counter and `0` otherwise. -/
theorem keywordCounterAbilities_hexproof_count (o : GameObject) :
    KeywordAbility.countHexproof (keywordCounterAbilities o) =
      if 0 < o.status.counterCount .hexproof then 1 else 0 := by
  have hle : KeywordAbility.countHexproof (keywordCounterAbilities o) ≤ 1 := by
    unfold keywordCounterAbilities
    by_cases hemp : o.status.counters.isEmpty = true
    · simp [hemp, KeywordAbility.countHexproof]
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rw [← Array.foldl_toList]
      suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
          KeywordAbility.countHexproof acc ≤ 1 →
          KeywordAbility.countHexproof
            (entries.foldl (fun acc (k, kw) =>
              let cnt := o.status.counterCount k
              if cnt > 0 then
                let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
                KeywordAbility.merge acc kwArr
              else acc) acc) ≤ 1 by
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
        · exact KeywordAbility.countHexproof_merge_le_one acc _ hacc
        · exact hacc
  by_cases hpos : 0 < o.status.counterCount .hexproof
  · simp only [hpos, ↓reduceIte]
    have hhx : KeywordAbility.hasHexproof (keywordCounterAbilities o) = true :=
      (keywordCounterAbilities_hasHexproof_iff o).mpr hpos
    have hgt : 0 < KeywordAbility.countHexproof (keywordCounterAbilities o) :=
      (KeywordAbility.countHexproof_pos_iff _).mpr hhx
    omega
  · simp only [hpos, ↓reduceIte]
    have hno : KeywordAbility.hasHexproof (keywordCounterAbilities o) = false :=
      Bool.eq_false_iff.mpr fun h => hpos ((keywordCounterAbilities_hasHexproof_iff o).mp h)
    exact countHexproof_eq_zero_of_not_hasHexproof hno

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 122.1b / 305.7 / 613.1a,c,f / 702.11e,h / 702.178b / 708.2a — Layer 6 -/

/-- CR 702.178b / 113.6: `keywordFunctionsInZone` classifies every hexproof ability (bare
`Keyword.hexproof` and every `"hexproof from [quality]"` variant) as battlefield-only for
off-battlefield `Max speed —` self-grants (`extractNonBattlefieldSelfL6`). -/
theorem keywordFunctionsInZone_hexproof (zk : ZoneKind) (q? : Option QualityFilter) :
    keywordFunctionsInZone zk (.hexproof q?) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.11a / 702.11d: Any multiplicity of bare or quality-filtered hexproof expands to zero
triggered abilities in `expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_hexproof_replicate (n : Nat) (q? : Option QualityFilter) :
    expandedKeywordTriggers (Array.replicate n (.hexproof q?)) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepHexproof (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem resolveProtStepHexproof_hasHexproof (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasHexproof (resolveProtStepHexproof src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasHexproof acc || (k == Keyword.hexproof)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasHexproof
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasHexproof a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasHexproof_push]
        change (KeywordAbility.hasHexproof a || false) = KeywordAbility.hasHexproof a
        exact Bool.or_false _
  unfold resolveProtStepHexproof
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.hexproof) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasHexproof_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasHexproof_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasHexproof_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => dsimp only; exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasHexproof_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
  | hexproof q? =>
    cases q? with
    | none =>
      exact hasHexproof_push acc Keyword.hexproof
    | some q =>
      have hne : (KeywordAbility.hexproof (some q) == Keyword.hexproof) = false := rfl
      rw [hne, Bool.or_false]
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasHexproof_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasHexproof_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasHexproof_push]; exact Bool.or_false _
  | _ => exact hasHexproof_push acc _

private theorem resolveProtectionKeywords_foldl_hasHexproof (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasHexproof
        (ks.foldl (resolveProtStepHexproof src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasHexproof acc || ks.any (· == Keyword.hexproof)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepHexproof_hasHexproof, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords preserves `KeywordAbility.hasHexproof`. -/
theorem resolveProtectionKeywords_hasHexproof (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasHexproof (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasHexproof ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepHexproof src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasHexproof]
  have hemp : KeywordAbility.hasHexproof #[] = false := by simp [KeywordAbility.hasHexproof]
  rw [hemp, Bool.false_or, hasHexproof_eq_any_list]

/-- CR 702.11d: Resolving source-bound `"hexproof from the chosen color"` on a permanent with
`src.status.chosenColor = some c` produces `#[.hexproof (some (.color (.literal c)))]`. -/
theorem resolveProtectionKeywords_hexproof_chosenColor_some (src : GameObject) (c : Color)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none)
    (hch : src.status.chosenColor = some c) :
    resolveProtectionKeywords src #[.hexproof (some (.color .chosenOnSource))]
        dropUnchosen cmdId? =
      #[.hexproof (some (.color (.literal c)))] := by
  unfold resolveProtectionKeywords
  simp [hch]

/-- CR 702.11d: Resolving source-bound `"hexproof from the chosen creature type"` on a
permanent with `src.status.chosenCreatureType = some ty` produces
`#[.hexproof (some (.subtype (.literal ty)))]`. -/
theorem resolveProtectionKeywords_hexproof_chosenSubtype_some (src : GameObject)
    (ty : CardSubtype) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none)
    (hch : src.status.chosenCreatureType = some ty) :
    resolveProtectionKeywords src #[.hexproof (some (.subtype .chosenOnSource))]
        dropUnchosen cmdId? =
      #[.hexproof (some (.subtype (.literal ty)))] := by
  unfold resolveProtectionKeywords
  simp [hch]

private theorem resolveProtStepHexproof_countHexproof (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countHexproof
        (resolveProtStepHexproof src cmdId? dropUnchosen acc k) =
      KeywordAbility.countHexproof acc +
        if (k == Keyword.hexproof) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countHexproof
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.countHexproof a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countHexproof_push]
        exact Nat.add_zero _
  unfold resolveProtStepHexproof
  cases k with
  | protection q =>
    have hneq : (KeywordAbility.protection q == Keyword.hexproof) = false := rfl
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countHexproof_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countHexproof_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countHexproof_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => dsimp only; exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countHexproof_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
  | hexproof q? =>
    cases q? with
    | none => exact countHexproof_push acc Keyword.hexproof
    | some q =>
      have hneq : (KeywordAbility.hexproof (some q) == Keyword.hexproof) = false := rfl
      simp only [hneq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countHexproof_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countHexproof_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countHexproof_push]; exact Nat.add_zero _
  | _ => exact countHexproof_push acc _

private theorem resolveProtectionKeywords_foldl_countHexproof (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countHexproof
        (ks.foldl (resolveProtStepHexproof src cmdId? dropUnchosen) acc) =
      KeywordAbility.countHexproof acc +
        ks.foldl (fun n k => if k == Keyword.hexproof then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepHexproof_countHexproof]
    by_cases hk : (k == Keyword.hexproof) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countHexproof_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of bare
`Keyword.hexproof`. -/
theorem resolveProtectionKeywords_countHexproof (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countHexproof
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.countHexproof ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepHexproof src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countHexproof]
  unfold KeywordAbility.countHexproof
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.11a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded bare hexproof status. -/
theorem baseKeywordsWithCounters_lki_hasHexproof (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasHexproof (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasHexproof o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasHexproof o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.11a: On a face-down masked non-LKI object,
`baseKeywordsWithCounters` has bare hexproof iff `o` has at least one CR 122.1b hexproof
counter (printed abilities are masked by face-down status). -/
theorem baseKeywordsWithCounters_faceDown_hasHexproof (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasHexproof (g.baseKeywordsWithCounters o) = true ↔
      0 < o.status.counterCount .hexproof := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasHexproof_iff o

/-- CR 613.1a / 613.1c / 122.1b / 702.11a: A face-up non-LKI object has bare hexproof in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has bare hexproof or it
has at least one CR 122.1b hexproof counter (regardless of Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_hasHexproof (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasHexproof (g.baseKeywordsWithCounters o) = true ↔
      KeywordAbility.hasHexproof (g.baseCard o).keywords = true ∨
        0 < o.status.counterCount .hexproof := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasHexproof_iff, resolveProtectionKeywords_hasHexproof,
    keywordCounterAbilities_hasHexproof_iff]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasHexproof_applyTextChanges]

/-- CR 113.7a / 702.11a: On an LKI snapshot, `Game.hasHexproof` evaluates directly to
`KeywordAbility.hasHexproof o.printed.keywords`. -/
theorem hasHexproof_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasHexproof o = KeywordAbility.hasHexproof o.printed.keywords := by
  unfold hasHexproof currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasHexproof o o.printed.keywords false

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes bare hexproof. -/
theorem applyLayer6Removal_all_hasHexproof (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasHexproof (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasHexproof]

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes every hexproof ability
(both bare hexproof and every `"hexproof from [quality]"` variant). -/
theorem applyLayer6Removal_all_no_hexproof_variant (trackKw isOnBf : Bool) (st : Layer6State)
    (q? : Option QualityFilter) :
    KeywordAbility.hexproof q? ∉ (applyLayer6Removal trackKw isOnBf .all st).kw := by
  simp [applyLayer6Removal]

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves bare
hexproof unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_hexproof (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasHexproof
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasHexproof st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasHexproof_iff_mem, KeywordAbility.hasHexproof_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 702.11e (first sentence) / 613.1f: Any Layer-6 removal of hexproof
(`Keyword.hexproof ∈ ks`) removes BOTH bare hexproof AND every `"hexproof from [quality]"`
ability ("Any effect that causes an object to lose hexproof will cause an object to lose all
'hexproof from [quality]' abilities"). -/
theorem applyLayer6Removal_loseHexproof_removes_all_hexproof_variants (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.hexproof ∈ ks) (q? : Option QualityFilter) :
    KeywordAbility.hexproof q? ∉ (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  intro hIn
  rw [Array.mem_filter] at hIn
  rcases hIn with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.hexproof (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 702.11e (first sentence) / 613.1f: Removing hexproof (`Keyword.hexproof ∈ ks`) in
Layer 6 sets `KeywordAbility.hasHexproof` to `false`. -/
theorem applyLayer6Removal_loseHexproof_hasHexproof_false (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.hexproof ∈ ks) :
    KeywordAbility.hasHexproof
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  exact applyLayer6Removal_loseHexproof_removes_all_hexproof_variants isOnBf ks st hmem none
    ((KeywordAbility.hasHexproof_iff_mem _).mp hh)

/-- CR 702.11e (first sentence) / 613.1f: After removing hexproof (`Keyword.hexproof ∈ ks`) in
Layer 6, the resulting keyword list matches no hexproof tag (`KeywordAbility.hasTag ...
(.param .hexproof) = false`, confirming no bare hexproof or `"hexproof from [quality]"`
ability survives). -/
theorem applyLayer6Removal_loseHexproof_hasTag_hexproof_false (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.hexproof ∈ ks) :
    KeywordAbility.hasTag
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw (.param .hexproof) = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  rcases (KeywordAbility.hasTag_hexproof_iff _).mp ht with ⟨q?, hq⟩
  exact applyLayer6Removal_loseHexproof_removes_all_hexproof_variants isOnBf ks st hmem q? hq

/-- CR 613.1f: `"loses [keywords]"` leaves bare `Keyword.hexproof` untouched whenever
`Keyword.hexproof ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_bare_hexproof (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.hexproof ∉ ks) :
    KeywordAbility.hasHexproof
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasHexproof st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasHexproof_iff_mem, KeywordAbility.hasHexproof_iff_mem,
      Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | hexproof q? =>
        cases q? with
        | none => exact hnot hr'
        | some _ => exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | outlast _ => exact Bool.noConfusion hmatch
      | reinforce _ _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 702.11a: Removing shroud (`#[Keyword.shroud]`) in Layer 6 does not remove
bare hexproof. -/
theorem applyLayer6Removal_loseShroud_preserves_hexproof (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasHexproof
        (applyLayer6Removal trackKw isOnBf (.loseKeywords #[Keyword.shroud]) st).kw =
      KeywordAbility.hasHexproof st.kw := by
  apply applyLayer6Removal_loseKeywords_preserves_bare_hexproof
  intro hmem
  rw [← Array.mem_toList_iff] at hmem
  simp only [List.mem_singleton] at hmem
  exact nomatch hmem

/-- CR 613.1f / 702.11d: Removing a specific `"hexproof from [quality]"` ability
(`#[.hexproof (some q)]`) does not remove bare `Keyword.hexproof`. -/
theorem applyLayer6Removal_loseHexproofFrom_preserves_bare_hexproof (trackKw isOnBf : Bool)
    (q : QualityFilter) (st : Layer6State) :
    KeywordAbility.hasHexproof
        (applyLayer6Removal trackKw isOnBf (.loseKeywords #[.hexproof (some q)]) st).kw =
      KeywordAbility.hasHexproof st.kw := by
  apply applyLayer6Removal_loseKeywords_preserves_bare_hexproof
  intro hmem
  rw [← Array.mem_toList_iff] at hmem
  simp only [List.mem_singleton] at hmem
  exact nomatch hmem

/-- CR 613.1f: Removing a specific color hexproof ability (`"hexproof from [c1]"`) in Layer 6
leaves an already-separate `"hexproof from [c2]"` ability intact when `c1 ≠ c2`. -/
theorem applyLayer6Removal_loseHexproofFrom_color_preserves_other (trackKw isOnBf : Bool)
    (c1 c2 : Color) (hne : c1 ≠ c2) (st : Layer6State) :
    KeywordAbility.hexproof (some (.color (.literal c2))) ∈
        (applyLayer6Removal trackKw isOnBf
          (.loseKeywords #[.hexproof (some (.color (.literal c1)))]) st).kw ↔
      KeywordAbility.hexproof (some (.color (.literal c2))) ∈ st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · rw [Array.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hmem
      refine ⟨hmem, ?_⟩
      simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false]
      intro r hr hmatch
      have hr' : r = KeywordAbility.hexproof (some (.color (.literal c1))) := by
        simpa using hr
      subst hr'
      have hceq : (c1 == c2) = true := hmatch
      exact hne ((color_beq_iff_hexproof c1 c2).mp hceq)
  · exact Iff.rfl

/-- CR 613.1f / 702.11h: Layer-6 ability removals never increase the count of bare hexproof
instances. -/
theorem applyLayer6Removal_countHexproof_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countHexproof (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.countHexproof st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countHexproof_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countHexproof_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countHexproof #[] ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains bare hexproof grants bare hexproof to
the resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasHexproof_of_addHexproof (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasHexproof e.addKw = true) :
    KeywordAbility.hasHexproof
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHexproof_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHexproof_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasHexproof_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.11h: Applying any Layer-6 entry preserves the single-instance bare hexproof
bound `countHexproof ≤ 1`. -/
theorem applyLayer6Entry_countHexproof_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countHexproof cur.kw ≤ 1) :
    KeywordAbility.countHexproof
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw ≤ 1 := by
  have hbase :
      KeywordAbility.countHexproof
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countHexproof_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countHexproof_merge_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true => exact KeywordAbility.countHexproof_merge_le_one _ _ hbase
    | false => exact hbase
  | full =>
    exact KeywordAbility.countHexproof_merge_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasHexproof`. -/
theorem evalLayer6Fast_hasHexproof_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasHexproof (g.evalLayer6Fast o).kw =
      KeywordAbility.hasHexproof (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasHexproof (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed bare hexproof. -/
theorem mkLayer6InitState_masked_hasHexproof (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHexproof
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasHexproof]

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasHexproof bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasHexproof (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasHexproof
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasHexproof bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasHexproof]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasHexproof_applyTextChanges]

/-- CR 613.1f / 702.11h: `mkLayer6InitState` produces at most as many bare hexproof instances
as the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countHexproof_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countHexproof
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw ≤
      KeywordAbility.countHexproof bc.keywords := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countHexproof]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countHexproof_applyTextChanges]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 702.11h: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of bare hexproof instances. -/
theorem finalizeLayer6State_countHexproof_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countHexproof
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.countHexproof st.kw := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countHexproof_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countHexproof_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countHexproof_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 702.11h: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countHexproof ≤ 1` across arbitrary numbers of grants, counters, and removals. -/
theorem evalLayer6Loop_countHexproof_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countHexproof cur.kw ≤ 1) :
    KeywordAbility.countHexproof
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw ≤
      1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countHexproof_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 702.11h: `runLayer6Entries` preserves `countHexproof ≤ 1` whenever `initState`
has at most one bare hexproof instance and `finalize` does not increase hexproof count. -/
theorem runLayer6Entries_countHexproof_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countHexproof (finalize s).kw ≤
      KeywordAbility.countHexproof s.kw)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countHexproof initState.kw ≤ 1) :
    KeywordAbility.countHexproof
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countHexproof_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countHexproof_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 702.11h: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one bare
hexproof instance on any object whose base card (or LKI snapshot) has at most one printed bare
hexproof instance (`hle`), regardless of Auras, Equipment, keyword counters, static abilities,
or continuous effects in `g`. -/
theorem evalLayer6Aux_countHexproof_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countHexproof
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) ≤ 1) :
    KeywordAbility.countHexproof (evalLayer6Aux g needStaticsTs mode fuel o).kw ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countHexproof
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countHexproof]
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
      apply runLayer6Entries_countHexproof_le_one
      · intro s
        exact finalizeLayer6State_countHexproof_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countHexproof_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 702.11h / 613.1f: `Game.evalLayer6Fast g o` contains at most one bare `Keyword.hexproof`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed bare hexproof
instance (`hle`). -/
theorem evalLayer6Fast_hexproof_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countHexproof
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) ≤ 1) :
    KeywordAbility.countHexproof (g.evalLayer6Fast o).kw ≤ 1 :=
  evalLayer6Aux_countHexproof_le_one g false .full 2 o hle

/-- CR 702.11h / 613.1f: `Game.evalLayer6 g o` contains at most one bare `Keyword.hexproof`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed bare hexproof
instance (`hle`). -/
theorem evalLayer6_hexproof_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countHexproof
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) ≤ 1) :
    KeywordAbility.countHexproof (g.evalLayer6 o).kw ≤ 1 :=
  evalLayer6Aux_countHexproof_le_one g true .full 2 o hle

/-- CR 702.11h / 613.1f: `Game.currentKeywords g o` contains at most one bare `Keyword.hexproof`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed bare hexproof
instance (`hle`). -/
theorem currentKeywords_hexproof_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countHexproof
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) ≤ 1) :
    KeywordAbility.countHexproof (g.currentKeywords o) ≤ 1 :=
  evalLayer6Aux_countHexproof_le_one g false .keywords 2 o hle

/-- CR 702.11h / 613.1f: Exact bare hexproof count in `Game.currentKeywords g o` (`1` if
`g.hasHexproof o = true` and `0` if `g.hasHexproof o = false`) whenever `o`'s base card (or
LKI snapshot) has at most one printed bare hexproof instance (`hle`). -/
theorem currentKeywords_hexproof_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countHexproof
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords) ≤ 1) :
    KeywordAbility.countHexproof (g.currentKeywords o) =
      if g.hasHexproof o then 1 else 0 := by
  have hbound := currentKeywords_hexproof_count_le_one g o hle
  cases hh : g.hasHexproof o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countHexproof (g.currentKeywords o) :=
      (KeywordAbility.countHexproof_pos_iff _).mpr hh
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countHexproof_eq_zero_of_not_hasHexproof hh

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 bare hexproof status of
`o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasHexproof_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasHexproof = KeywordAbility.hasHexproof (g.evalLayer6Fast o).kw :=
  rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation `g.evalLayer6 o`
on bare hexproof. -/
theorem snapshot_hasHexproof_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasHexproof = KeywordAbility.hasHexproof (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasHexproof_eq_evalLayer6 g o

/-! ### 5. CR 702.11b,d / 102.2 / 102.3 / 115.1 / 702.18a — Permanent Hexproof & Direct Targeting -/

/-- CR 702.11d: `"hexproof from [color]"` matches source `src` iff `src` has that literal
color. -/
theorem matchesQualityFilter_color_literal (g : Game) (holder src : GameObject) (c : Color)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.color (.literal c)) youOverride? =
      (g.colors src).contains c := rfl

/-- CR 702.11d: `"hexproof from [cardType]"` matches source `src` iff `src` has card type
`ct`. -/
theorem matchesQualityFilter_cardType (g : Game) (holder src : GameObject) (ct : CardType)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.cardType ct) youOverride? =
      g.hasType src ct := rfl

/-- CR 702.11d: `"hexproof from [subtype]"` matches source `src` iff `src` has literal subtype
`s`. -/
theorem matchesQualityFilter_subtype_literal (g : Game) (holder src : GameObject)
    (s : CardSubtype) (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.subtype (.literal s)) youOverride? =
      g.hasSubtype src s := rfl

/-- CR 702.11d: `"hexproof from [pred]"` matches source `src` iff `src` satisfies `pred`
evaluated relative to `holder`. -/
theorem matchesQualityFilter_objectPred (g : Game) (holder src : GameObject)
    (pred : ObjectPred) (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src (.objectPred pred) youOverride? =
      g.evalStaticPredFull holder (youOverride?.getD (g.you holder)) src pred := rfl

/-- CR 702.11d: `"hexproof from multicolored"` matches source `src` iff `src` is
multicolored. -/
theorem matchesQualityFilter_multicolored (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src .multicolored youOverride? =
      (g.colors src).isMulticolored := rfl

/-- CR 702.11d: `"hexproof from each of its colors"` matches source `src` if and only if there
is some color `c ∈ Color.all` that `holder` has (`(g.colors holder).contains c = true`) and that
matches `"hexproof from [c]"` on `src`. -/
theorem matchesQualityFilter_eachOfItsColors_iff (g : Game) (holder src : GameObject)
    (youOverride? : Option PlayerId := none) :
    g.matchesQualityFilter holder src .eachOfItsColors youOverride? = true ↔
      ∃ c ∈ Color.all, (g.colors holder).contains c = true ∧
        g.matchesQualityFilter holder src (.color (.literal c)) youOverride? = true := by
  unfold matchesQualityFilter
  simp only [List.any_eq_true, Bool.and_eq_true]
  rfl

/-- CR 702.11b: Unconditional hexproof (`g.hasHexproof o = true`) implies
`g.hasHexproofFrom o src? = true` for every `src?` (whether `none` or `some src`). -/
theorem hasHexproofFrom_of_hasHexproof (g : Game) (o : GameObject)
    (src? : Option GameObject := none)
    (hhx : g.hasHexproof o = true) :
    g.hasHexproofFrom o src? = true := by
  unfold hasHexproofFrom
  simp [hhx]

/-- CR 702.11b,d: With no source object (`src? = none`), `g.hasHexproofFrom o none` equals
unconditional `g.hasHexproof o`. -/
theorem hasHexproofFrom_none_eq_hasHexproof (g : Game) (o : GameObject) :
    g.hasHexproofFrom o none = g.hasHexproof o := by
  unfold hasHexproofFrom
  exact Bool.or_false _

/-- CR 702.11b,d: Exact characterization of `Game.hasHexproofFrom o (some src)`: holds iff
`o` has unconditional hexproof or some `"hexproof from [quality]"` ability in
`g.effectiveKeywords o` whose quality filter matches `src`. -/
theorem hasHexproofFrom_some_iff (g : Game) (o src : GameObject) :
    g.hasHexproofFrom o (some src) = true ↔
      g.hasHexproof o = true ∨
        ∃ q, KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o ∧
          g.matchesQualityFilter o src q = true := by
  unfold hasHexproofFrom
  simp only [Bool.or_eq_true, ← Array.any_toList, List.any_eq_true]
  constructor
  · rintro (hh | ⟨k, hk, hmatch⟩)
    · exact Or.inl hh
    · cases k with
      | hexproof q? =>
        cases q? with
        | none => exact Bool.noConfusion hmatch
        | some q => exact Or.inr ⟨q, Array.mem_toList_iff.mp hk, hmatch⟩
      | _ => exact Bool.noConfusion hmatch
  · rintro (hh | ⟨q, hmem, hmatch⟩)
    · exact Or.inl hh
    · exact Or.inr ⟨.hexproof (some q), Array.mem_toList_iff.mpr hmem, hmatch⟩

/-- CR 702.11d: If `o` has `"hexproof from [q]"` in `g.effectiveKeywords o` and source `src`
matches `q`, then `g.hasHexproofFrom o (some src) = true`. -/
theorem hasHexproofFrom_of_mem_variant (g : Game) (o src : GameObject) (q : QualityFilter)
    (hmem : KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o)
    (hmatch : g.matchesQualityFilter o src q = true) :
    g.hasHexproofFrom o (some src) = true :=
  (hasHexproofFrom_some_iff g o src).mpr (Or.inr ⟨q, hmem, hmatch⟩)

/-- CR 702.11d: If `o` lacks unconditional hexproof and none of its `"hexproof from [quality]"`
abilities match `src`, then `g.hasHexproofFrom o (some src) = false`. -/
theorem hasHexproofFrom_false_of_no_matching_variant (g : Game) (o src : GameObject)
    (hno : g.hasHexproof o = false)
    (hnone : ∀ q, KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o →
      g.matchesQualityFilter o src q = false) :
    g.hasHexproofFrom o (some src) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (hasHexproofFrom_some_iff g o src).mp h with hh | ⟨q, hmem, hmatch⟩
  · rw [hno] at hh; exact Bool.noConfusion hh
  · rw [hnone q hmem] at hmatch; exact Bool.noConfusion hmatch

/-- CR 702.11b,d / 102.2 / 102.3 / 115.1: A permanent with hexproof (unconditional or matching
`g.targetingSourceObject? sourceId`) cannot be targeted by an opponent `caster` (neither the
permanent's controller nor a teammate of its controller). -/
theorem canBeTargetedBy_false_of_hasHexproofFrom_opponent (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    g.canBeTargetedBy caster o sourceId = false := by
  unfold canBeTargetedBy
  simp [hhx, hnotCtrl, hnotTeam]

/-- CR 702.11b / 102.2 / 102.3 / 115.1: A permanent with unconditional hexproof
(`g.hasHexproof o = true`) cannot be targeted by an opponent `caster` from any `sourceId`
(whether `none` or `some sid`). -/
theorem canBeTargetedBy_false_of_hasHexproof_opponent (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hhx : g.hasHexproof o = true)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    g.canBeTargetedBy caster o sourceId = false :=
  canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId
    (hasHexproofFrom_of_hasHexproof g o _ hhx) hnotCtrl hnotTeam

/-- CR 702.11d / 102.2 / 102.3 / 115.1: A permanent with `"hexproof from [q]"` cannot be
targeted by an opponent's spell or ability whose resolved source `src` matches `q`. -/
theorem canBeTargetedBy_false_of_hexproofFrom_opponent (g : Game) (caster : PlayerId)
    (o src : GameObject) (sourceId : Option ObjectId := none) (q : QualityFilter)
    (hsrc : g.targetingSourceObject? sourceId = some src)
    (hmem : KeywordAbility.hexproof (some q) ∈ g.effectiveKeywords o)
    (hmatch : g.matchesQualityFilter o src q = true)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    g.canBeTargetedBy caster o sourceId = false := by
  apply canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId _ hnotCtrl hnotTeam
  rw [hsrc]
  exact hasHexproofFrom_of_mem_variant g o src q hmem hmatch

/-- CR 702.11b,d / 702.18a / 115.1: A permanent's controller can still target it even while it
has hexproof (unconditional or quality-filtered), provided it lacks shroud and is not blocked
by protection or source-targeting restrictions (contrasting with Shroud CR 702.18a). -/
theorem canBeTargetedBy_true_of_controller_with_hexproof (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hctrl : g.controlledBy o caster = true)
    (hnoShroud : g.hasShroud o = false)
    (hnoSrcBlock :
      (match g.targetingSourceObject? sourceId with
       | some src =>
         let isAb :=
           src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
             src.zone != .stack
         g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
       | none => (g.effectiveKeywords o).contains (.protection .everything)) = false)
    (_hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true) :
    g.canBeTargetedBy caster o sourceId = true := by
  unfold canBeTargetedBy
  cases hsrc : g.targetingSourceObject? sourceId with
  | none =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hctrl, hnoSrcBlock]
  | some src =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hctrl, hnoSrcBlock]

/-- CR 702.11b,d / 102.3 / 702.18a / 115.1: In a team game, a teammate of a permanent's
controller is not an opponent (CR 102.3) and can still target the permanent even while it has
hexproof (unconditional or quality-filtered; contrasting with Shroud CR 702.18a). -/
theorem canBeTargetedBy_true_of_teammate_with_hexproof (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (hteam : (g.controllerOf o).any (g.areTeammates · caster) = true)
    (hnoShroud : g.hasShroud o = false)
    (hnoSrcBlock :
      (match g.targetingSourceObject? sourceId with
       | some src =>
         let isAb :=
           src.abilityEffect.isSome || src.triggeredAbility.isSome || src.isReflexive ||
             src.zone != .stack
         g.protectedFrom o src || g.cantBeTargetedBySource o src caster isAb
       | none => (g.effectiveKeywords o).contains (.protection .everything)) = false)
    (_hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true) :
    g.canBeTargetedBy caster o sourceId = true := by
  unfold canBeTargetedBy
  cases hsrc : g.targetingSourceObject? sourceId with
  | none =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hteam, hnoSrcBlock]
  | some src =>
    simp only [hsrc] at hnoSrcBlock
    simp [hnoShroud, hteam, hnoSrcBlock]

/-- CR 702.11b,d / 102.3 / 115.1: Any permanent that `caster` can legally target via
`Game.canBeTargetedBy` either does not have matching hexproof from the source, is controlled by
`caster`, or is controlled by a teammate of `caster`. -/
theorem canBeTargetedBy_true_implies_not_opponent_hexproofFrom (g : Game) (caster : PlayerId)
    (o : GameObject) (sourceId : Option ObjectId := none)
    (htgt : g.canBeTargetedBy caster o sourceId = true) :
    g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false ∨
      g.controlledBy o caster = true ∨
      (g.controllerOf o).any (g.areTeammates · caster) = true := by
  unfold canBeTargetedBy at htgt
  dsimp only at htgt
  have hmid :
      (!g.hasHexproofFrom o (g.targetingSourceObject? sourceId) || g.controlledBy o caster ||
        (g.controllerOf o).any (g.areTeammates · caster)) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htgt).1).2
  cases hh : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) with
  | false => exact Or.inl rfl
  | true =>
    simp only [hh, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hmid
    exact Or.inr hmid

/-- CR 702.11b,d / 102.3 / 115.1: Exact conjunct decomposition of `Game.canBeTargetedBy`,
isolating the hexproof clause `(!hasHexproofFrom || controlledBy || teammate)` from shroud and
protection/source-restriction checks. -/
theorem canBeTargetedBy_hexproof_clause_iff (g : Game) (caster : PlayerId) (o : GameObject)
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
      (g.hasHexproofFrom o src? = false ∨
        g.controlledBy o caster = true ∨
        (g.controllerOf o).any (g.areTeammates · caster) = true) ∧
      srcBlocked = false := by
  unfold canBeTargetedBy
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', and_assoc, or_assoc]
  exact Iff.rfl

/-- CR 702.11b,d / 115.1: When a permanent has no matching hexproof from the source
(`g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false`, covering both hexproof-free
permanents and non-matching `"hexproof from [quality]"` sources), `Game.canBeTargetedBy`
reduces purely to shroud and protection/source-restriction checks. -/
theorem canBeTargetedBy_eq_of_no_hexproofFrom (g : Game) (caster : PlayerId) (o : GameObject)
    (sourceId : Option ObjectId := none)
    (hno : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false) :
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
      !g.hasShroud o && !srcBlocked := by
  unfold canBeTargetedBy
  dsimp only
  rw [hno]
  simp only [Bool.not_false, Bool.true_or, Bool.and_true]
  rfl

/-! ### 6. CR 702.11c / 102.2 / 102.3 / 114.4 / 115.1 / 611.2c — Player Hexproof -/

/-- CR 702.11c / 114.4: A battlefield permanent or command-zone emblem whose static ability
satisfies the player-hexproof rule predicate for `p` and `src?` causes
`Game.playerHasHexproof g p src? = true`. -/
theorem playerHasHexproof_of_static (g : Game) (p : PlayerId)
    (src? : Option GameObject := none)
    (src : GameObject) (ab : StaticAbility)
    (hsrc : src ∈ g.battlefieldAndEmblems)
    (hab : ab ∈ g.staticAbilities src)
    (hrule : ab.anyRule (fun c? r =>
      c?.all (fun c => g.evalStaticCondFull src (g.you src) c) &&
        match r with
        | .player (.hexproof w none) => g.matchStaticPlayerFilterFull src (g.you src) w p
        | .player (.hexproof w (some q)) =>
          g.matchStaticPlayerFilterFull src (g.you src) w p &&
            match src? with
            | some s => g.matchesQualityFilter src s q
            | none => false
        | _ => false) = true) :
    g.playerHasHexproof p src? = true := by
  unfold playerHasHexproof
  apply Bool.or_eq_true_iff.mpr
  left
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨src, Array.mem_toList_iff.mpr hsrc, ?_⟩
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨ab, Array.mem_toList_iff.mpr hab, hrule⟩

/-- CR 702.11c / 114.4: Direct form for a `.ruleModifying cond? (.player (.hexproof who none))`
static ability on a battlefield permanent or command-zone emblem granting unconditional
hexproof to player `p`. -/
theorem playerHasHexproof_of_ruleModifying_unconditional (g : Game) (p : PlayerId)
    (src? : Option GameObject := none)
    (src : GameObject) (cond? : Option Condition) (who : PlayerFilter)
    (hsrc : src ∈ g.battlefieldAndEmblems)
    (hab : StaticAbility.ruleModifying cond? (.player (.hexproof who none)) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src (g.you src) c) = true)
    (hwho : g.matchStaticPlayerFilterFull src (g.you src) who p = true) :
    g.playerHasHexproof p src? = true := by
  apply playerHasHexproof_of_static g p src? src _ hsrc hab
  simp [StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten,
    hcond, hwho]

/-- CR 702.11c / 114.4 (engine quality-filtered player-hexproof generalization of CR 702.11c–d):
Direct form for a `.ruleModifying cond? (.player (.hexproof who (some q)))` static ability on
a battlefield permanent or command-zone emblem granting quality-filtered hexproof to player `p`
against matching source `s`. -/
theorem playerHasHexproof_of_ruleModifying_quality (g : Game) (p : PlayerId)
    (src s : GameObject) (cond? : Option Condition) (who : PlayerFilter) (q : QualityFilter)
    (hsrc : src ∈ g.battlefieldAndEmblems)
    (hab : StaticAbility.ruleModifying cond? (.player (.hexproof who (some q))) ∈
      g.staticAbilities src)
    (hcond : cond?.all (fun c => g.evalStaticCondFull src (g.you src) c) = true)
    (hwho : g.matchStaticPlayerFilterFull src (g.you src) who p = true)
    (hmatch : g.matchesQualityFilter src s q = true) :
    g.playerHasHexproof p (some s) = true := by
  apply playerHasHexproof_of_static g p (some s) src _ hsrc hab
  simp [StaticAbility.anyRule, StaticAbility.anyRuleWithScope, RuleModification.flatten,
    hcond, hwho, hmatch]

/-- CR 702.11c / 611.2c: An active continuous effect `.playerRule p (.hexproof none srcId? _) d`
in `g.activeEffects` gives `Game.playerHasHexproof g p src? = true` for every `src?`. -/
theorem playerHasHexproof_of_activeEffect_unconditional (g : Game) (p : PlayerId)
    (src? : Option GameObject := none)
    (eid : EffectId) (srcId? : Option ObjectId) (grantedBy : Option PlayerId)
    (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.playerRule p (.hexproof none srcId? grantedBy) d) ∈
      g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.playerHasHexproof p src? = true := by
  unfold playerHasHexproof
  apply Bool.or_eq_true_iff.mpr
  right
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨(eid, .playerRule p (.hexproof none srcId? grantedBy) d),
    Array.mem_toList_iff.mpr hmem, ?_⟩
  simp [playerId_beq_iff_hexproof, hdur]

/-- CR 702.11c / 611.2c (engine quality-filtered player-hexproof generalization of CR 702.11c–d):
An active continuous effect `.playerRule p (.hexproof (some qf) srcId? _) d` in
`g.activeEffects` gives `Game.playerHasHexproof g p (some s) = true` whenever source `s`
matches `qf`. -/
theorem playerHasHexproof_of_activeEffect_quality (g : Game) (p : PlayerId) (s : GameObject)
    (eid : EffectId) (qf : QualityFilter) (srcId? : Option ObjectId)
    (grantedBy : Option PlayerId) (d : EffectDuration)
    (hmem : (eid, ContinuousEffectSpec.playerRule p (.hexproof (some qf) srcId? grantedBy) d) ∈
      g.activeEffects)
    (hdur : g.durationActive d = true)
    (hmatch : g.matchesQualityFilter
      ((srcId?.bind g.damageSourceById?).getD
        { (default : GameObject) with id := noSourceSentinelId, owner := p, controller := some p })
      s qf (youOverride? := some p) = true) :
    g.playerHasHexproof p (some s) = true := by
  unfold playerHasHexproof
  apply Bool.or_eq_true_iff.mpr
  right
  rw [← Array.any_toList, List.any_eq_true]
  refine ⟨(eid, .playerRule p (.hexproof (some qf) srcId? grantedBy) d),
    Array.mem_toList_iff.mpr hmem, ?_⟩
  simp [playerId_beq_iff_hexproof, hdur, hmatch]

/-- CR 702.11c / 102.2 / 102.3 / 115.1: A player with hexproof
(`g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true`) cannot be targeted by
an opponent `caster` (neither `target` themselves nor a teammate of `target`). -/
theorem playerCanBeTargetedBy_false_of_playerHasHexproof_opponent (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (hhx : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ target)
    (hnotTeam : g.areTeammates caster target = false) :
    g.playerCanBeTargetedBy caster target sourceId = false := by
  unfold playerCanBeTargetedBy
  have hbeq : (caster == target) = false :=
    Bool.eq_false_iff.mpr fun h => hne ((playerId_beq_iff_hexproof caster target).mp h)
  simp [hbeq, hnotTeam, hhx]

/-- CR 702.11c / 115.1: A player with hexproof can still target themselves (assuming they are
still in the game and lack player protection from the source). -/
theorem playerCanBeTargetedBy_true_of_self_with_hexproof (g : Game) (p : PlayerId)
    (sourceId : Option ObjectId := none)
    (hin : g.stillInGame p = true)
    (hnoProt : g.playerProtectedFrom p (g.targetingSourceObject? sourceId) = false)
    (_hhx : g.playerHasHexproof p (g.targetingSourceObject? sourceId) = true) :
    g.playerCanBeTargetedBy p p sourceId = true := by
  unfold playerCanBeTargetedBy
  have hbeq : (p == p) = true := (playerId_beq_iff_hexproof p p).mpr rfl
  simp [hin, hbeq, hnoProt]

/-- CR 702.11c / 102.3 / 115.1: In a team game, a teammate of a player with hexproof is not an
opponent (CR 102.3) and can still target that player (assuming the player is still in the game
and lacks player protection from the source). -/
theorem playerCanBeTargetedBy_true_of_teammate_with_hexproof (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (hin : g.stillInGame target = true)
    (hteam : g.areTeammates caster target = true)
    (hnoProt : g.playerProtectedFrom target (g.targetingSourceObject? sourceId) = false)
    (_hhx : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true) :
    g.playerCanBeTargetedBy caster target sourceId = true := by
  unfold playerCanBeTargetedBy
  simp [hin, hteam, hnoProt]

/-- CR 702.11c / 102.3 / 115.1: Any player `target` that `caster` can legally target via
`Game.playerCanBeTargetedBy` is either `caster` themselves, a teammate of `caster`, or lacks
matching player hexproof from the source. -/
theorem playerCanBeTargetedBy_true_implies_not_opponent_hexproof (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (htgt : g.playerCanBeTargetedBy caster target sourceId = true) :
    caster = target ∨ g.areTeammates caster target = true ∨
      g.playerHasHexproof target (g.targetingSourceObject? sourceId) = false := by
  unfold playerCanBeTargetedBy at htgt
  dsimp only at htgt
  have hmid :
      (caster == target || g.areTeammates caster target ||
        !g.playerHasHexproof target (g.targetingSourceObject? sourceId)) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp htgt).1).2
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at hmid
  rcases hmid with (heq | hteam) | hno
  · exact Or.inl ((playerId_beq_iff_hexproof caster target).mp heq)
  · exact Or.inr (Or.inl hteam)
  · exact Or.inr (Or.inr hno)

/-- CR 702.11c / 102.3 / 115.1: Exact conjunct decomposition of `Game.playerCanBeTargetedBy`. -/
theorem playerCanBeTargetedBy_hexproof_clause_iff (g : Game) (caster target : PlayerId)
    (sourceId : Option ObjectId := none) :
    g.playerCanBeTargetedBy caster target sourceId = true ↔
      g.stillInGame target = true ∧
      (caster = target ∨ g.areTeammates caster target = true ∨
        g.playerHasHexproof target (g.targetingSourceObject? sourceId) = false) ∧
      g.playerProtectedFrom target (g.targetingSourceObject? sourceId) = false := by
  unfold playerCanBeTargetedBy
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    playerId_beq_iff_hexproof, and_assoc, or_assoc]

/-- CR 702.11c / 115.1: When `target` does not have matching hexproof from the source,
`Game.playerCanBeTargetedBy` reduces purely to `stillInGame` and player protection. -/
theorem playerCanBeTargetedBy_eq_of_no_playerHasHexproof (g : Game)
    (caster target : PlayerId) (sourceId : Option ObjectId := none)
    (hno : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = false) :
    g.playerCanBeTargetedBy caster target sourceId =
      (g.stillInGame target && !g.playerProtectedFrom target (g.targetingSourceObject? sourceId)) := by
  unfold playerCanBeTargetedBy
  simp [hno]

/-- Exact membership characterization of `Game.legalPlayerTargets`. -/
theorem mem_legalPlayerTargets_iff (g : Game) (caster : PlayerId) (ps : Array Player)
    (sourceId : Option ObjectId := none) (t : Target) :
    t ∈ g.legalPlayerTargets caster ps sourceId ↔
      ∃ pl ∈ ps, g.playerCanBeTargetedBy caster pl.id sourceId = true ∧
        g.protectionFromEverything pl.id = false ∧ t = Target.player pl.id := by
  unfold legalPlayerTargets playerTargets
  rw [Array.mem_map]
  constructor
  · rintro ⟨pl, hfilt, rfl⟩
    rcases Array.mem_filter.mp hfilt with ⟨hfilt1, hnotProt⟩
    rcases Array.mem_filter.mp hfilt1 with ⟨hmem, hcan⟩
    exact ⟨pl, hmem, hcan, by simpa using hnotProt, rfl⟩
  · rintro ⟨pl, hmem, hcan, hnotProt, rfl⟩
    refine ⟨pl, Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨hmem, hcan⟩, by simp [hnotProt]⟩, rfl⟩

/-- CR 702.11c / 102.2 / 102.3 / 115.1: Every `Target.player pid` in `Game.legalPlayerTargets`
satisfies `Game.playerCanBeTargetedBy caster pid sourceId = true`. -/
theorem mem_legalPlayerTargets_implies_playerCanBeTargetedBy (g : Game) (caster : PlayerId)
    (ps : Array Player) (sourceId : Option ObjectId := none) (pid : PlayerId)
    (hmem : Target.player pid ∈ g.legalPlayerTargets caster ps sourceId) :
    g.playerCanBeTargetedBy caster pid sourceId = true := by
  rcases (mem_legalPlayerTargets_iff g caster ps sourceId (Target.player pid)).mp hmem with
    ⟨pl, _, hcan, _, heq⟩
  have hid : pl.id = pid := (Target.player.inj heq).symm
  rw [← hid]
  exact hcan

/-- CR 702.11c / 102.2 / 102.3 / 115.1: An opponent `caster` cannot target a player `target`
with hexproof in `Game.legalPlayerTargets`. -/
theorem not_mem_legalPlayerTargets_of_playerHasHexproof_opponent (g : Game)
    (caster target : PlayerId) (ps : Array Player) (sourceId : Option ObjectId := none)
    (hhx : g.playerHasHexproof target (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ target)
    (hnotTeam : g.areTeammates caster target = false) :
    Target.player target ∉ g.legalPlayerTargets caster ps sourceId := by
  intro hmem
  have hcan := mem_legalPlayerTargets_implies_playerCanBeTargetedBy g caster ps sourceId target hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster target sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

/-! ### 7. CR 702.11b–d / 115.1 / 115.4 / 303.4a / 601.2c / 603.3d / 608.2b — Target Collection & Fizzling -/

private theorem findObject?_mem_objects_hexproof (g : Game) (id : ObjectId) (o : GameObject)
    (h : g.findObject? id = some o) : o ∈ g.objects := by
  unfold findObject? at h
  cases hidx : g.findObjectIdx? id with
  | none => simp [hidx] at h
  | some i =>
    simp only [hidx] at h
    exact Array.mem_of_getElem? h

private theorem battlefield_mem_objects_hexproof (g : Game) {o : GameObject}
    (hbf : o ∈ g.battlefield) : o ∈ g.objects := by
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
          exact findObject?_mem_objects_hexproof g id obj hfind
        · simp at hres
    · exact (Array.mem_filter.mp hz).1
  · exact (Array.mem_filter.mp hz).1

private theorem battlefield_eq_of_distinctIds_hexproof {g : Game}
    (hdist : DistinctObjectIds g.objects) {o x : GameObject}
    (ho : o ∈ g.battlefield) (hx : x ∈ g.battlefield) (hid : x.id = o.id) :
    x = o := by
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects_hexproof g hx) with ⟨i, hi, rfl⟩
  rcases Array.mem_iff_getElem.mp (battlefield_mem_objects_hexproof g ho) with ⟨j, hj, rfl⟩
  have hij : i = j := hdist i j hi hj hid
  subst hij
  rfl

/-- Exact membership characterization of `Game.legalPermanentTargets`. -/
theorem mem_legalPermanentTargets_iff_hexproof (g : Game) (caster : PlayerId)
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

/-- CR 702.11b,d / 102.3 / 115.1: Every `Target.permanent tid` returned by
`Game.legalPermanentTargets` witnesses a battlefield permanent satisfying `canBeTargetedBy`
(and hence not blocked by opponent hexproof or `"hexproof from [quality]"`). -/
theorem mem_legalPermanentTargets_implies_not_opponent_hexproof (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hmem : Target.permanent tid ∈ g.legalPermanentTargets caster pred sourceId) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ pred o = true ∧
      g.canBeTargetedBy caster o sourceId = true ∧
      (g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = false ∨
        g.controlledBy o caster = true ∨
        (g.controllerOf o).any (g.areTeammates · caster) = true) := by
  rcases (mem_legalPermanentTargets_iff_hexproof g caster pred sourceId (Target.permanent tid)).mp
      hmem with ⟨o, hbf, hpred, htgt, heq⟩
  have hid : o.id = tid := (Target.permanent.inj heq).symm
  exact ⟨o, hbf, hid, hpred, htgt,
    canBeTargetedBy_true_implies_not_opponent_hexproofFrom g caster o sourceId htgt⟩

/-- CR 702.11b,d / 102.3 / 115.1: If every battlefield permanent with id `tid` has matching
hexproof from the source and is controlled by neither `caster` nor a teammate of `caster`, then
`Target.permanent tid` is not in `Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (pred : GameObject → Bool) (sourceId : Option ObjectId := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalPermanentTargets caster pred sourceId := by
  intro hmem
  rcases mem_legalPermanentTargets_implies_not_opponent_hexproof g caster pred sourceId tid
      hmem with ⟨o, hbf, hid, _, htgt, _⟩
  rcases hblk o hbf hid with ⟨hhx, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11b,d / 102.3 / 115.1: Under `DistinctObjectIds g.objects`, a battlefield permanent
`o` with matching hexproof (unconditional or quality-filtered) never appears as
`Target.permanent o.id` in an opponent's `Game.legalPermanentTargets`. -/
theorem not_mem_legalPermanentTargets_of_distinctIds_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (pred : GameObject → Bool) (sourceId : Option ObjectId := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent o.id ∉ g.legalPermanentTargets caster pred sourceId := by
  apply not_mem_legalPermanentTargets_of_hasHexproofFrom_opponent
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds_hexproof hdist hbf hxbf hxid]
  exact ⟨hhx, hnotCtrl, hnotTeam⟩

/-- Unified invariant for every target `t` returned by target-collection routines:
permanent targets witness `canBeTargetedBy = true` (CR 702.11b,d) and player targets
witness `playerCanBeTargetedBy = true` (CR 702.11c). -/
private def TargetLegalUnderHexproof (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (t : Target) : Prop :=
  (∀ tid, t = Target.permanent tid →
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true) ∧
  (∀ pid, t = Target.player pid →
    g.playerCanBeTargetedBy caster pid sourceId = true)

private theorem pushUniqueTarget_preserves_hx {P : Target → Prop}
    {acc : Array Target} {t : Target}
    (hacc : ∀ x ∈ acc, P x) (ht : P t) :
    ∀ x ∈ (if acc.contains t then acc else acc.push t), P x := by
  split
  · exact hacc
  · intro x hx
    rcases Array.mem_push.mp hx with h1 | rfl
    · exact hacc x h1
    · exact ht

private theorem foldl_pushUniqueTarget_preserves_hx {P : Target → Prop}
    (xs : List Target) (acc : Array Target)
    (hacc : ∀ x ∈ acc, P x) (hxs : ∀ x ∈ xs, P x) :
    ∀ x ∈ xs.foldl (fun a t => if a.contains t then a else a.push t) acc, P x := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (pushUniqueTarget_preserves_hx hacc (hxs t List.mem_cons_self))
      (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private theorem legalPlayerTargets_legal_hx (g : Game) (caster : PlayerId)
    (ps : Array Player) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPlayerTargets caster ps sourceId,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  constructor
  · intro tid hEq
    unfold legalPlayerTargets playerTargets at ht
    rcases Array.mem_map.mp ht with ⟨pl, _, hmap⟩
    rw [← hmap] at hEq
    exact nomatch hEq
  · intro pid hEq
    subst hEq
    exact mem_legalPlayerTargets_implies_playerCanBeTargetedBy g caster ps sourceId pid ht

private theorem legalPermanentTargets_legal_hx (g : Game) (caster : PlayerId)
    (pred : GameObject → Bool) (sourceId : Option ObjectId) :
    ∀ t ∈ g.legalPermanentTargets caster pred sourceId,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  constructor
  · intro tid hEq
    subst hEq
    rcases mem_legalPermanentTargets_implies_not_opponent_hexproof g caster pred sourceId tid
        ht with ⟨o, hbf, hid, _, htgt, _⟩
    exact ⟨o, hbf, hid, htgt⟩
  · intro pid hEq
    unfold legalPermanentTargets at ht
    rcases Array.mem_map.mp ht with ⟨o, _, hmap⟩
    rw [← hmap] at hEq
    exact nomatch hEq

private theorem card_target_legal_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (oid : ObjectId) :
    TargetLegalUnderHexproof g caster sourceId (Target.card oid) :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

private theorem legalGraveyardCardTargets_legal_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) (p : PlayerId) (pred : GameObject → Bool) :
    ∀ t ∈ g.legalGraveyardCardTargets p pred,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  unfold legalGraveyardCardTargets at ht
  rcases Array.mem_filterMap.mp ht with ⟨id, _, hres⟩
  cases hfind : g.findObject? id with
  | none => simp [hfind] at hres
  | some o =>
    simp only [hfind] at hres
    split at hres
    · simp only [Option.some.injEq] at hres
      subst hres
      exact card_target_legal_hx g caster sourceId o.id
    · simp at hres

private theorem foldl_append_preserves_gen_hx {α β : Type} {P : β → Prop}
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

private theorem card_of_ite_some_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) {c : Bool} {oid : ObjectId} {t : Target}
    (h : (if c then some (Target.card oid) else none) = some t) :
    TargetLegalUnderHexproof g caster sourceId t := by
  cases c <;> simp at h
  subst h
  exact card_target_legal_hx g caster sourceId oid

private theorem card_of_stackAbility_filter_hx (g : Game) (caster : PlayerId)
    (sourceId : Option ObjectId) {c1 c2 : Bool} {opt : Option GameObject}
    {p : GameObject → Bool} {oid : ObjectId} {t : Target}
    (h : (if c1 then
            if c2 then some (Target.card oid)
            else match opt with
              | some src => if p src then some (Target.card oid) else none
              | none => none
          else none) = some t) :
    TargetLegalUnderHexproof g caster sourceId t := by
  cases c1 with
  | false => simp at h
  | true =>
    cases c2 with
    | true => simp at h; subst h; exact card_target_legal_hx g caster sourceId oid
    | false =>
      cases opt with
      | none => simp at h
      | some src =>
        cases hp : p src <;> simp [hp] at h
        subst h
        exact card_target_legal_hx g caster sourceId oid

private theorem array_foldl_pushUniqueTarget_zones_hx {α : Type} {P : Target → Prop}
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
      exact foldl_pushUniqueTarget_preserves_hx (f x).toList acc hacc
        (fun t ht => hls x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    · exact fun y hy => hls y (List.mem_cons_of_mem _ hy)

private theorem legalTargetsForDomain_aux_hx (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId)
    (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) :
    ∀ (n : Nat) (domain : TargetDomain), sizeOf domain ≤ n →
      ∀ t ∈ g.legalTargetsForDomain caster domain sourceId stackSelfId
          priorTargetSlots chosenXOverride,
        TargetLegalUnderHexproof g caster sourceId t := by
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
          (∀ x ∈ acc, TargetLegalUnderHexproof g caster sourceId x) →
          ∀ x ∈ ls.foldl (fun acc ⟨d, _⟩ =>
            (g.legalTargetsForDomain caster d sourceId stackSelfId
              priorTargetSlots chosenXOverride).foldl
              (fun a t => if a.contains t then a else a.push t) acc) acc,
            TargetLegalUnderHexproof g caster sourceId x := by
        intro ls
        induction ls with
        | nil => intro acc hacc; exact hacc
        | cons hd rest ihr =>
          intro acc hacc
          rcases hd with ⟨d, hdMem⟩
          simp only [List.foldl_cons]
          apply ihr
          rw [← Array.foldl_toList]
          apply foldl_pushUniqueTarget_preserves_hx _ acc hacc
          have hsz : sizeOf d < sizeOf (TargetDomain.anyOf ds) := by
            have h1 : sizeOf d < sizeOf ds := Array.sizeOf_lt_of_mem hdMem
            simp only [TargetDomain.anyOf.sizeOf_spec]
            omega
          intro x hx
          exact ih d (by omega) x (Array.mem_toList_iff.mp hx)
      exact hfold ds.attach.toList #[] (fun x hx => by simp at hx)
    | player pf =>
      unfold legalTargetsForDomain
      exact legalPlayerTargets_legal_hx g caster _ sourceId
    | anyTarget rp =>
      unfold legalTargetsForDomain
      cases rp with
      | any =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_legal_hx g caster _ sourceId t h1
        · exact legalPermanentTargets_legal_hx g caster _ sourceId t h2
      | otherThan ref =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_legal_hx g caster _ sourceId t h1
        · exact legalPermanentTargets_legal_hx g caster _ sourceId t h2
      | filtered objPred pf =>
        intro t ht
        rcases Array.mem_append.mp ht with h1 | h2
        · exact legalPlayerTargets_legal_hx g caster _ sourceId t h1
        · exact legalPermanentTargets_legal_hx g caster _ sourceId t h2
    | stackAbility ctrl srcPred kind singleOnly =>
      unfold legalTargetsForDomain
      intro t ht
      rcases Array.mem_filterMap.mp ht with ⟨e, _, hres⟩
      cases hfind : g.findObject? e.objectId with
      | none => simp [hfind] at hres
      | some o =>
        simp only [hfind] at hres
        exact card_of_stackAbility_filter_hx g caster sourceId hres
    | object zs pred =>
      unfold legalTargetsForDomain
      intro t ht
      dsimp only at ht
      refine array_foldl_pushUniqueTarget_zones_hx zs.zones _ ?_ t ht
      intro zk _ t htArr
      cases zk with
      | battlefield =>
        exact legalPermanentTargets_legal_hx g caster _ sourceId t htArr
      | stack =>
        rcases Array.mem_filterMap.mp htArr with ⟨e, _, hres⟩
        cases hfind : g.findObject? e.objectId with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact card_of_ite_some_hx g caster sourceId hres
      | graveyard =>
        rw [← Array.foldl_toList] at htArr
        exact foldl_append_preserves_gen_hx _ _ #[] (fun x hx => by simp at hx)
          (fun pid _ y hy => legalGraveyardCardTargets_legal_hx g caster sourceId pid _ y hy)
          t htArr
      | hand =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen_hx _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact card_of_ite_some_hx g caster sourceId hres
      | library =>
        dsimp only at htArr
        rw [← Array.foldl_toList] at htArr
        refine foldl_append_preserves_gen_hx _ _ #[] (fun x hx => by simp at hx) ?_ t htArr
        intro pid _ y hy
        rcases Array.mem_filterMap.mp hy with ⟨id, _, hres⟩
        cases hfind : g.findObject? id with
        | none => simp [hfind] at hres
        | some o =>
          simp only [hfind] at hres
          exact card_of_ite_some_hx g caster sourceId hres
      | exile =>
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact card_of_ite_some_hx g caster sourceId hres
      | command =>
        rcases Array.mem_filterMap.mp htArr with ⟨o, _, hres⟩
        exact card_of_ite_some_hx g caster sourceId hres
      | ante | outside =>
        simp at htArr

/-- CR 702.11b,d / 115.1 / 115.4: For ANY `TargetDomain`, every `Target.permanent tid`
returned by `Game.legalTargetsForDomain` corresponds to a battlefield permanent satisfying
`Game.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalTargetsForDomain_permanent_implies_canBeTargetedBy (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true :=
  (legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots chosenXOverride
    (sizeOf domain) domain (Nat.le_refl _) (Target.permanent tid) hmem).1 tid rfl

/-- CR 702.11c / 115.1 / 115.4: For ANY `TargetDomain` (including `.player`, `.anyTarget`, and
`.anyOf`), every `Target.player pid` returned by `Game.legalTargetsForDomain` satisfies
`Game.playerCanBeTargetedBy caster pid sourceId = true`. -/
theorem mem_legalTargetsForDomain_player_implies_playerCanBeTargetedBy (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hmem : Target.player pid ∈
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride) :
    g.playerCanBeTargetedBy caster pid sourceId = true :=
  (legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots chosenXOverride
    (sizeOf domain) domain (Nat.le_refl _) (Target.player pid) hmem).2 pid rfl

/-- CR 702.11b,d / 102.3 / 115.1 / 115.4: An opponent-blocked hexproof / `hexproof from
[quality]` permanent never appears as `Target.permanent tid` in `Game.legalTargetsForDomain`. -/
theorem not_mem_legalTargetsForDomain_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForDomain_permanent_implies_canBeTargetedBy g caster domain sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, htgt⟩
  rcases hblk o hbf hid with ⟨hhx, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11c / 102.3 / 115.1 / 115.4: An opponent-blocked player with hexproof never appears
as `Target.player pid` in `Game.legalTargetsForDomain` (including `.player`, `.anyTarget`, and
`.anyOf`). -/
theorem not_mem_legalTargetsForDomain_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (domain : TargetDomain)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉
      g.legalTargetsForDomain caster domain sourceId stackSelfId priorTargetSlots chosenXOverride := by
  intro hmem
  have hcan := mem_legalTargetsForDomain_player_implies_playerCanBeTargetedBy g caster domain
    sourceId stackSelfId priorTargetSlots chosenXOverride pid hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster pid sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

private theorem legalTargetsForSlot_legal_hx (g : Game) (caster : PlayerId) (slot : TargetSlot)
    (sourceId stackSelfId : Option ObjectId) (priorTargetSlots : Array (Array Target))
    (chosenXOverride : Option Nat) :
    ∀ t ∈ g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t hmem
  unfold legalTargetsForSlot at hmem
  dsimp only at hmem
  cases honly : slot.onlyIf? with
  | none =>
    simp only [honly] at hmem
    exact legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots
      chosenXOverride _ _ (Nat.le_refl _) t hmem
  | some cond =>
    simp only [honly] at hmem
    split at hmem
    · simp at hmem
    · exact legalTargetsForDomain_aux_hx g caster sourceId stackSelfId priorTargetSlots
        chosenXOverride _ _ (Nat.le_refl _) t hmem

/-- CR 702.11b,d / 115.1: Every `Target.permanent tid` returned by `Game.legalTargetsForSlot`
corresponds to a battlefield permanent satisfying `Game.canBeTargetedBy`. -/
theorem mem_legalTargetsForSlot_permanent_implies_canBeTargetedBy (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true :=
  (legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorTargetSlots
    chosenXOverride (Target.permanent tid) hmem).1 tid rfl

/-- CR 702.11c / 115.1: Every `Target.player pid` returned by `Game.legalTargetsForSlot`
satisfies `Game.playerCanBeTargetedBy`. -/
theorem mem_legalTargetsForSlot_player_implies_playerCanBeTargetedBy (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hmem : Target.player pid ∈
      g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride) :
    g.playerCanBeTargetedBy caster pid sourceId = true :=
  (legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorTargetSlots
    chosenXOverride (Target.player pid) hmem).2 pid rfl

/-- CR 702.11b,d / 102.3 / 115.1: `contains (Target.permanent tid)` on
`Game.legalTargetsForSlot` is `false` whenever every battlefield permanent with id `tid` is
blocked by opponent hexproof / `hexproof from [quality]`. -/
theorem legalTargetsForSlot_contains_permanent_false_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.permanent tid) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem := (array_contains_target_iff_mem_hexproof _ _).mp hcont
  rcases mem_legalTargetsForSlot_permanent_implies_canBeTargetedBy g caster slot sourceId
      stackSelfId priorTargetSlots chosenXOverride tid hmem with ⟨o, hbf, hid, htgt⟩
  rcases hblk o hbf hid with ⟨hhx, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11c / 102.3 / 115.1: `contains (Target.player pid)` on `Game.legalTargetsForSlot`
is `false` whenever `pid` has matching player hexproof against opponent `caster`. -/
theorem legalTargetsForSlot_contains_player_false_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (slot : TargetSlot)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (priorTargetSlots : Array (Array Target) := #[])
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    (g.legalTargetsForSlot caster slot sourceId stackSelfId priorTargetSlots chosenXOverride).contains
      (Target.player pid) = false := by
  apply Bool.eq_false_iff.mpr
  intro hcont
  have hmem := (array_contains_target_iff_mem_hexproof _ _).mp hcont
  have hcan := mem_legalTargetsForSlot_player_implies_playerCanBeTargetedBy g caster slot
    sourceId stackSelfId priorTargetSlots chosenXOverride pid hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster pid sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

private theorem cands_of_slot_legal_hx (g : Game) (caster : PlayerId)
    (slot : TargetSlot) (sourceId stackSelfId : Option ObjectId)
    (priorSlots : Array (Array Target)) (chosenXOverride : Option Nat) :
    ∀ t ∈ (let raw := g.legalTargetsForSlot caster slot sourceId stackSelfId priorSlots chosenXOverride
           match slot.groupConstraint? with
           | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
           | none => raw),
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t ht
  cases hgc : slot.groupConstraint? with
  | none =>
    simp only [hgc] at ht
    exact legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorSlots
      chosenXOverride t ht
  | some gc =>
    simp only [hgc] at ht
    exact legalTargetsForSlot_legal_hx g caster slot sourceId stackSelfId priorSlots
      chosenXOverride t (Array.mem_filter.mp ht).1

private theorem list_forIn_opt_unit_preserves_hx {α β : Type} {P : β → Prop}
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
      | none => simp only [Id.run_pure] at hres; cases hres
      | some r =>
        cases r with
        | none => simp only [Id.run_pure] at hres; cases hres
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
      | none => exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hres

private theorem list_forIn_pushUniqueTarget_preserves_hx {α : Type} {P : Target → Prop}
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

private theorem list_forIn_nested_pushUniqueTarget_preserves_hx {α : Type} {P : Target → Prop}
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
      exact list_forIn_pushUniqueTarget_preserves_hx pushFn hpush (f x).toList id init hinit
        (fun t ht => hf x List.mem_cons_self t (Array.mem_toList_iff.mp ht))
    exact ih _ hinner (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem forIn_two_stage_pushUniqueTarget_preserves_hx {P : Target → Prop}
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
    exact list_forIn_nested_pushUniqueTarget_preserves_hx pushFn hpush _ f #[]
      (fun z hz => by simp at hz)
      (fun si _ t ht => hf si t ht)
  rw [← Array.forIn_toList] at hmem
  exact list_forIn_pushUniqueTarget_preserves_hx pushFn hpush ans.toList Prod.snd _ h1
    (fun p hp => hans p (Array.mem_toList_iff.mp hp)) y hmem

private theorem foldl_append_arrays_preserves_hx {α : Type} {P : α → Prop}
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

private theorem staticSlotCands_preserves_hx (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool) :
    ∀ (si : Nat), ∀ t ∈ (spec'.slots.map fun s =>
      if mentions s then #[]
      else
        let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
        match s.groupConstraint? with
        | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
        | none => raw)[si]?.getD #[],
      TargetLegalUnderHexproof g caster sourceId t := by
  intro si t ht
  cases hget : spec'.slots[si]? with
  | none => simp [Array.getElem?_map, hget] at ht
  | some s =>
    simp only [Array.getElem?_map, hget, Option.map_some, Option.getD_some] at ht
    split at ht
    · simp at ht
    · exact cands_of_slot_legal_hx g caster s sourceId stackSelfId #[] chosenXOverride t ht

private theorem candsForSlot_preserves_hx (g : Game) (caster : PlayerId)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat)
    (spec' : TargetSpec) (mentions : TargetSlot → Bool)
    (staticSlotCands : Array (Array Target))
    (hstat : ∀ (si : Nat), ∀ t ∈ staticSlotCands[si]?.getD #[],
      TargetLegalUnderHexproof g caster sourceId t) :
    ∀ (si : Nat) (prior : Array (Array Target)), ∀ t ∈ (match spec'.slots[si]? with
      | none => #[]
      | some s =>
        if !mentions s then staticSlotCands[si]?.getD #[]
        else
          let raw := g.legalTargetsForSlot caster s sourceId stackSelfId prior chosenXOverride
          match s.groupConstraint? with
          | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
          | none => raw),
      TargetLegalUnderHexproof g caster sourceId t := by
  intro si prior t ht
  cases hget : spec'.slots[si]? with
  | none => simp [hget] at ht
  | some s =>
    simp only [hget] at ht
    split at ht
    · exact hstat si t ht
    · exact cands_of_slot_legal_hx g caster s sourceId stackSelfId prior chosenXOverride t ht

private theorem legalTargetsForSpec_go_preserves_hx {P : Target → Prop}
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
            refine list_forIn_opt_unit_preserves_hx (P := fun a => ∀ p ∈ a, P p.2) _ _ ?_ b hloop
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

private theorem legalTargetsForSpec_legal_hx (g : Game) (caster : PlayerId) (spec : TargetSpec)
    (sourceId stackSelfId : Option ObjectId) (chosenXOverride : Option Nat) :
    ∀ t ∈ g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride,
      TargetLegalUnderHexproof g caster sourceId t := by
  intro t hmem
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
      have hraw := legalTargetsForSlot_legal_hx g caster s0 sourceId stackSelfId #[] chosenXOverride
      cases hgc : s0.groupConstraint? with
      | none =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw t hmem
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw t hmem
            · simp at hmem
          · split at hmem
            · exact hraw t hmem
            · simp at hmem
      | some gc =>
        simp only [hgc] at hmem
        split at hmem
        · split at hmem
          · exact hraw t (Array.mem_filter.mp hmem).1
          · simp at hmem
        · split at hmem
          · split at hmem
            · exact hraw t (Array.mem_filter.mp hmem).1
            · simp at hmem
          · split at hmem
            · exact hraw t (Array.mem_filter.mp hmem).1
            · simp at hmem
    | cons s1 tail =>
      rw [hlist] at hmem
      dsimp only at hmem
      split at hmem
      · split at hmem
        · rw [← Array.foldl_toList] at hmem
          exact foldl_append_arrays_preserves_hx
            (P := TargetLegalUnderHexproof g caster sourceId)
            (spec'.slots.map fun s =>
              let raw := g.legalTargetsForSlot caster s sourceId stackSelfId (chosenXOverride := chosenXOverride)
              match s.groupConstraint? with
              | some gc => raw.filter fun t => g.satisfiesGroupConstraint caster sourceId gc #[t]
              | none => raw).toList #[]
            (fun y hy => by simp at hy)
            (fun cs hcs => by
              have hcsArr := Array.mem_toList_iff.mp hcs
              rcases Array.mem_map.mp hcsArr with ⟨s, _, rfl⟩
              exact cands_of_slot_legal_hx g caster s sourceId stackSelfId #[] chosenXOverride)
            t hmem
        · simp at hmem
      · split at hmem
        · simp at hmem
        · next ans hgoRes =>
          have hans : ∀ p ∈ ans, TargetLegalUnderHexproof g caster sourceId p.2 :=
            legalTargetsForSpec_go_preserves_hx g caster sourceId spec' _ _ _ _ _ _
              (staticSlotCands_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _)
              (candsForSlot_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _ _
                (staticSlotCands_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _))
              _ 0 #[] none ans (fun p hp => by simp at hp) hgoRes
          exact forIn_two_stage_pushUniqueTarget_preserves_hx hmem
            (fun acc t' hacc ht' => pushUniqueTarget_preserves_hx hacc ht')
            (fun si t' ht' =>
              candsForSlot_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _ _
                (staticSlotCands_preserves_hx g caster sourceId stackSelfId chosenXOverride spec' _)
                si _ t' ht')
            hans

/-- CR 702.11b,d / 115.1 / 601.2c / 603.3d: For ANY `TargetSpec`, every `Target.permanent tid`
returned by `Game.legalTargetsForSpec` witnesses a battlefield permanent satisfying
`Game.canBeTargetedBy caster o sourceId = true`. -/
theorem mem_legalTargetsForSpec_permanent_implies_canBeTargetedBy (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hmem : Target.permanent tid ∈
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride) :
    ∃ o ∈ g.battlefield, o.id = tid ∧ g.canBeTargetedBy caster o sourceId = true :=
  (legalTargetsForSpec_legal_hx g caster spec sourceId stackSelfId chosenXOverride
    (Target.permanent tid) hmem).1 tid rfl

/-- CR 702.11c / 115.1 / 601.2c / 603.3d: For ANY `TargetSpec`, every `Target.player pid`
returned by `Game.legalTargetsForSpec` satisfies
`Game.playerCanBeTargetedBy caster pid sourceId = true`. -/
theorem mem_legalTargetsForSpec_player_implies_playerCanBeTargetedBy (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hmem : Target.player pid ∈
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride) :
    g.playerCanBeTargetedBy caster pid sourceId = true :=
  (legalTargetsForSpec_legal_hx g caster spec sourceId stackSelfId chosenXOverride
    (Target.player pid) hmem).2 pid rfl

/-- CR 702.11b,d / 102.3 / 115.1 / 601.2c / 603.3d: An opponent-blocked hexproof / `hexproof
from [quality]` permanent never belongs to `Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  intro hmem
  rcases mem_legalTargetsForSpec_permanent_implies_canBeTargetedBy g caster spec sourceId
      stackSelfId chosenXOverride tid hmem with ⟨o, hbf, hid, htgt⟩
  rcases hblk o hbf hid with ⟨hhx, hnc, hnt⟩
  rw [canBeTargetedBy_false_of_hasHexproofFrom_opponent g caster o sourceId hhx hnc hnt] at htgt
  exact Bool.noConfusion htgt

/-- CR 702.11b,d / 102.3 / 115.1 / 601.2c / 603.3d: Under `DistinctObjectIds g.objects`, a
battlefield permanent `o` with matching hexproof (unconditional or quality-filtered) never
appears as `Target.permanent o.id` in an opponent's `Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_permanent_of_distinctIds_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotCtrl : g.controlledBy o caster = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent o.id ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  apply not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent
  intro x hxbf hxid
  rw [battlefield_eq_of_distinctIds_hexproof hdist hbf hxbf hxid]
  exact ⟨hhx, hnotCtrl, hnotTeam⟩

/-- CR 702.11c / 102.3 / 115.1 / 601.2c / 603.3d: An opponent-blocked player with hexproof
never belongs to `Game.legalTargetsForSpec`. -/
theorem not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (spec : TargetSpec)
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (chosenXOverride : Option Nat := none)
    (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉
      g.legalTargetsForSpec caster spec sourceId stackSelfId chosenXOverride := by
  intro hmem
  have hcan := mem_legalTargetsForSpec_player_implies_playerCanBeTargetedBy g caster spec
    sourceId stackSelfId chosenXOverride pid hmem
  rw [playerCanBeTargetedBy_false_of_playerHasHexproof_opponent g caster pid sourceId
    hhx hne hnotTeam] at hcan
  exact Bool.noConfusion hcan

/-- CR 702.11b,d / 601.2c: An opponent's spell or effect cannot legally target a permanent
protected by hexproof / `hexproof from [quality]` in `Game.legalTargets`. -/
theorem not_mem_legalTargets_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (effect : Effect) (sourceId : Option ObjectId := none) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalTargets caster effect sourceId :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g caster
    effect.effectiveTargetSpec sourceId none none tid hblk

/-- CR 702.11c / 601.2c: An opponent's spell or effect cannot legally target a player with
hexproof in `Game.legalTargets`. -/
theorem not_mem_legalTargets_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (effect : Effect) (sourceId : Option ObjectId := none) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉ g.legalTargets caster effect sourceId :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g caster
    effect.effectiveTargetSpec sourceId none none pid hhx hne hnotTeam

/-- CR 702.11b,d / 303.4a: An opponent's Aura spell being cast cannot legally target a
permanent protected by hexproof / `hexproof from [quality]` (`Game.legalAuraTargets`). -/
theorem not_mem_legalAuraTargets_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (aura : CardDef) (sourceId : Option ObjectId := none)
    (tcs : Array TextChange := #[]) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalAuraTargets caster aura sourceId tcs :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g caster
    (auraTargetSpec aura tcs) sourceId none none tid hblk

/-- CR 702.11b,d / 303.4a: An opponent's Aura object being cast cannot legally target a
permanent protected by hexproof / `hexproof from [quality]` (`Game.legalAuraTargetsOf`). -/
theorem not_mem_legalAuraTargetsOf_permanent_of_hasHexproofFrom_opponent (g : Game)
    (caster : PlayerId) (obj : GameObject) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? (some obj.id)) = true ∧
      g.controlledBy o caster = false ∧
      (g.controllerOf o).any (g.areTeammates · caster) = false) :
    Target.permanent tid ∉ g.legalAuraTargetsOf caster obj :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g caster
    (g.auraTargetSpecOf obj) (some obj.id) none none tid hblk

/-- CR 702.11c / 303.4a: An opponent's Aura spell being cast (e.g. a Curse with `"Enchant
player"`) cannot legally target a player with hexproof (`Game.legalAuraTargets`). -/
theorem not_mem_legalAuraTargets_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (aura : CardDef) (sourceId : Option ObjectId := none)
    (tcs : Array TextChange := #[]) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉ g.legalAuraTargets caster aura sourceId tcs :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g caster
    (auraTargetSpec aura tcs) sourceId none none pid hhx hne hnotTeam

/-- CR 702.11c / 303.4a: An opponent's Aura object being cast (e.g. a Curse with `"Enchant
player"`) cannot legally target a player with hexproof (`Game.legalAuraTargetsOf`). -/
theorem not_mem_legalAuraTargetsOf_player_of_playerHasHexproof_opponent (g : Game)
    (caster : PlayerId) (obj : GameObject) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? (some obj.id)) = true)
    (hne : caster ≠ pid)
    (hnotTeam : g.areTeammates caster pid = false) :
    Target.player pid ∉ g.legalAuraTargetsOf caster obj :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g caster
    (g.auraTargetSpecOf obj) (some obj.id) none none pid hhx hne hnotTeam

/-- CR 702.11b,d / 603.3d: An opponent's triggered ability cannot legally target a permanent
protected by hexproof / `hexproof from [quality]` (`Game.legalTriggerTargets`). -/
theorem not_mem_legalTriggerTargets_permanent_of_hasHexproofFrom_opponent (g : Game)
    (p : PlayerId) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) (tid : ObjectId)
    (hblk : ∀ o ∈ g.battlefield, o.id = tid →
      g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
      g.controlledBy o p = false ∧
      (g.controllerOf o).any (g.areTeammates · p) = false) :
    Target.permanent tid ∉ g.legalTriggerTargets p ab sourceId stackSelfId :=
  not_mem_legalTargetsForSpec_permanent_of_hasHexproofFrom_opponent g p ab.targetSpec
    sourceId stackSelfId none tid hblk

/-- CR 702.11c / 603.3d: An opponent's triggered ability cannot legally target a player with
hexproof (`Game.legalTriggerTargets`). -/
theorem not_mem_legalTriggerTargets_player_of_playerHasHexproof_opponent (g : Game)
    (p : PlayerId) (ab : TriggeredAbility) (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : p ≠ pid)
    (hnotTeam : g.areTeammates p pid = false) :
    Target.player pid ∉ g.legalTriggerTargets p ab sourceId stackSelfId :=
  not_mem_legalTargetsForSpec_player_of_playerHasHexproof_opponent g p ab.targetSpec
    sourceId stackSelfId none pid hhx hne hnotTeam

private theorem filterMap_mapIdx_eq_empty_of_all_none_hx {α β : Type} (xs : Array α)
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

/-- CR 702.11b–d / 608.2b: If a spell or ability has a non-empty `TargetSpec` and a non-empty
list of announced `targets`, and every announced target is either an opponent-blocked hexproof /
`hexproof from [quality]` permanent or an opponent-blocked hexproof player, then every announced
target is illegal (`Game.targetsAllIllegalForSpec ... = true`, causing CR 608.2b fizzling
regardless of group constraints or skipped optional slots). -/
theorem targetsAllIllegalForSpec_of_all_hexproof_targets (g : Game) (controller : PlayerId)
    (spec : TargetSpec) (targets : Array Target)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets,
      (∃ tid, t = Target.permanent tid ∧
        ∀ o ∈ g.battlefield, o.id = tid →
          g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
          g.controlledBy o controller = false ∧
          (g.controllerOf o).any (g.areTeammates · controller) = false) ∨
      (∃ pid, t = Target.player pid ∧
        g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true ∧
        controller ≠ pid ∧
        g.areTeammates controller pid = false)) :
    g.targetsAllIllegalForSpec controller spec targets skippedOptionalSlots sourceId stackSelfId =
      true := by
  have hslotFalse : ∀ (slot : TargetSlot) (announced : Array (Array Target)) (t : Target),
      ((∃ tid, t = Target.permanent tid ∧
          ∀ o ∈ g.battlefield, o.id = tid →
            g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
            g.controlledBy o controller = false ∧
            (g.controllerOf o).any (g.areTeammates · controller) = false) ∨
        (∃ pid, t = Target.player pid ∧
          g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true ∧
          controller ≠ pid ∧
          g.areTeammates controller pid = false)) →
      (g.legalTargetsForSlot controller slot sourceId stackSelfId announced).contains t = false := by
    intro slot announced t ht
    rcases ht with ⟨tid, rfl, hblk⟩ | ⟨pid, rfl, hhx, hne, hnt⟩
    · exact legalTargetsForSlot_contains_permanent_false_of_hasHexproofFrom_opponent g controller
        slot sourceId stackSelfId announced none tid hblk
    · exact legalTargetsForSlot_contains_player_false_of_playerHasHexproof_opponent g controller
        slot sourceId stackSelfId announced none pid hhx hne hnt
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
    apply filterMap_mapIdx_eq_empty_of_all_none_hx
    intro i hi
    have hti := hall targets[i] (Array.getElem_mem hi)
    dsimp only
    let pos := (activeTargetPosIndices spec targets skippedOptionalSlots)[i]?.getD i
    let announcedSlots :=
      targetSlotsForPosIndices spec (activeTargetPosIndices spec targets skippedOptionalSlots) targets
    have hnot1 := hslotFalse (spec.slotAtPos pos) announcedSlots targets[i] hti
    change (if (g.legalTargetsForSlot controller (spec.slotAtPos pos) sourceId stackSelfId
        announcedSlots).contains targets[i] then some (pos, targets[i])
      else if skippedOptionalSlots.isEmpty && spec.isMultiSlot && (spec.slotAtPos pos).allowsZero &&
          (announcedSlots[spec.slotIndexOfPos pos + 1]?.getD #[]).isEmpty then
        let nextSi := spec.slotIndexOfPos pos + 1
        match spec.slots[nextSi]? with
        | some nextSlot =>
          let nextLegal := g.legalTargetsForSlot controller nextSlot sourceId stackSelfId announcedSlots
          if nextLegal.contains targets[i] then some ((spec.posRangeOfSlot nextSi).1, targets[i])
          else none
        | none => none
      else none) = none
    simp only [hnot1, Bool.false_eq_true, ↓reduceIte]
    split
    · cases hns : spec.slots[spec.slotIndexOfPos pos + 1]? with
      | none => rfl
      | some nextSlot =>
        dsimp only
        have hnot2 := hslotFalse nextSlot announcedSlots targets[i] hti
        simp only [hnot2, Bool.false_eq_true, ↓reduceIte]
    · rfl
  exact ite_eq_left_iff.mpr (fun h => absurd hemp h)

/-- CR 702.11b,d / 608.2b: Under `DistinctObjectIds g.objects`, if an opponent's spell or
ability has a single announced target `Target.permanent o.id` for a permanent `o` that has
gained matching hexproof before resolution, `Game.targetsAllIllegalForSpec` returns `true`
(causing CR 608.2b fizzling). -/
theorem targetsAllIllegalForSpec_singleton_permanent_of_distinctIds_hasHexproofFrom_opponent
    (g : Game) (controller : PlayerId) (spec : TargetSpec)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false)
    (hdist : DistinctObjectIds g.objects) (o : GameObject)
    (hbf : o ∈ g.battlefield)
    (hhx : g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true)
    (hnotCtrl : g.controlledBy o controller = false)
    (hnotTeam : (g.controllerOf o).any (g.areTeammates · controller) = false) :
    g.targetsAllIllegalForSpec controller spec #[Target.permanent o.id]
      skippedOptionalSlots sourceId stackSelfId = true := by
  apply targetsAllIllegalForSpec_of_all_hexproof_targets g controller spec #[Target.permanent o.id]
    skippedOptionalSlots sourceId stackSelfId hspec rfl
  intro t ht
  rw [← Array.mem_toList_iff] at ht
  simp only [List.mem_singleton] at ht
  left
  refine ⟨o.id, ht, fun x hxbf hxid => ?_⟩
  rw [battlefield_eq_of_distinctIds_hexproof hdist hbf hxbf hxid]
  exact ⟨hhx, hnotCtrl, hnotTeam⟩

/-- CR 702.11c / 608.2b: If an opponent's spell or ability has a single announced target
`Target.player pid` for a player `pid` who gained hexproof before resolution,
`Game.targetsAllIllegalForSpec` returns `true` (causing CR 608.2b fizzling). -/
theorem targetsAllIllegalForSpec_singleton_player_of_playerHasHexproof_opponent
    (g : Game) (controller : PlayerId) (spec : TargetSpec)
    (skippedOptionalSlots : Array Nat := #[])
    (sourceId : Option ObjectId := none)
    (stackSelfId : Option ObjectId := none)
    (hspec : spec.isEmpty = false) (pid : PlayerId)
    (hhx : g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true)
    (hne : controller ≠ pid)
    (hnotTeam : g.areTeammates controller pid = false) :
    g.targetsAllIllegalForSpec controller spec #[Target.player pid]
      skippedOptionalSlots sourceId stackSelfId = true := by
  apply targetsAllIllegalForSpec_of_all_hexproof_targets g controller spec #[Target.player pid]
    skippedOptionalSlots sourceId stackSelfId hspec rfl
  intro t ht
  rw [← Array.mem_toList_iff] at ht
  simp only [List.mem_singleton] at ht
  right
  exact ⟨pid, ht, hhx, hne, hnotTeam⟩

/-- CR 702.11b–d / 608.2b: A targeted resolving effect (`effect.requiresTarget = true`,
non-empty `effectiveTargetSpec`) with non-empty `targets` all pointing to opponent-blocked
hexproof permanents or players has all targets illegal (`Game.sequenceAllTargetsIllegal ... =
true`). -/
theorem sequenceAllTargetsIllegal_of_all_hexproof_targets (g : Game) (controller : PlayerId)
    (effect : Effect) (targets : Array Target) (sourceId : Option ObjectId := none)
    (hreq : effect.requiresTarget = true)
    (hspec : effect.effectiveTargetSpec.isEmpty = false)
    (htgts : targets.isEmpty = false)
    (hall : ∀ t ∈ targets,
      (∃ tid, t = Target.permanent tid ∧
        ∀ o ∈ g.battlefield, o.id = tid →
          g.hasHexproofFrom o (g.targetingSourceObject? sourceId) = true ∧
          g.controlledBy o controller = false ∧
          (g.controllerOf o).any (g.areTeammates · controller) = false) ∨
      (∃ pid, t = Target.player pid ∧
        g.playerHasHexproof pid (g.targetingSourceObject? sourceId) = true ∧
        controller ≠ pid ∧
        g.areTeammates controller pid = false)) :
    g.sequenceAllTargetsIllegal controller effect targets sourceId = true := by
  unfold sequenceAllTargetsIllegal
  have hallIll := targetsAllIllegalForSpec_of_all_hexproof_targets g controller
    effect.effectiveTargetSpec targets g.resolvingSkippedSlots sourceId
    (g.resolvingAbility.orElse (fun _ => g.resolvingSpell)) hspec htgts hall
  simp only [hreq, htgts, hallIll, Bool.and_false, Bool.not_false, Bool.true_and, Bool.or_true]

/-! ### 8. CR 113.6 / 115.10a / 301.5c / 303.4f / 702.11b — Off-Battlefield & Non-Targeted Scope -/

/-- CR 113.6 / 702.11b: Permanent hexproof functions only on the battlefield; a discardable
card in a player's graveyard matching `pred` remains a legal `Target.card` target in
`Game.legalGraveyardCardTargets` even if it has printed or evaluated hexproof. -/
theorem mem_legalGraveyardCardTargets_of_hexproof (g : Game) (p : PlayerId) (pl : Player)
    (pred : GameObject → Bool) (id : ObjectId) (o : GameObject)
    (hpl : g.findPlayer? p = some pl)
    (hgy : id ∈ pl.graveyard)
    (hfind : g.findObject? id = some o)
    (hdisc : isDiscardableCard o = true)
    (hpred : pred o = true)
    (_hhx : KeywordAbility.hasHexproof o.printed.keywords = true ∨ g.hasHexproof o = true) :
    Target.card o.id ∈ g.legalGraveyardCardTargets p pred := by
  unfold legalGraveyardCardTargets
  simp only [hpl, Option.map_some, Option.getD_some]
  apply Array.mem_filterMap.mpr
  refine ⟨id, hgy, ?_⟩
  simp [hfind, hdisc, hpred]

/-- CR 113.6 / 702.11b: Permanent hexproof functions only on the battlefield; a spell on the
stack matching `pred` (and distinct from `selfId`) remains a legal `Target.card` target in
`Game.legalStackSpellTargets` even if it has printed or evaluated hexproof. -/
theorem mem_legalStackSpellTargets_of_hexproof (g : Game) (pred : GameObject → Bool)
    (excludeId : Option ObjectId := none) (e : StackEntry) (o : GameObject)
    (hstk : e ∈ g.stack)
    (hfind : g.findObject? e.objectId = some o)
    (hnoAb : o.abilityEffect.isNone = true)
    (hnoTr : o.triggeredAbility.isNone = true)
    (hself : (some o.id != excludeId.orElse (fun _ => g.proposedSpell.map (·.spellId))) = true)
    (hpred : pred o = true)
    (_hhx : KeywordAbility.hasHexproof o.printed.keywords = true ∨ g.hasHexproof o = true) :
    Target.card o.id ∈ g.legalStackSpellTargets pred excludeId := by
  unfold legalStackSpellTargets stackSpells
  apply Array.mem_map.mpr
  refine ⟨o, ?_, rfl⟩
  apply Array.mem_filterMap.mpr
  refine ⟨e, hstk, ?_⟩
  simp only [hfind, hnoAb, hnoTr, hself, hpred, Bool.and_self, ↓reduceIte]

/-- CR 115.10a / 303.4f / 702.11b: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for a default `"Enchant creature"` Aura with `effectiveEnchantRestriction? = none`) does not
check hexproof; an Aura put onto the battlefield without being cast may attach to an opponent's
hexproof creature that is on the battlefield and lacks protection from the Aura. -/
theorem auraObjCanEnchant_default_of_hexproof (g : Game) (host auraObj : GameObject)
    (hnoRes : g.effectiveEnchantRestriction? auraObj = none)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hcr : g.isCreature host = true)
    (_hhx : g.hasHexproofFrom host (some auraObj) = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp [hnoRes, hbf, hnoProt, hcr]

/-- CR 115.10a / 303.4f / 702.11b: Non-targeted Aura attachment legality (`Game.auraObjCanEnchant`
for an Aura with an explicit `.object zs pred` enchant restriction targeting the battlefield)
does not check hexproof; a hexproof battlefield permanent matching `pred` and lacking
protection from the Aura can be enchanted without targeting (e.g., when an Aura enters the
battlefield without being cast). -/
theorem auraObjCanEnchant_object_of_hexproof (g : Game) (host auraObj : GameObject)
    (slot : TargetSlot) (zs : ZoneSetSpec) (pred : ObjectPred)
    (hres : g.effectiveEnchantRestriction? auraObj = some slot)
    (hdom : slot.domain = .object zs pred)
    (hzone : zs.zones.isEmpty = true ∨ zs.zones.contains .battlefield = true)
    (hbf : host.isOnBattlefield = true)
    (hnoProt : g.protectedFromAura host auraObj = false)
    (hpred : g.evalStaticPredFull auraObj (g.you auraObj) host pred = true)
    (_hhx : g.hasHexproofFrom host (some auraObj) = true) :
    g.auraObjCanEnchant host auraObj = true := by
  unfold auraObjCanEnchant
  simp only [hres, hdom, hbf, hnoProt, hpred, Bool.not_true, Bool.not_false, Bool.false_or,
    Bool.and_true]
  rcases hzone with hemp | hcont
  · simp [hemp]
  · simp [hcont]

/-- CR 115.10a / 303.4f / 702.11b: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle Aura to a hexproof battlefield permanent whenever
`Game.auraObjCanEnchant host auraObj = true`. -/
theorem canAttachSourceTo_aura_of_hexproof (g : Game) (auraObj host : GameObject)
    (hauraBf : auraObj.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (auraObj.id != host.id) = true)
    (hnotCr : g.isCreature auraObj = false)
    (hnotBat : g.isBattle auraObj = false)
    (haura : g.isAura auraObj = true)
    (hcan : g.auraObjCanEnchant host auraObj = true)
    (_hhx : g.hasHexproofFrom host (some auraObj) = true) :
    g.canAttachSourceTo auraObj host = true := by
  unfold canAttachSourceTo
  simp [hauraBf, hhostBf, hne, hnotCr, hnotBat, haura, hcan]

/-- CR 115.10a / 301.5c / 702.11b: Non-targeted Equipment attachment legality
(`Game.canAttachEquipmentTo`, e.g., an effect attaching an Equipment without targeting) does
not check hexproof, unlike Protection (CR 702.16d). -/
theorem canAttachEquipmentTo_of_hexproof (g : Game) (eq host : GameObject)
    (heqBf : eq.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (eq.id != host.id) = true)
    (heq : g.isEquipment eq = true)
    (hcr : g.isCreature host = true)
    (hnotCr : g.isCreature eq = false)
    (hnotBat : g.isBattle eq = false)
    (hnoProt : g.protectedFrom host eq = false)
    (_hhx : g.hasHexproofFrom host (some eq) = true) :
    g.canAttachEquipmentTo eq host = true := by
  unfold canAttachEquipmentTo
  simp [heqBf, hhostBf, hne, heq, hcr, hnotCr, hnotBat, hnoProt]

/-- CR 115.10a / 301.5c / 702.11b: Non-targeted attachment via `Game.canAttachSourceTo`
permits attaching a non-creature, non-battle, non-Aura Equipment to a hexproof creature
without protection from it. -/
theorem canAttachSourceTo_equipment_of_hexproof (g : Game) (eq host : GameObject)
    (heqBf : eq.isOnBattlefield = true)
    (hhostBf : host.isOnBattlefield = true)
    (hne : (eq.id != host.id) = true)
    (hnotCr : g.isCreature eq = false)
    (hnotBat : g.isBattle eq = false)
    (hnotAura : g.isAura eq = false)
    (heq : g.isEquipment eq = true)
    (hcr : g.isCreature host = true)
    (hnoProt : g.protectedFrom host eq = false)
    (_hhx : g.hasHexproofFrom host (some eq) = true) :
    g.canAttachSourceTo eq host = true := by
  unfold canAttachSourceTo
  simp [heqBf, hhostBf, hne, hnotCr, hnotBat, hnotAura, heq, hcr, hnoProt]

end Game
end Mtg.Engine
