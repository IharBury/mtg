import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.11 Hexproof AST, Counter, Layer-6 & Snapshot Proofs (`Mtg.Engine.Proofs.RulesHexproofLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
subrules of **CR 702.11 (Hexproof)** (`Game/Layers/Snapshot.lean` +
`Proofs/LayersLayer6Agreement.lean`, completely off `Mtg.Engine.Game` and `Mtg.Engine.CardPrint`):

- **CR 702.11a / 702.11d / 702.11e (third sentence)** (AST, canonical Oracle names, tag matching
  for bare and quality-filtered hexproof, empty `KeywordAbility.expand`, zero expanded triggers,
  Layer-3 text-change behavior, and LKI `EventObject.hasHexproof` / `EventObject.toCardDef`)
- **CR 702.11h** (redundancy of multiple instances, `KeywordAbility.countHexproof ≤ 1`
  preservation, variant deduplication, and `currentKeywords_hexproof_count_le_one` /
  `currentKeywords_hexproof_count`)
- **CR 122.1b** (hexproof keyword counters and single-instance deduplication)
- **CR 101.2 / 113.6 / 113.7a / 122.1b / 305.7 / 613.1a,c,f / 702.11e,h / 702.178b / 708.2a**
  (battlefield-only zone scope, `resolveProtectionKeywords`, `baseKeywordsWithCounters`,
  `hasHexproof_lkiSnapshot`, `mkLayer6InitState`, `applyLayer6Removal` including CR 702.11e
  first-sentence removal of all hexproof variants and preservation of unrelated variants,
  `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6`,
  and `Game.snapshot` agreement on hexproof).

Re-exported by `Mtg.Engine.Proofs.RulesHexproof`, which adds permanent/player targeting, target
collection, CR 608.2b fizzling, and non-targeted attachment independence theorems.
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
  | fromStep v | anyFromStep v =>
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
  | allColors => rfl
  | activatedOrTriggeredAbilities => rfl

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
    k.grantedKeyword? = some Keyword.hexproof ↔ k = .hexproof :=
  CounterKind.grantedKeyword?_eq_some_iff_of k .hexproof Keyword.hexproof rfl rfl

/-- CR 122.1b: `(.hexproof, Keyword.hexproof)` is present in `CounterKind.keywordCounters`. -/
theorem hexproof_mem_keywordCounters :
    (CounterKind.hexproof, Keyword.hexproof) ∈ CounterKind.keywordCounters :=
  CounterKind.mem_keywordCounters_of_granted .hexproof Keyword.hexproof rfl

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
      cases k <;> cases hmap <;> simp [Keyword.hexproof]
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
      | protection pq => cases pq <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | outlast _ => exact Bool.noConfusion hmatch
      | reinforce _ _ => exact Bool.noConfusion hmatch
      | transfigure _ => exact Bool.noConfusion hmatch
      | transmute _ => exact Bool.noConfusion hmatch
      | scavenge _ => exact Bool.noConfusion hmatch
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
  unfold mkLayer6InitState
  simp only [↓reduceIte]
  split <;> simp [KeywordAbility.hasHexproof]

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
  · dsimp only
    split <;> (simp only [KeywordAbility.countHexproof]; exact Nat.zero_le _)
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
  extract_lets forbidden st'
  have hst' : KeywordAbility.countHexproof st'.kw ≤ KeywordAbility.countHexproof st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countHexproof_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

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
      have hkwEq : ∀ (c : Bool) (s : Layer6State) (f : Array (StaticAbility × (Nat × Nat))),
          (if c then { s with staticsWithTs := f } else s).kw = s.kw := by
        intro c s f
        cases c <;> rfl
      apply runLayer6Entries_countHexproof_le_one
      · intro s
        exact finalizeLayer6State_countHexproof_le g mode _ o _ _ _ _ s
      · rw [hkwEq]
        exact Nat.le_trans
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

end Game
end Mtg.Engine
