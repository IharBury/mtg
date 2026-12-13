import Mtg.Engine.Deck
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersLayer6Agreement
import Mtg.Engine.Proofs.Primitives

/-!
# CR 702.114 Devoid Rule Proofs (`Mtg.Engine.Proofs.RulesDevoid`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.114
(Devoid)** (which consists solely of **CR 702.114a**) and its interactions with
CR 101.2, CR 105.2, CR 105.2c, CR 113.6a, CR 113.7a, CR 122.1b, CR 202.2,
CR 305.7, CR 604.3, CR 612.2 / 613.1c, CR 613.1a/e/f, CR 613.3, CR 702.178b,
CR 708.2a, CR 709.4, and CR 903.4:

- **CR 702.114a / 604.3 / 612.2 / 613.1c** (characteristic-defining ability AST,
  canonical Oracle name, `MechanicKeyword.ofName?` / `SimpleKeyword.ofName?` /
  `KeywordAbility.ofSimpleName?`, tag matching, `KeywordAbility.expand
  Keyword.devoid` expanding exclusively to the
  `.characteristicDefining (.setColors ColorSet.empty)` CDA static ability with
  zero triggered/activated/special/spell/cost components, Layer-3 text-change
  invariance of `Keyword.devoid`, `ColorSet.empty`,
  `CdaSpec.setColors ColorSet.empty`, and keyword arrays, and LKI
  `EventObject.hasSimpleKeyword ... (.mechanic .devoid)` / `EventObject.toCardDef`
  color- and keyword-preservation consistency — including non-empty post-CDA
  CR 613.3 snapshot colors alongside `Keyword.devoid`)
- **Engine non-cumulative keyword deduplication** (`MechanicKeyword.isCumulative
  = false`, `SimpleKeyword.isCumulative = false`, `KeywordAbility.isCumulative =
  false`, `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... (.mechanic .devoid) ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_devoid_count_le_one` / `currentKeywords_devoid_count`
  whenever the base card or LKI snapshot has at most one printed devoid
  instance; note that CR 702.114 consists solely of CR 702.114a with no separate
  redundancy subrule—these lemmas formalize the engine's non-cumulative
  keyword-list deduplication under `MechanicKeyword.isCumulative`'s default
  `false` arm)
- **CR 122.1b** (absence of devoid keyword counters:
  `CounterKind.grantedKeyword?_ne_devoid`,
  `keywordCounterAbilities_hasDevoid_false`, and
  `keywordCounterAbilities_devoid_count_zero`)
- **CR 702.114a / 604.3 / 113.6a / 113.7a / 101.2 / 305.7 / 613.1a,c,f /
  702.178b / 708.2a** (all-zone function scope `keywordFunctionsInZone zk
  Keyword.devoid = true` for every `zk : ZoneKind`, zero expanded triggers,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down objects, and face-up objects,
  `hasSimpleKeyword_devoid_lkiSnapshot`, `mkLayer6InitState` masked/face-up/count
  bounds, `applyLayer6Removal` — removal by `.all` and `.loseKeywords`
  containing `Keyword.devoid`, preservation under `.loseIndestructible` and
  `.loseKeywords` omitting `Keyword.devoid`, and count monotonicity —
  `applyLayer6Entry`, `finalizeLayer6State`, `evalLayer6Loop` /
  `runLayer6Entries` / `evalLayer6Aux`, `evalLayer6Fast` vs. `evalLayer6`
  agreement, and `Game.snapshot` agreement on both `EventObject.colors` and
  `EventObject.hasSimpleKeyword (.mechanic .devoid)`)
- **CR 702.114a / 604.3 / 105.2c / 202.2 / 709.4 / 903.4** (outside-the-game
  `CardDef.colors` proving that single-faced cards with devoid are colorless
  regardless of mana cost or color indicator, split-card per-half devoid
  semantics in `CardDef.colors`, and Commander color identity independence
  proving that `Keyword.devoid` adds no colors to `keywordColors` and leaves
  `CardDef.faceColorIdentity`, `CardDef.colorIdentity`, `faceFullColorIdentity`,
  and `cardFullColorIdentity` unchanged)
- **CR 702.114a / 604.3 / 113.6a / 113.7a / 608.2h / 613.1e / 613.3 / 708.2a**
  (Layer-5 base color evaluation `Game.baseColorsL5` across every zone — `.hand`,
  `.library`, `.graveyard`, `.stack`, `.battlefield`, `.exile`, `.command`,
  `.ante`, and `.outside` — for LKI snapshots including `lkiEventObjectAsGameObject`
  preserving frozen non-empty CR 613.3 colors alongside `Keyword.devoid`,
  face-down masked objects, face-up devoid objects with no overriding color CDA,
  and objects carrying the expanded `.characteristicDefining (.setColors ColorSet.empty)`
  CDA static ability)
- **CR 702.114a / 604.3 / 105.2c / 113.7a / 608.2h / 613.1e,f / 613.3** (full
  Layer-5 evaluation `Game.colors` and `Game.isColorlessNonland` across all zones
  when no Layer-5 color-changing effect applies; LKI snapshot color preservation
  for `isLkiSnapshot` and `lkiEventObjectAsGameObject` including painted devoid
  snapshots whose frozen color is non-empty while `Keyword.devoid` remains
  present; CR 613.1e vs. CR 613.1f independence proving that appending a Layer-6
  ability-removal continuous effect such as `AbilityRemoval.all` or
  `AbilityRemoval.loseKeywords #[Keyword.devoid]` to `g.activeEffects` leaves
  `g.baseColorsL5 o`, `g.colors o`, and colorlessness unchanged even though
  Layer 6 removes `Keyword.devoid`; and CR 613.3 post-CDA Layer-5 overrides via
  `ColorSetMod.apply` showing that later Layer-5 effects adding or setting colors
  make a devoid object colored rather than colorless, while color-removing effects
  leave `ColorSet.empty` unchanged).

Scope notes:
- **CR 305.7 (`strippedRulesTextByBasicLandSet`)**: In `Game.baseColorsL5`
  (`Layers/Layer4.lean`), explicit `.characteristicDefining (.setColors cs)`
  static abilities are skipped when
  `o.isOnBattlefield && (g.evalLayer4Full o).strippedRulesTextByBasicLandSet`,
  whereas the fallback `bc.colors` still inspects `KeywordAbility.hasDevoid
  bc.keywords` (so printed `Keyword.devoid` stays colorless in `baseColorsL5`
  even when CR 305.7 strips printed rules text in Layer 4, whereas an explicit
  `.characteristicDefining (.setColors ColorSet.empty)` static ability without
  `Keyword.devoid` is skipped when `strippedByL4 = true`).
- **Outside-the-game `Deck.cardMatchesDeckPred`**: `CardDef.colors`,
  `Game.baseColorsL5`, and `Game.colors` (including `Zone.outside` and every
  other non-battlefield zone) directly model CR 702.114a's `"even outside the
  game"` clause; `Deck.cardMatchesDeckPred` in `Deck.lean` (used for Commander
  `RulebreakerSpec` predicates) has no color-predicate branch (`| _ => false`)
  and does not inspect `c.colors`.
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for `Keyword.devoid` -/

private theorem mechanicKeyword_beq_devoid_iff (mk : MechanicKeyword) :
    (mk == MechanicKeyword.devoid) = true ↔ mk = .devoid := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem devoid_beq_mechanicKeyword_iff (mk : MechanicKeyword) :
    (MechanicKeyword.devoid == mk) = true ↔ mk = .devoid := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem simpleKeyword_beq_devoid_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .devoid) = true ↔ sk = .mechanic .devoid := by
  cases sk with
  | mechanic mk =>
    change (mk == MechanicKeyword.devoid) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .devoid
    rw [mechanicKeyword_beq_devoid_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem devoid_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.mechanic .devoid == sk) = true ↔ sk = .mechanic .devoid := by
  cases sk with
  | mechanic mk =>
    change (MechanicKeyword.devoid == mk) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .devoid
    rw [devoid_beq_mechanicKeyword_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_devoid_iff (k : KeywordAbility) :
    (k == Keyword.devoid) = true ↔ k = Keyword.devoid := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .devoid) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .devoid)
    rw [simpleKeyword_beq_devoid_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem devoid_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.devoid == k) = true ↔ k = Keyword.devoid := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.mechanic .devoid == sk) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .devoid)
    rw [devoid_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_devoid_symm (k : KeywordAbility) :
    (Keyword.devoid == k) = (k == Keyword.devoid) :=
  Bool.eq_iff_iff.mpr ((devoid_beq_keyword_iff k).trans (keyword_beq_devoid_iff k).symm)

private theorem list_countDevoid_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.devoid then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.devoid then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.devoid) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_devoid_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) (.mechanic .devoid) =
      KeywordAbility.countSimple ks (.mechanic .devoid) +
        if (k == Keyword.devoid) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.devoid) = true
  · simp [Keyword.devoid] at hk ⊢
    simp [hk]
  · simp [Keyword.devoid] at hk ⊢
    simp [hk]

private theorem hasDevoid_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasDevoid ks = ks.toList.any (· == Keyword.devoid) := by
  unfold KeywordAbility.hasDevoid KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.devoid == x) =
      (fun x : KeywordAbility => x == Keyword.devoid) := by
    funext x
    exact keyword_beq_devoid_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem hasDevoid_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDevoid (a.push k) =
      (KeywordAbility.hasDevoid a || (k == Keyword.devoid)) := by
  rw [hasDevoid_eq_any_list, hasDevoid_eq_any_list, Array.toList_push,
    List.any_append, List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countDevoid_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.devoid) = false) :
    xs.foldl (fun n k => if k == Keyword.devoid then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_devoid_eq_zero_of_not_hasDevoid {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDevoid ks = false) :
    KeywordAbility.countSimple ks (.mechanic .devoid) = 0 := by
  rw [hasDevoid_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDevoid_eq_zero_of_any_false h

private theorem list_countDevoid_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.devoid) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.devoid then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.devoid) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDevoid_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.devoid) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_devoid_pos_of_hasDevoid {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDevoid ks = true) :
    0 < KeywordAbility.countSimple ks (.mechanic .devoid) := by
  rw [hasDevoid_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countDevoid_pos_of_any_true h

private theorem list_filter_countDevoid_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.devoid then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.devoid then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.devoid) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDevoid_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.devoid) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countDevoid_foldl (rest.filter p) 1,
          list_countDevoid_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_devoid_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) (.mechanic .devoid) ≤
      KeywordAbility.countSimple ks (.mechanic .devoid) := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countDevoid_le ks.toList p

private theorem trimAscii_copy_eq_self_of_no_ws_devoid (s : String)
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

private theorem colorSet_union_empty_right (s : ColorSet) :
    s.union ColorSet.empty = s := by
  cases s
  simp [ColorSet.union, ColorSet.empty]

private theorem colorSet_union_empty_left (s : ColorSet) :
    ColorSet.empty.union s = s := by
  cases s
  simp [ColorSet.union, ColorSet.empty]

private theorem colorSet_diff_empty_left (s : ColorSet) :
    ColorSet.empty.diff s = ColorSet.empty := by
  cases s
  rfl

private theorem colorSet_diff_empty_right (s : ColorSet) :
    s.diff ColorSet.empty = s := by
  cases s
  simp [ColorSet.diff, ColorSet.empty]

private theorem colorSet_empty_contains_false (c : Color) :
    ColorSet.empty.contains c = false := by
  cases c <;> rfl

/-! ### 1. CR 702.114a / 604.3 / 612.2 / 613.1c — AST, Canonical Name, Tag Matching, CDA Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.114a: Canonical Oracle text name of `MechanicKeyword.devoid`. -/
theorem devoid_oracleName :
    MechanicKeyword.devoid.oracleName = "devoid" := rfl

/-- CR 702.114a: `MechanicKeyword.devoid` belongs to `MechanicKeyword.all`. -/
theorem devoid_mem_all : MechanicKeyword.devoid ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.114a: `MechanicKeyword.ofName?` parses `"devoid"` to `some .devoid`. -/
theorem devoid_ofName? :
    MechanicKeyword.ofName? "devoid" = some .devoid := rfl

/-- Engine non-cumulative keyword deduplication: `MechanicKeyword.devoid.isCumulative = false`. -/
theorem devoid_not_cumulative :
    MechanicKeyword.devoid.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.114a: Canonical Oracle text name of `SimpleKeyword.mechanic .devoid`. -/
theorem devoid_oracleName :
    (SimpleKeyword.mechanic .devoid).oracleName = "devoid" := rfl

/-- CR 702.114a: `SimpleKeyword.mechanic .devoid` belongs to `SimpleKeyword.all`. -/
theorem devoid_mem_all : SimpleKeyword.mechanic .devoid ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.114a: `SimpleKeyword.ofName?` parses `"devoid"` to `some (.mechanic .devoid)`. -/
theorem devoid_ofName? :
    SimpleKeyword.ofName? "devoid" = some (.mechanic .devoid) := by
  unfold SimpleKeyword.ofName?
  have htr : "devoid".trimAscii.copy = "devoid" :=
    trimAscii_copy_eq_self_of_no_ws_devoid "devoid" (by decide)
  have hlow : "devoid".map Char.toLower = "devoid" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.114a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Devoid"` to
`some (.mechanic .devoid)`. -/
theorem devoid_ofName?_title :
    SimpleKeyword.ofName? "Devoid" = some (.mechanic .devoid) := by
  unfold SimpleKeyword.ofName?
  have htr : "Devoid".trimAscii.copy = "Devoid" :=
    trimAscii_copy_eq_self_of_no_ws_devoid "Devoid" (by decide)
  have hlow : "Devoid".map Char.toLower = "devoid" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- Engine non-cumulative keyword deduplication:
`(SimpleKeyword.mechanic .devoid).isCumulative = false`. -/
theorem devoid_not_cumulative :
    (SimpleKeyword.mechanic .devoid).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.114a: Layer-3 text-changing effects leave `Keyword.devoid`
unchanged. -/
theorem applyTextChanges_devoid (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.devoid = Keyword.devoid := by
  change (if tcs.isEmpty then Keyword.devoid else _) = Keyword.devoid
  split <;> rfl

/-- CR 105.2c / 612.2 / 613.1c / 702.114a: Layer-3 text-changing effects leave `ColorSet.empty`
unchanged because `"colorless"` is not a color word. -/
theorem applyTextChanges_colorSet_empty (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs ColorSet.empty = ColorSet.empty := by
  change (if tcs.isEmpty || ColorSet.empty.isColorless then ColorSet.empty else _) =
    ColorSet.empty
  simp [ColorSet.empty_isColorless]

/-- CR 105.2c / 612.2 / 613.1c / 702.114a: Layer-3 text-changing effects leave the Devoid CDA
spec `CdaSpec.setColors ColorSet.empty` unchanged. -/
theorem applyTextChanges_cda_devoid (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs (CdaSpec.setColors ColorSet.empty) =
      CdaSpec.setColors ColorSet.empty := by
  change (if tcs.isEmpty then CdaSpec.setColors ColorSet.empty
    else CdaSpec.setColors (HasTextChange.applyTextChanges tcs ColorSet.empty)) =
    CdaSpec.setColors ColorSet.empty
  split
  · rfl
  · rw [applyTextChanges_colorSet_empty]

end HasTextChange

namespace KeywordAbility

/-- CR 702.114a: `KeywordAbility.ofSimpleName?` parses `"devoid"` to
`some Keyword.devoid`. -/
theorem ofSimpleName?_devoid :
    KeywordAbility.ofSimpleName? "devoid" = some Keyword.devoid := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "devoid".trimAscii.copy = "devoid" :=
    trimAscii_copy_eq_self_of_no_ws_devoid "devoid" (by decide)
  have hlow : "devoid".map Char.toLower = "devoid" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.devoid_ofName?]
  rfl

/-- CR 702.114a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Devoid"` to
`some Keyword.devoid`. -/
theorem ofSimpleName?_devoid_title :
    KeywordAbility.ofSimpleName? "Devoid" = some Keyword.devoid := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Devoid".trimAscii.copy = "Devoid" :=
    trimAscii_copy_eq_self_of_no_ws_devoid "Devoid" (by decide)
  have hlow : "Devoid".map Char.toLower = "devoid" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.devoid_ofName?]
  rfl

/-- CR 702.114a: `Keyword.devoid` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .devoid`. -/
theorem matchesTag_devoid_simple_iff (sk : SimpleKeyword) :
    Keyword.devoid.matchesTag (.simple sk) = true ↔ sk = .mechanic .devoid := by
  change (SimpleKeyword.mechanic .devoid == sk) = true ↔ sk = .mechanic .devoid
  exact devoid_beq_simpleKeyword_iff sk

/-- CR 702.114a: `Keyword.devoid` never matches any parameterized keyword tag. -/
theorem matchesTag_devoid_param (pt : ParamKeywordTag) :
    Keyword.devoid.matchesTag (.param pt) = false := rfl

/-- CR 702.114a: A keyword `kw` matches `.simple (.mechanic .devoid)` if and only if
`kw = Keyword.devoid`. -/
theorem matchesTag_eq_simple_devoid_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .devoid)) = true ↔ kw = Keyword.devoid := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .devoid) = true ↔
      KeywordAbility.simple sk = Keyword.devoid
    rw [simpleKeyword_beq_devoid_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.114a: `KeywordAbility.hasTag ks (.simple (.mechanic .devoid))` agrees with
`KeywordAbility.hasDevoid ks`. -/
theorem hasTag_devoid_eq_hasDevoid (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .devoid)) = KeywordAbility.hasDevoid ks := by
  unfold KeywordAbility.hasTag
  rw [hasDevoid_eq_any_list, ← Array.any_toList]
  have hfun : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .devoid))) =
      (fun k : KeywordAbility => k == Keyword.devoid) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_devoid_iff k).trans (keyword_beq_devoid_iff k).symm)
  exact congrArg (List.any ks.toList) hfun

/-- CR 702.114a / 604.3: Devoid expands exclusively to the characteristic-defining static
ability `.characteristicDefining (.setColors ColorSet.empty)` (`"This object is colorless"`),
with no triggered abilities, activated abilities, special actions, spell instructions, or
additional/alternative costs. -/
theorem expand_devoid :
    KeywordAbility.expand Keyword.devoid =
      { staticAbilities := #[.characteristicDefining (.setColors ColorSet.empty)] } := rfl

/-- CR 702.114a / 604.3: Expanding `Keyword.devoid` produces no triggered abilities,
activated abilities, special actions, spell instructions, additional costs, or alternative
costs. -/
theorem expand_devoid_nonStatic_empty :
    (KeywordAbility.expand Keyword.devoid).triggeredAbilities = #[] ∧
    (KeywordAbility.expand Keyword.devoid).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.devoid).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.devoid).spellInstructions = #[] ∧
    (KeywordAbility.expand Keyword.devoid).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.devoid).alternativeCosts = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.114a: Layer-3 text-changing effects neither add nor remove
devoid from any keyword array. -/
theorem hasDevoid_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasDevoid (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasDevoid ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.devoid) =
        (k == Keyword.devoid) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.devoid) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasDevoid
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasDevoid ks
  split
  · rfl
  · rw [hasDevoid_eq_any_list, hasDevoid_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.devoid) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.devoid) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.114a: Layer-3 text-changing effects preserve the exact number of
devoid instances in any keyword array. -/
theorem countSimple_applyTextChanges_devoid (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .devoid) =
      KeywordAbility.countSimple ks (.mechanic .devoid) := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.devoid) =
        (k == Keyword.devoid) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.devoid) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      (.mechanic .devoid) =
    KeywordAbility.countSimple ks (.mechanic .devoid)
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep :
        (fun n (k : KeywordAbility) =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.devoid) then n + 1 else n) =
        (fun n (k : KeywordAbility) =>
          if (k == Keyword.devoid) then n + 1 else n) := by
      funext n k
      rw [hsingle k]
    exact congrArg (fun f => ks.toList.foldl f 0) hstep

/-! ### 2. Engine Non-Cumulative Keyword Deduplication for Devoid -/

/-- Engine non-cumulative keyword deduplication: `Keyword.devoid.isCumulative = false`
(CR 702.114 consists solely of CR 702.114a; this reflects `MechanicKeyword.isCumulative`'s
default `false` arm). -/
theorem devoid_not_cumulative : Keyword.devoid.isCumulative = false := rfl

/-- `KeywordAbility.hasDevoid ks = true` iff `Keyword.devoid ∈ ks`. -/
theorem hasDevoid_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasDevoid ks = true ↔ Keyword.devoid ∈ ks := by
  rw [hasDevoid_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [keyword_beq_devoid_iff] at hbeq
    exact hbeq ▸ hmem
  · intro hmem
    exact ⟨Keyword.devoid, hmem, (keyword_beq_devoid_iff Keyword.devoid).mpr rfl⟩

/-- `0 < KeywordAbility.countSimple ks (.mechanic .devoid)` iff `KeywordAbility.hasDevoid ks = true`. -/
theorem countSimple_devoid_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .devoid) ↔
      KeywordAbility.hasDevoid ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasDevoid ks with
    | true => rfl
    | false =>
      have hz := countSimple_devoid_eq_zero_of_not_hasDevoid h
      omega
  · exact countSimple_devoid_pos_of_hasDevoid

/-- Engine non-cumulative keyword deduplication: Adding `Keyword.devoid` to a keyword array
that already has devoid is a no-op. -/
theorem add_devoid_of_hasDevoid {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDevoid ks = true) :
    KeywordAbility.add ks Keyword.devoid = ks := by
  unfold KeywordAbility.add
  have hcont : ks.contains Keyword.devoid = true := h
  simp [devoid_not_cumulative, hcont]

/-- Engine non-cumulative keyword deduplication: Adding `Keyword.devoid` twice is identical to
adding it once. -/
theorem add_devoid_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.devoid) Keyword.devoid =
      KeywordAbility.add ks Keyword.devoid := by
  apply add_devoid_of_hasDevoid
  unfold KeywordAbility.add
  by_cases h : ks.contains Keyword.devoid = true
  · simp [devoid_not_cumulative, h]; exact h
  · simp only [devoid_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasDevoid_iff_mem _).mpr Array.mem_push_self

/-- Adding `Keyword.devoid` always yields `hasDevoid = true`. -/
theorem add_devoid_hasDevoid (ks : Array KeywordAbility) :
    KeywordAbility.hasDevoid (KeywordAbility.add ks Keyword.devoid) = true := by
  unfold KeywordAbility.add
  by_cases h : ks.contains Keyword.devoid = true
  · simp [devoid_not_cumulative, h]; exact h
  · simp only [devoid_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasDevoid_iff_mem _).mpr Array.mem_push_self

/-- `KeywordAbility.add ks k` has devoid iff either `ks` has devoid or `k = Keyword.devoid`. -/
theorem add_hasDevoid_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDevoid (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasDevoid ks = true ∨ k = Keyword.devoid := by
  unfold KeywordAbility.add
  split
  · rw [hasDevoid_iff_mem, hasDevoid_iff_mem, Array.mem_push]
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
      · exact hcont

/-- Engine non-cumulative keyword deduplication: Merging two singleton devoid arrays yields a
single devoid entry. -/
theorem merge_devoid_dup :
    KeywordAbility.merge #[Keyword.devoid] #[Keyword.devoid] = #[Keyword.devoid] := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  exact add_devoid_of_hasDevoid ((hasDevoid_iff_mem _).mpr (by simp))

/-- Engine non-cumulative keyword deduplication: Merging `#[Keyword.devoid]` into an array that
already has devoid leaves it unchanged. -/
theorem merge_devoid_of_hasDevoid {ks : Array KeywordAbility}
    (h : KeywordAbility.hasDevoid ks = true) :
    KeywordAbility.merge ks #[Keyword.devoid] = ks := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil]
  exact add_devoid_of_hasDevoid h

private theorem foldl_add_hasDevoid_iff (xs : List KeywordAbility)
    (acc : Array KeywordAbility) :
    KeywordAbility.hasDevoid (xs.foldl KeywordAbility.add acc) = true ↔
      KeywordAbility.hasDevoid acc = true ∨ Keyword.devoid ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, add_hasDevoid_iff]
    constructor
    · rintro ((ha | rfl) | hr)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hr)
    · rintro (ha | rfl | hr)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hr

/-- `KeywordAbility.merge a b` has devoid iff `a` has devoid or `b` has devoid. -/
theorem merge_hasDevoid_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasDevoid (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasDevoid a = true ∨ KeywordAbility.hasDevoid b = true := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList, foldl_add_hasDevoid_iff, Array.mem_toList_iff, ← hasDevoid_iff_mem]

/-- Engine non-cumulative keyword deduplication: Adding `Keyword.devoid` to a keyword array
with at most one devoid entry yields exact count `1`. -/
theorem countSimple_add_devoid_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.devoid) (.mechanic .devoid) = 1 := by
  by_cases h : KeywordAbility.hasDevoid ks = true
  · rw [add_devoid_of_hasDevoid h]
    have hpos := countSimple_devoid_pos_of_hasDevoid h
    omega
  · have hfalse : KeywordAbility.hasDevoid ks = false := Bool.eq_false_iff.mpr h
    have hzero : KeywordAbility.countSimple ks (.mechanic .devoid) = 0 :=
      countSimple_devoid_eq_zero_of_not_hasDevoid hfalse
    have hcont : ks.contains Keyword.devoid = false := hfalse
    unfold KeywordAbility.add
    simp only [devoid_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_devoid_push, hzero]
    have hbeq : (Keyword.devoid == Keyword.devoid) = true := rfl
    simp [hbeq]

/-- Engine non-cumulative keyword deduplication: Adding *any* keyword `k` preserves
`countSimple ... (.mechanic .devoid) ≤ 1`. -/
theorem countSimple_add_devoid_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .devoid) ≤ 1 := by
  by_cases hk : k = Keyword.devoid
  · subst hk
    exact Nat.le_of_eq (countSimple_add_devoid_of_le_one hle)
  · unfold KeywordAbility.add
    split
    · rw [countSimple_devoid_push]
      have hbeq : (k == Keyword.devoid) = false :=
        Bool.eq_false_iff.mpr (fun h => hk ((keyword_beq_devoid_iff k).mp h))
      simp [hbeq, hle]
    · exact hle

/-- Engine non-cumulative keyword deduplication: Merging any array `b` into an array `a`
preserves `countSimple ... (.mechanic .devoid) ≤ 1`. -/
theorem countSimple_merge_devoid_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .devoid) ≤ 1 := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc (.mechanic .devoid) ≤ 1 →
      KeywordAbility.countSimple (xs.foldl KeywordAbility.add acc) (.mechanic .devoid) ≤ 1 := by
    intro xs
    induction xs with
    | nil => intro acc hacc; exact hacc
    | cons k rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (countSimple_add_devoid_le_one acc k hacc)
  exact hfold b.toList a hle

private theorem foldl_merge_hasDevoid_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasDevoid (xss.foldl KeywordAbility.merge acc) = true ↔
      KeywordAbility.hasDevoid acc = true ∨ ∃ ks ∈ xss, KeywordAbility.hasDevoid ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih, merge_hasDevoid_iff]
    constructor
    · rintro ((ha | hks) | ⟨ys, hys, hd⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hd⟩
    · rintro (ha | ⟨ys, rfl | hys, hd⟩)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr hd)
      · exact Or.inr ⟨ys, hys, hd⟩

/-- `KeywordAbility.mergeAll kss` has devoid iff some source array in `kss` has devoid. -/
theorem mergeAll_hasDevoid_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasDevoid (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasDevoid ks = true := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasDevoid_iff]
  have hempty : KeywordAbility.hasDevoid #[] = false := by
    simp [KeywordAbility.hasDevoid, KeywordAbility.hasSimple]
  simp [hempty, Array.mem_toList_iff]

/-- Engine non-cumulative keyword deduplication: `KeywordAbility.mergeAll kss` contains at most
one `Keyword.devoid` entry across any number of keyword sources. -/
theorem countSimple_mergeAll_devoid_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .devoid) ≤ 1 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList]
  have hfold : ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc (.mechanic .devoid) ≤ 1 →
      KeywordAbility.countSimple (xss.foldl KeywordAbility.merge acc) (.mechanic .devoid) ≤ 1 := by
    intro xss
    induction xss with
    | nil => intro acc hacc; exact hacc
    | cons ks rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      exact ih _ (countSimple_merge_devoid_le_one acc ks hacc)
  exact hfold kss.toList #[] (Nat.zero_le 1)

end KeywordAbility

namespace EventObject

/-- CR 113.7a / 702.114a: `EventObject.hasSimpleKeyword o (.mechanic .devoid)` agrees with
`KeywordAbility.hasDevoid o.keywords`. -/
theorem hasSimpleKeyword_devoid_eq_hasDevoid (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .devoid) = KeywordAbility.hasDevoid o.keywords := rfl

/-- CR 113.7a / 702.114a: `o.hasSimpleKeyword (.mechanic .devoid) = true` iff
`Keyword.devoid ∈ o.keywords`. -/
theorem hasSimpleKeyword_devoid_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .devoid) = true ↔ Keyword.devoid ∈ o.keywords :=
  KeywordAbility.hasDevoid_iff_mem o.keywords

/-- CR 113.7a / 702.114a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves devoid (neither changeling merging nor toxic injection adds or removes devoid). -/
theorem hasSimpleKeyword_devoid_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .devoid) =
      o.hasSimpleKeyword (.mechanic .devoid) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasDevoid (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasDevoid kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasDevoid_push]
      change (KeywordAbility.hasDevoid kws || false) = KeywordAbility.hasDevoid kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasDevoid
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasDevoid o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasDevoid_iff]
      have hne : KeywordAbility.hasDevoid #[Keyword.changeling] = false := by
        rw [hasDevoid_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasDevoid o.toCardDef.keywords = KeywordAbility.hasDevoid o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.114a: Reconstructing a `CardDef` from an `EventObject` with
`printed = some c` yields `c.hasSimpleKeyword (.mechanic .devoid)`. -/
theorem hasSimpleKeyword_devoid_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .devoid) =
      c.hasSimpleKeyword (.mechanic .devoid) := by
  unfold EventObject.toCardDef
  simp [hpr]

/-- CR 113.7a / 608.2h / 613.3: When synthesizing a `CardDef` from an `EventObject` with
`printed = none`, `o.toCardDef.colors` always equals the snapshot's frozen evaluated
`o.colors`—preserving both colorless snapshots and non-empty post-CDA Layer-5 color grants
(such as *Painter's Servant* on a devoid object) even while `Keyword.devoid` remains on
`o.keywords`. -/
theorem toCardDef_colors_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.colors = o.colors := by
  unfold EventObject.toCardDef
  simp only [hpr]
  unfold CardDef.colors
  dsimp only
  by_cases hcl : o.colors.isColorless = true
  · have hempty : o.colors = ColorSet.empty := by
      cases hc : o.colors with
      | mk w u b r g =>
        rw [hc] at hcl
        cases w <;> cases u <;> cases b <;> cases r <;> cases g <;>
          simp [ColorSet.isColorless, ColorSet.count] at hcl
        rfl
    simp only [hcl, Bool.not_true, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
    rw [hempty]
    have hsplit : CardDef.splitFace
        { name := o.name,
          colorIndicator := none,
          lkiColors? := none,
          supertypes := o.supertypes,
          types := o.types,
          subtypes := o.subtypes,
          power := o.power.map .fixed,
          toughness := o.toughness.map .fixed,
          loyalty := o.loyalty.map Int.ofNat,
          keywords :=
            (let kws := if o.changeling then KeywordAbility.merge o.keywords #[Keyword.changeling] else o.keywords
             if o.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic o.toxic) else kws),
          staticAbilities := o.staticAbilities,
          triggeredAbilities := o.triggeredAbilities,
          isToken := o.token } = none := rfl
    have hmc : ManaCost.empty.colors = ColorSet.empty := by decide
    rw [hsplit]
    dsimp only
    rw [hmc]
    simp only [ite_self]
  · have hclF : o.colors.isColorless = false := Bool.eq_false_iff.mpr hcl
    simp only [hclF, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    cases hd : KeywordAbility.hasDevoid _ with
    | true =>
      simp only [↓reduceIte]
    | false =>
      have hsplit : CardDef.splitFace
          { name := o.name,
            colorIndicator := some o.colors,
            lkiColors? := none,
            supertypes := o.supertypes,
            types := o.types,
            subtypes := o.subtypes,
            power := o.power.map .fixed,
            toughness := o.toughness.map .fixed,
            loyalty := o.loyalty.map Int.ofNat,
            keywords :=
              (let kws := if o.changeling then KeywordAbility.merge o.keywords #[Keyword.changeling] else o.keywords
               if o.toxic > 0 && KeywordAbility.toxicTotal kws == 0 then kws.push (.toxic o.toxic) else kws),
            staticAbilities := o.staticAbilities,
            triggeredAbilities := o.triggeredAbilities,
            isToken := o.token } = none := rfl
      simp only [Bool.false_eq_true, ↓reduceIte, hsplit]

/-- CR 113.7a / 608.2h / 613.3 / 702.114a: When a devoid object was given a non-empty color
by a later CR 613.3 Layer-5 effect (such as *Painter's Servant*), synthesizing its `CardDef`
from its `EventObject` snapshot (`printed = none`) preserves both that non-empty color
(`isColorless = false`) and `Keyword.devoid` on `keywords`. -/
theorem toCardDef_colors_none_devoid_colored (o : EventObject) (hpr : o.printed = none)
    (hd : o.hasSimpleKeyword (.mechanic .devoid) = true)
    (hcol : o.colors.isColorless = false) :
    o.toCardDef.colors = o.colors ∧
    o.toCardDef.colors.isColorless = false ∧
    o.toCardDef.hasSimpleKeyword (.mechanic .devoid) = true := by
  have hc := toCardDef_colors_none o hpr
  have hkw := (hasSimpleKeyword_devoid_toCardDef_none o hpr).trans hd
  exact ⟨hc, by rw [hc]; exact hcol, hkw⟩

/-- CR 113.7a / 702.114a: When a devoid object was colorless at snapshot time
(`o.colors = ColorSet.empty`), synthesizing its `CardDef` (`printed = none`) yields
`ColorSet.empty` while preserving `Keyword.devoid` on `keywords`. -/
theorem toCardDef_colors_none_devoid_colorless (o : EventObject) (hpr : o.printed = none)
    (hd : o.hasSimpleKeyword (.mechanic .devoid) = true)
    (hcol : o.colors = ColorSet.empty) :
    o.toCardDef.colors = ColorSet.empty ∧
    o.toCardDef.colors.isColorless = true ∧
    o.toCardDef.hasSimpleKeyword (.mechanic .devoid) = true := by
  have hc := (toCardDef_colors_none o hpr).trans hcol
  have hkw := (hasSimpleKeyword_devoid_toCardDef_none o hpr).trans hd
  exact ⟨hc, by rw [hc]; exact ColorSet.empty_isColorless, hkw⟩

end EventObject

/-! ### 3. CR 122.1b — Absence of Devoid Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No `CounterKind` grants `Keyword.devoid` (there is no devoid counter in
CR 122.1b). -/
theorem grantedKeyword?_ne_devoid (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.devoid := by
  cases k <;> simp [grantedKeyword?, Keyword.devoid]

end CounterKind

namespace Game

private theorem foldl_keywordCounters_no_devoid (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hno : ∀ p ∈ entries, p.2 ≠ Keyword.devoid)
    (hacc : KeywordAbility.hasDevoid acc = false) :
    KeywordAbility.hasDevoid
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
    have hkw : kw ≠ Keyword.devoid := hno (k, kw) List.mem_cons_self
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.devoid :=
      fun q hq => hno q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hd
      rw [KeywordAbility.merge_hasDevoid_iff] at hd
      rcases hd with h1 | h2
      · rw [hacc] at h1; exact Bool.noConfusion h1
      · rw [KeywordAbility.hasDevoid_iff_mem] at h2
        split at h2
        · exact hkw (Array.eq_of_mem_replicate h2).symm
        · rw [← Array.mem_toList_iff] at h2
          simp only [List.mem_singleton] at h2
          exact hkw h2.symm
    · exact hacc

/-- CR 122.1b: `keywordCounterAbilities o` never grants `Keyword.devoid` for any permanent
or counter configuration. -/
theorem keywordCounterAbilities_hasDevoid_false (o : GameObject) :
    KeywordAbility.hasDevoid (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  split
  · simp [KeywordAbility.hasDevoid, KeywordAbility.hasSimple]
  · rw [← Array.foldl_toList]
    have hno : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.devoid := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        intro heq
        exact CounterKind.grantedKeyword?_ne_devoid k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_no_devoid o CounterKind.keywordCounters.toList #[] hno
      (by simp [KeywordAbility.hasDevoid, KeywordAbility.hasSimple])

/-- CR 122.1b: `keywordCounterAbilities o` always contributes zero devoid entries. -/
theorem keywordCounterAbilities_devoid_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .devoid) = 0 :=
  countSimple_devoid_eq_zero_of_not_hasDevoid (keywordCounterAbilities_hasDevoid_false o)

/-! ### 4. CR 702.114a / 604.3 / 113.6a / 113.7a / 101.2 / 305.7 / 613.1a,c,f / 702.178b / 708.2a — All-Zone Scope & Layer 6 -/

/-- CR 702.114a / 604.3 / 113.6a / 702.178b: As a characteristic-defining ability, devoid
functions in every zone (`keywordFunctionsInZone zk Keyword.devoid = true` for all
`zk : ZoneKind`). -/
theorem keywordFunctionsInZone_devoid (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.devoid = true := by
  cases zk <;> rfl

/-- CR 702.114a: Any multiplicity of `Keyword.devoid` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_devoid_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.devoid) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepDevoid (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem resolveProtStepDevoid_hasDevoid (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasDevoid
        (resolveProtStepDevoid src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasDevoid acc || (k == Keyword.devoid)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasDevoid
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasDevoid a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasDevoid_push]
        change (KeywordAbility.hasDevoid a || false) = KeywordAbility.hasDevoid a
        exact Bool.or_false _
  unfold resolveProtStepDevoid
  cases k with
  | protection pq =>
    cases pq with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some t =>
        rw [hasDevoid_push]
        change (KeywordAbility.hasDevoid acc || false) =
          (KeywordAbility.hasDevoid acc || false)
        rfl
      | none =>
        cases dropUnchosen with
        | true =>
          simp only [↓reduceIte]
          change KeywordAbility.hasDevoid acc = (KeywordAbility.hasDevoid acc || false)
          exact (Bool.or_false _).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hasDevoid_push]
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some c =>
          rw [hasDevoid_push]
          rfl
        | none =>
          cases dropUnchosen with
          | true =>
            simp only [↓reduceIte]
            change KeywordAbility.hasDevoid acc = (KeywordAbility.hasDevoid acc || false)
            exact (Bool.or_false _).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hasDevoid_push]
      | _ =>
        rw [hasDevoid_push]
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some ty =>
          rw [hasDevoid_push]
          rfl
        | none =>
          cases dropUnchosen with
          | true =>
            simp only [↓reduceIte]
            change KeywordAbility.hasDevoid acc = (KeywordAbility.hasDevoid acc || false)
            exact (Bool.or_false _).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hasDevoid_push]
      | _ =>
        rw [hasDevoid_push]
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI =>
        rw [hcmdFold]
        change KeywordAbility.hasDevoid acc = (KeywordAbility.hasDevoid acc || false)
        exact (Bool.or_false _).symm
      | none =>
        cases dropUnchosen with
        | true =>
          simp only [↓reduceIte]
          change KeywordAbility.hasDevoid acc = (KeywordAbility.hasDevoid acc || false)
          exact (Bool.or_false _).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hasDevoid_push]
    | _ =>
      rw [hasDevoid_push]
  | hexproof q? =>
    cases q? with
    | none => rw [hasDevoid_push]
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some c => rw [hasDevoid_push]; rfl
          | none =>
            cases dropUnchosen with
            | true =>
              simp only [↓reduceIte]
              change KeywordAbility.hasDevoid acc = (KeywordAbility.hasDevoid acc || false)
              exact (Bool.or_false _).symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hasDevoid_push]
        | _ => rw [hasDevoid_push]
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some ty => rw [hasDevoid_push]; rfl
          | none =>
            cases dropUnchosen with
            | true =>
              simp only [↓reduceIte]
              change KeywordAbility.hasDevoid acc = (KeywordAbility.hasDevoid acc || false)
              exact (Bool.or_false _).symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hasDevoid_push]
        | _ => rw [hasDevoid_push]
      | _ => rw [hasDevoid_push]
  | _ =>
    rw [hasDevoid_push]

private theorem resolveProtectionKeywords_foldl_hasDevoid (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (xs : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasDevoid
        (xs.foldl (resolveProtStepDevoid src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasDevoid acc || xs.any (· == Keyword.devoid)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepDevoid_hasDevoid, Bool.or_assoc]

/-- Resolving chosen protection/hexproof qualities leaves devoid status unchanged. -/
theorem resolveProtectionKeywords_hasDevoid (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasDevoid
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasDevoid ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDevoid src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasDevoid, hasDevoid_eq_any_list,
    hasDevoid_eq_any_list]
  rfl

private theorem resolveProtStepDevoid_countSimple_devoid (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (acc : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple
        (resolveProtStepDevoid src cmdId? dropUnchosen acc k) (.mechanic .devoid) =
      KeywordAbility.countSimple acc (.mechanic .devoid) +
        if (k == Keyword.devoid) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        (.mechanic .devoid) =
        KeywordAbility.countSimple a (.mechanic .devoid) := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_devoid_push]
        change KeywordAbility.countSimple a (.mechanic .devoid) + 0 =
          KeywordAbility.countSimple a (.mechanic .devoid)
        exact Nat.add_zero _
  unfold resolveProtStepDevoid
  cases k with
  | protection pq =>
    cases pq with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some t => rw [countSimple_devoid_push]; rfl
      | none =>
        cases dropUnchosen with
        | true =>
          simp only [↓reduceIte]
          change KeywordAbility.countSimple acc (.mechanic .devoid) =
            KeywordAbility.countSimple acc (.mechanic .devoid) + 0
          exact (Nat.add_zero _).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [countSimple_devoid_push]
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some c => rw [countSimple_devoid_push]; rfl
        | none =>
          cases dropUnchosen with
          | true =>
            simp only [↓reduceIte]
            change KeywordAbility.countSimple acc (.mechanic .devoid) =
              KeywordAbility.countSimple acc (.mechanic .devoid) + 0
            exact (Nat.add_zero _).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [countSimple_devoid_push]
      | _ => rw [countSimple_devoid_push]
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some ty => rw [countSimple_devoid_push]; rfl
        | none =>
          cases dropUnchosen with
          | true =>
            simp only [↓reduceIte]
            change KeywordAbility.countSimple acc (.mechanic .devoid) =
              KeywordAbility.countSimple acc (.mechanic .devoid) + 0
            exact (Nat.add_zero _).symm
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [countSimple_devoid_push]
      | _ => rw [countSimple_devoid_push]
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI =>
        rw [hcmdFold]
        change KeywordAbility.countSimple acc (.mechanic .devoid) =
          KeywordAbility.countSimple acc (.mechanic .devoid) + 0
        exact (Nat.add_zero _).symm
      | none =>
        cases dropUnchosen with
        | true =>
          simp only [↓reduceIte]
          change KeywordAbility.countSimple acc (.mechanic .devoid) =
            KeywordAbility.countSimple acc (.mechanic .devoid) + 0
          exact (Nat.add_zero _).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [countSimple_devoid_push]
    | _ => rw [countSimple_devoid_push]
  | hexproof q? =>
    cases q? with
    | none => rw [countSimple_devoid_push]
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some c => rw [countSimple_devoid_push]; rfl
          | none =>
            cases dropUnchosen with
            | true =>
              simp only [↓reduceIte]
              change KeywordAbility.countSimple acc (.mechanic .devoid) =
                KeywordAbility.countSimple acc (.mechanic .devoid) + 0
              exact (Nat.add_zero _).symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [countSimple_devoid_push]
        | _ => rw [countSimple_devoid_push]
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some ty => rw [countSimple_devoid_push]; rfl
          | none =>
            cases dropUnchosen with
            | true =>
              simp only [↓reduceIte]
              change KeywordAbility.countSimple acc (.mechanic .devoid) =
                KeywordAbility.countSimple acc (.mechanic .devoid) + 0
              exact (Nat.add_zero _).symm
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [countSimple_devoid_push]
        | _ => rw [countSimple_devoid_push]
      | _ => rw [countSimple_devoid_push]
  | _ => rw [countSimple_devoid_push]

private theorem resolveProtectionKeywords_foldl_countSimple_devoid (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (xs : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
        (xs.foldl (resolveProtStepDevoid src cmdId? dropUnchosen) acc) (.mechanic .devoid) =
      KeywordAbility.countSimple acc (.mechanic .devoid) +
        xs.foldl (fun n k => if k == Keyword.devoid then n + 1 else n) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepDevoid_countSimple_devoid]
    by_cases hk : (k == Keyword.devoid) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countDevoid_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      omega

/-- Resolving chosen protection/hexproof qualities preserves the exact count of devoid
entries. -/
theorem resolveProtectionKeywords_countSimple_devoid (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) (.mechanic .devoid) =
      KeywordAbility.countSimple ks (.mechanic .devoid) := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepDevoid src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_devoid]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.114a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded devoid status. -/
theorem baseKeywordsWithCounters_lki_hasDevoid (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasDevoid (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDevoid o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasDevoid o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.114a: A face-down masked non-LKI object has no devoid in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
devoid). -/
theorem baseKeywordsWithCounters_faceDown_hasDevoid_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasDevoid (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasDevoid_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.114a: A face-up non-LKI object has devoid in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has devoid (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasDevoid (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasDevoid (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasDevoid (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasDevoid_iff, resolveProtectionKeywords_hasDevoid,
    keywordCounterAbilities_hasDevoid_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDevoid_applyTextChanges, or_false]

/-- CR 113.7a / 702.114a: On an LKI snapshot, `g.hasSimpleKeyword o (.mechanic .devoid)`
evaluates directly to `KeywordAbility.hasDevoid o.printed.keywords`. -/
theorem hasSimpleKeyword_devoid_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasSimpleKeyword o (.mechanic .devoid) = KeywordAbility.hasDevoid o.printed.keywords := by
  unfold hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasDevoid o o.printed.keywords false

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes devoid from Layer-6
keywords (note that Layer-5 colorlessness already applied by devoid is unaffected; see
section 7). -/
theorem applyLayer6Removal_all_hasDevoid (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasDevoid (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasDevoid, KeywordAbility.hasSimple]

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
devoid unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_devoid (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasDevoid
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasDevoid st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDevoid_iff_mem, KeywordAbility.hasDevoid_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f: `"loses [keywords]"` removes devoid from Layer-6 keywords when
`Keyword.devoid ∈ ks`. -/
theorem applyLayer6Removal_loseDevoid_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.devoid ∈ ks) :
    KeywordAbility.hasDevoid
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hd
  rw [KeywordAbility.hasDevoid_iff_mem, Array.mem_filter] at hd
  rcases hd with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.devoid (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f: `"loses [keywords]"` leaves devoid untouched when
`Keyword.devoid ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_devoid (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.devoid ∉ ks) :
    KeywordAbility.hasDevoid
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasDevoid st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasDevoid_iff_mem, KeywordAbility.hasDevoid_iff_mem,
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
        have hsk : sk = .mechanic .devoid := (simpleKeyword_beq_devoid_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | outlast _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f: Layer-6 ability removals never increase the count of devoid instances. -/
theorem applyLayer6Removal_countSimple_devoid_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw (.mechanic .devoid) ≤
      KeywordAbility.countSimple st.kw (.mechanic .devoid) := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_devoid_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_devoid_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] (.mechanic .devoid) ≤ _
    exact Nat.zero_le _

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains devoid grants devoid to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasDevoid_of_addDevoid (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasDevoid e.addKw = true) :
    KeywordAbility.hasDevoid
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDevoid_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDevoid_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasDevoid_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f (engine non-cumulative keyword deduplication): Applying any Layer-6 entry
preserves the `countSimple ... (.mechanic .devoid) ≤ 1` deduplication bound. -/
theorem applyLayer6Entry_countSimple_devoid_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw (.mechanic .devoid) ≤ 1 := by
  have hbase :
      KeywordAbility.countSimple
          (applyLayer6Removal trackKw isOnBf e.rem cur).kw (.mechanic .devoid) ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_devoid_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_devoid_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_devoid_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_devoid_le_one _ _ hbase

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasDevoid`. -/
theorem evalLayer6Fast_hasDevoid_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasDevoid (g.evalLayer6Fast o).kw =
      KeywordAbility.hasDevoid (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasDevoid (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed devoid. -/
theorem mkLayer6InitState_masked_hasDevoid (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDevoid
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasDevoid, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasDevoid bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasDevoid (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasDevoid
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasDevoid bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasDevoid]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasDevoid_applyTextChanges]

/-- CR 613.1f (engine non-cumulative keyword deduplication): `mkLayer6InitState` produces at
most as many devoid entries as the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_devoid_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .devoid) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .devoid) := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_devoid]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_devoid]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of devoid entries. -/
theorem finalizeLayer6State_countSimple_devoid_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        (.mechanic .devoid) ≤
      KeywordAbility.countSimple st.kw (.mechanic .devoid) := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_devoid_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_devoid_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_devoid_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f (engine non-cumulative keyword deduplication): The Layer-6 dependency/timestamp
fixpoint loop `evalLayer6Loop` preserves `countSimple ... (.mechanic .devoid) ≤ 1` across
arbitrary numbers of grants, counters, and removals. -/
theorem evalLayer6Loop_countSimple_devoid_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .devoid) ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_devoid_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): `runLayer6Entries` preserves
`countSimple ... (.mechanic .devoid) ≤ 1` whenever `initState` has at most one devoid entry
and `finalize` does not increase devoid count. -/
theorem runLayer6Entries_countSimple_devoid_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .devoid) ≤
      KeywordAbility.countSimple s.kw (.mechanic .devoid))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .devoid) ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_devoid_le_one mode trackKw isOnBf _
            initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_devoid_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f (engine non-cumulative keyword deduplication): Full Layer-6 evaluation
(`evalLayer6Aux`) produces at most one devoid entry on any object whose base card (or LKI
snapshot) has at most one printed devoid entry (`hle`), regardless of Auras, Equipment,
static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_devoid_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .devoid) ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw (.mechanic .devoid) ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_devoid]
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
      apply runLayer6Entries_countSimple_devoid_le_one
      · intro s
        exact finalizeLayer6State_countSimple_devoid_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_devoid_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 613.1f (engine non-cumulative keyword deduplication): `Game.evalLayer6Fast g o` contains
at most one `Keyword.devoid` entry whenever `o`'s base card (or LKI snapshot) has at most
one printed devoid entry (`hle`). -/
theorem evalLayer6Fast_devoid_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .devoid) ≤ 1 :=
  evalLayer6Aux_countSimple_devoid_le_one g false .full 2 o hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): `Game.evalLayer6 g o` contains at
most one `Keyword.devoid` entry whenever `o`'s base card (or LKI snapshot) has at most one
printed devoid entry (`hle`). -/
theorem evalLayer6_devoid_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .devoid) ≤ 1 :=
  evalLayer6Aux_countSimple_devoid_le_one g true .full 2 o hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): `Game.currentKeywords g o` contains
at most one `Keyword.devoid` entry whenever `o`'s base card (or LKI snapshot) has at most one
printed devoid entry (`hle`). -/
theorem currentKeywords_devoid_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .devoid) ≤ 1 :=
  evalLayer6Aux_countSimple_devoid_le_one g false .keywords 2 o hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): Exact devoid count in
`Game.currentKeywords g o` (`1` if `g.hasSimpleKeyword o (.mechanic .devoid) = true` and `0`
otherwise) whenever `o`'s base card (or LKI snapshot) has at most one printed devoid entry
(`hle`). -/
theorem currentKeywords_devoid_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .devoid) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .devoid) =
      if g.hasSimpleKeyword o (.mechanic .devoid) then 1 else 0 := by
  have hbound := currentKeywords_devoid_count_le_one g o hle
  cases hd : g.hasSimpleKeyword o (.mechanic .devoid) with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .devoid) :=
      (KeywordAbility.countSimple_devoid_pos_iff _).mpr hd
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_devoid_eq_zero_of_not_hasDevoid hd

/-- CR 113.7a / 613.1e: `Game.snapshot g o` directly records `g.colors o`. -/
theorem snapshot_colors_eq (g : Game) (o : GameObject) :
    (g.snapshot o).colors = g.colors o := rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 devoid status of `o`
from `g.evalLayer6Fast o`. -/
theorem snapshot_hasDevoid_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .devoid) =
      KeywordAbility.hasDevoid (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.hasSimpleKeyword (.mechanic .devoid)`. -/
theorem snapshot_hasDevoid_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .devoid) =
      KeywordAbility.hasDevoid (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasDevoid_eq_evalLayer6 g o

end Game

/-! ### 5. CR 702.114a / 604.3 / 105.2c / 202.2 / 709.4 / 903.4 — Outside-the-Game `CardDef.colors` & Commander Color Identity -/

namespace CardDef

/-- CR 113.7a / 613.3: When a synthesized LKI `CardDef` carries frozen evaluated colors
`c.lkiColors? = some cs`, `CardDef.colors` returns `cs` directly even if `Keyword.devoid`
is present on `c.keywords`. -/
theorem colors_of_lkiColors? (c : CardDef) (cs : ColorSet)
    (hlki : c.lkiColors? = some cs) :
    c.colors = cs := by
  unfold CardDef.colors
  simp [hlki]

/-- CR 702.114a / 604.3 / 202.2: Any non-split printed card (`c.lkiColors? = none`) with devoid
(`KeywordAbility.hasDevoid c.keywords = true`) has `c.colors = ColorSet.empty`, regardless of
its mana cost or color indicator. -/
theorem colors_of_devoid (c : CardDef) (hlki : c.lkiColors? = none) (hsplit : c.splitFace = none)
    (hd : KeywordAbility.hasDevoid c.keywords = true) :
    c.colors = ColorSet.empty := by
  unfold CardDef.colors
  simp [hlki, hsplit, hd]

/-- CR 702.114a / 105.2c / 604.3: Any non-split printed card (`c.lkiColors? = none`) with devoid
is colorless (`c.colors.isColorless = true`), has `c.colors.contains col = false` for every
color `col`, and shares a color with nothing (`c.colors.sharesColor other = false`). -/
theorem colors_isColorless_of_devoid (c : CardDef) (hlki : c.lkiColors? = none)
    (hsplit : c.splitFace = none)
    (hd : KeywordAbility.hasDevoid c.keywords = true) :
    c.colors.isColorless = true ∧
    (∀ col : Color, c.colors.contains col = false) ∧
    (∀ other : ColorSet, c.colors.sharesColor other = false) := by
  rw [colors_of_devoid c hlki hsplit hd]
  exact ⟨ColorSet.empty_isColorless, colorSet_empty_contains_false, ColorSet.sharesColor_empty_left⟩

/-- CR 702.114a / 604.3 / 202.2: Appending `Keyword.devoid` to any non-split printed card
(`c.lkiColors? = none`) makes `CardDef.colors` equal to `ColorSet.empty`. -/
theorem colors_withKeyword_devoid (c : CardDef) (hlki : c.lkiColors? = none)
    (hsplit : c.splitFace = none) :
    (c.withKeyword Keyword.devoid).colors = ColorSet.empty :=
  colors_of_devoid (c.withKeyword Keyword.devoid) hlki hsplit
    (KeywordAbility.add_devoid_hasDevoid c.keywords)

/-- CR 702.114a / 709.4: A printed split card (`c.lkiColors? = none`) whose halves both have
devoid has `c.colors = ColorSet.empty`. -/
theorem colors_split_of_both_devoid (c : CardDef) (sf : SubFace)
    (hlki : c.lkiColors? = none)
    (hsplit : c.splitFace = some sf)
    (hdLeft : KeywordAbility.hasDevoid c.keywords = true)
    (hdRight : KeywordAbility.hasDevoid sf.keywords = true) :
    c.colors = ColorSet.empty := by
  unfold CardDef.colors
  simp [hlki, hsplit, hdLeft, hdRight, colorSet_union_empty_left]

/-- CR 702.114a / 709.4: On a printed split card (`c.lkiColors? = none`) whose left half has
devoid, `c.colors` is determined solely by its right half (colorless if the right half also
has devoid, otherwise from the right half's color indicator or mana cost). -/
theorem colors_split_of_left_devoid (c : CardDef) (sf : SubFace)
    (hlki : c.lkiColors? = none)
    (hsplit : c.splitFace = some sf)
    (hdLeft : KeywordAbility.hasDevoid c.keywords = true) :
    c.colors =
      (if KeywordAbility.hasDevoid sf.keywords then ColorSet.empty
       else match sf.colorIndicator with | some cs => cs | none => sf.manaCost.colors) := by
  unfold CardDef.colors
  simp only [hlki, hsplit, hdLeft, ↓reduceIte]
  exact colorSet_union_empty_left _

/-- CR 702.114a / 709.4: On a printed split card (`c.lkiColors? = none`) whose right half has
devoid, `c.colors` is determined solely by its left half. -/
theorem colors_split_of_right_devoid (c : CardDef) (sf : SubFace)
    (hlki : c.lkiColors? = none)
    (hsplit : c.splitFace = some sf)
    (hdRight : KeywordAbility.hasDevoid sf.keywords = true) :
    c.colors =
      (if KeywordAbility.hasDevoid c.keywords then ColorSet.empty
       else match c.colorIndicator with | some cs => cs | none => c.manaCost.colors) := by
  unfold CardDef.colors
  simp only [hlki, hsplit, hdRight, ↓reduceIte]
  exact colorSet_union_empty_right _

/-- CR 903.4 / 702.114a: `CardDef.faceColorIdentity` does not depend on `c.keywords`—devoid
neither adds colors nor erases colored mana symbols, color indicators, or basic land types
from a card face's Commander color identity. -/
theorem faceColorIdentity_with_keywords (c : CardDef) (kws : Array KeywordAbility) :
    ({ c with keywords := kws } : CardDef).faceColorIdentity = c.faceColorIdentity := rfl

/-- CR 903.4 / 702.114a: Adding `Keyword.devoid` leaves `CardDef.faceColorIdentity`
unchanged. -/
theorem faceColorIdentity_withKeyword_devoid (c : CardDef) :
    (c.withKeyword Keyword.devoid).faceColorIdentity = c.faceColorIdentity := rfl

/-- CR 903.4 / 702.114a: Adding `Keyword.devoid` leaves `CardDef.colorIdentity` unchanged. -/
theorem colorIdentity_withKeyword_devoid (c : CardDef) :
    (c.withKeyword Keyword.devoid).colorIdentity = c.colorIdentity := rfl

end CardDef

/-- CR 903.4 / 702.114a: `Keyword.devoid` contributes no mana-symbol colors to
`keywordColors`. -/
theorem keywordColors_devoid : keywordColors Keyword.devoid = ColorSet.empty := rfl

/-- CR 903.4 / 702.114a: Adding `Keyword.devoid` to a card face leaves its full Commander
color identity (`faceFullColorIdentity`, including mana costs, color indicators, basic land
types, and rules-text mana symbols) completely unchanged. -/
theorem faceFullColorIdentity_withKeyword_devoid (c : CardDef) :
    faceFullColorIdentity (c.withKeyword Keyword.devoid) = faceFullColorIdentity c := by
  have hfold :
      (KeywordAbility.add c.keywords Keyword.devoid).foldl
        (fun acc kw => acc.union (keywordColors kw)) c.faceColorIdentity =
      c.keywords.foldl (fun acc kw => acc.union (keywordColors kw)) c.faceColorIdentity := by
    unfold KeywordAbility.add
    by_cases hcont : c.keywords.contains Keyword.devoid = true
    · simp [KeywordAbility.devoid_not_cumulative, hcont]
    · simp only [KeywordAbility.devoid_not_cumulative, hcont, Bool.not_false, Bool.or_true,
        ↓reduceIte]
      rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
        List.foldl_cons, List.foldl_nil, keywordColors_devoid, colorSet_union_empty_right]
  have hadd : (c.withKeyword Keyword.devoid).additionalCosts = c.additionalCosts := rfl
  have hsp : (c.withKeyword Keyword.devoid).spellEffect = c.spellEffect := rfl
  have hadv : (c.withKeyword Keyword.devoid).adventure = c.adventure := rfl
  have hprep : (c.withKeyword Keyword.devoid).prepareFace = c.prepareFace := rfl
  have hsplit : (c.withKeyword Keyword.devoid).splitFace = c.splitFace := rfl
  have homen : (c.withKeyword Keyword.devoid).omenFace = c.omenFace := rfl
  unfold faceFullColorIdentity
  rw [CardDef.faceColorIdentity_withKeyword_devoid, hadd, hsp, hadv, hprep, hsplit, homen]
  have hact : (c.withKeyword Keyword.devoid).activatedAbilities = c.activatedAbilities := rfl
  have htrig : (c.withKeyword Keyword.devoid).triggeredAbilities = c.triggeredAbilities := rfl
  have hstat : (c.withKeyword Keyword.devoid).staticAbilities = c.staticAbilities := rfl
  have hkws : (c.withKeyword Keyword.devoid).keywords = KeywordAbility.add c.keywords Keyword.devoid := rfl
  rw [hact, htrig, hstat, hkws]
  dsimp only
  rw [hfold]

/-- CR 903.4 / 702.114a: Adding `Keyword.devoid` to a card leaves its full two-face Commander
color identity (`cardFullColorIdentity`) completely unchanged—so a devoid card with colored
mana symbols in its cost (such as `{2}{B}`) retains that color in Commander deck validation. -/
theorem cardFullColorIdentity_withKeyword_devoid (c : CardDef) :
    cardFullColorIdentity (c.withKeyword Keyword.devoid) = cardFullColorIdentity c := by
  unfold cardFullColorIdentity
  have hof : (c.withKeyword Keyword.devoid).otherFace = c.otherFace := rfl
  rw [hof]
  cases c.otherFace with
  | none => exact faceFullColorIdentity_withKeyword_devoid c
  | some back => rw [faceFullColorIdentity_withKeyword_devoid c]

/-- CR 903.4 / 702.114a: Adding `Keyword.devoid` to every commander leaves
`commanderColorIdentity` unchanged. -/
theorem commanderColorIdentity_withKeyword_devoid (commanders : Array CardDef) :
    commanderColorIdentity (commanders.map (·.withKeyword Keyword.devoid)) =
      commanderColorIdentity commanders := by
  unfold commanderColorIdentity
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
  have hstep :
      (fun (acc : ColorSet) (c : CardDef) =>
        acc.union (cardFullColorIdentity (c.withKeyword Keyword.devoid))) =
      (fun (acc : ColorSet) (c : CardDef) =>
        acc.union (cardFullColorIdentity c)) := by
    funext acc c
    rw [cardFullColorIdentity_withKeyword_devoid]
  rw [hstep]

/-! ### 6. CR 702.114a / 604.3 / 113.6a / 113.7a / 613.1e / 613.3 / 708.2a — Layer-5 Base Colors Across All Zones -/

namespace Game

/-- CR 113.7a / 608.2h / 613.1e / 613.3: On an LKI snapshot `o` carrying frozen evaluated
colors `o.printed.lkiColors? = some cols`, `Game.baseColorsL5` returns `cols` directly—even
when `Keyword.devoid` is still on `o.printed.keywords` and `cols` is non-empty. -/
theorem baseColorsL5_lkiSnapshot_eq_lkiColors (g : Game) (o : GameObject) (cols : ColorSet)
    (hlki : o.isLkiSnapshot = true)
    (hlkiColors : o.printed.lkiColors? = some cols) :
    g.baseColorsL5 o = cols := by
  unfold baseColorsL5
  simp only [hlki, ↓reduceIte]
  exact CardDef.colors_of_lkiColors? o.printed cols hlkiColors

/-- CR 113.7a / 608.2h / 613.1e / 613.3: Reconstructing any `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves its frozen evaluated color `eo.colors` in
`Game.baseColorsL5`, regardless of whether `Keyword.devoid` is on `eo.keywords`. -/
theorem baseColorsL5_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.baseColorsL5 (lkiEventObjectAsGameObject eo prepared) = eo.colors := by
  unfold baseColorsL5 lkiEventObjectAsGameObject CardDef.colors
  rfl

/-- Printed-card fallback for an `isLkiSnapshot` object without explicit `lkiColors?`: when
`o.printed.lkiColors? = none` and `o.printed` is non-split with devoid, `Game.baseColorsL5`
returns `ColorSet.empty`. -/
theorem baseColorsL5_lkiSnapshot_of_devoid_no_lkiColors (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true)
    (hlkiColors : o.printed.lkiColors? = none)
    (hsplit : o.printed.splitFace = none)
    (hd : KeywordAbility.hasDevoid o.printed.keywords = true) :
    g.baseColorsL5 o = ColorSet.empty := by
  unfold baseColorsL5
  simp only [hlki, ↓reduceIte]
  exact CardDef.colors_of_devoid o.printed hlkiColors hsplit hd

/-- CR 708.2a: A face-down masked non-LKI object (on the battlefield or stack) has
`Game.baseColorsL5 o = ColorSet.empty`. -/
theorem baseColorsL5_faceDownMasked (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = true) :
    g.baseColorsL5 o = ColorSet.empty := by
  unfold baseColorsL5
  simp [hlki, hfd]

/-- CR 702.114a / 604.3 / 113.6a / 613.1e: In *any* zone (`.hand`, `.library`, `.graveyard`,
`.stack`, `.battlefield`, `.exile`, `.command`, `.ante`, or `.outside`), any face-up non-LKI
object whose Layer-1 base card is a non-split printed card (`lkiColors? = none`) with
`Keyword.devoid` and no separate `.characteristicDefining (.setColors _)` static ability has
`Game.baseColorsL5 o = ColorSet.empty`. -/
theorem baseColorsL5_of_devoid_no_colorCda (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hd : KeywordAbility.hasDevoid (g.baseCard o).keywords = true)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false) :
    g.baseColorsL5 o = ColorSet.empty := by
  unfold baseColorsL5
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  have hmatch :
      (g.baseCard o).staticAbilities.any (fun ab =>
        match ab with
        | .characteristicDefining (.setColors _) => true
        | _ => false) = false := hnoCda
  have hfunEq : ∀ (f : StaticAbility → Bool),
      (∀ ab, f ab = match ab with | .characteristicDefining (.setColors _) => true | _ => false) →
      (g.baseCard o).staticAbilities.any f = false := by
    intro f hf
    have hfeq : f = fun ab =>
        match ab with | .characteristicDefining (.setColors _) => true | _ => false := funext hf
    rw [hfeq]
    exact hmatch
  rw [hfunEq _ (fun ab => by cases ab with | characteristicDefining c => cases c <;> rfl | _ => rfl)]
  simp only [Bool.not_false, ↓reduceIte]
  exact CardDef.colors_of_devoid (g.baseCard o) hlkiColors hsplit hd

/-- CR 702.114a / 604.3 / 113.6a / 613.1e: In *any* zone, when `g` has no Layer-1 copy
continuous effects (`hasCopy = false`), any face-up non-LKI object whose printed card is
non-split (`lkiColors? = none`) with `Keyword.devoid` and no separate
`.characteristicDefining (.setColors _)` static ability has
`Game.baseColorsL5 o = ColorSet.empty`. -/
theorem baseColorsL5_of_printed_devoid_no_copy (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hlkiColors : o.printed.lkiColors? = none)
    (hsplit : o.printed.splitFace = none)
    (hd : KeywordAbility.hasDevoid o.printed.keywords = true)
    (hnoCda : (o.printed.staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false) :
    g.baseColorsL5 o = ColorSet.empty := by
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hfd, hnoCopy]
  exact baseColorsL5_of_devoid_no_colorCda g o hlki hfd
    (by rw [hbc]; exact hlkiColors)
    (by rw [hbc]; exact hsplit)
    (by rw [hbc]; exact hd)
    (by rw [hbc]; exact hnoCda)

/-- CR 702.114a / 604.3 / 613.1e: In *any* zone, a face-up non-LKI object carrying
the exact expanded Devoid CDA static ability
`#[.characteristicDefining (.setColors ColorSet.empty)]` (from `KeywordAbility.expand
Keyword.devoid`) that is not stripped by a CR 305.7 Layer-4 basic-land-type change (and with
no active Layer-3 text changes, `g.layerSummary.hasText = false`) evaluates to
`Game.baseColorsL5 o = ColorSet.empty`, regardless of its mana cost or color indicator. -/
theorem baseColorsL5_of_devoid_cda_static (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hnoText : g.layerSummary.hasText = false)
    (hcda : (g.baseCard o).staticAbilities =
      #[.characteristicDefining (.setColors ColorSet.empty)])
    (hnotStripped :
      (o.isOnBattlefield && (g.evalLayer4Full o).strippedRulesTextByBasicLandSet) = false) :
    g.baseColorsL5 o = ColorSet.empty := by
  have hl3 : g.evalLayer3 o = #[] := by
    unfold evalLayer3
    simp [hnoText]
  unfold baseColorsL5
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte, hcda, hnotStripped]
  have hanyEq : ∀ (f : StaticAbility → Bool),
      f (.characteristicDefining (.setColors ColorSet.empty)) = true →
      #[StaticAbility.characteristicDefining (.setColors ColorSet.empty)].any f = true := by
    intro f hf
    rw [← Array.any_toList]
    simp [hf]
  rw [hanyEq _ rfl]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hl3]
  rfl

/-! ### 7. CR 702.114a / 604.3 / 105.2c / 113.7a / 608.2h / 613.1e,f / 613.3 — Full Layer-5 Colors, LKI Preservation, Layer-6 Independence & Post-CDA Overrides -/

/-- CR 113.7a / 608.2h / 613.1e / 613.3: On an LKI snapshot `o` carrying frozen evaluated
colors `o.printed.lkiColors? = some cols`, `Game.colors g o` returns `cols` directly—even
when `Keyword.devoid` is still present on `o.printed.keywords` and `cols` is non-empty. -/
theorem colors_lkiSnapshot_eq_lkiColors (g : Game) (o : GameObject) (cols : ColorSet)
    (hlki : o.isLkiSnapshot = true)
    (hlkiColors : o.printed.lkiColors? = some cols) :
    g.colors o = cols := by
  unfold colors evalLayer5Aux evalLayer5Step
  simp only [hlki, ↓reduceIte]
  exact CardDef.colors_of_lkiColors? o.printed cols hlkiColors

/-- CR 113.7a / 608.2h / 613.1e / 613.3: Reconstructing any `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves its frozen evaluated color `eo.colors` in
`Game.colors` (and in `Game.snapshot`), regardless of whether `Keyword.devoid` is present on
`eo.keywords`. -/
theorem colors_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.colors (lkiEventObjectAsGameObject eo prepared) = eo.colors := by
  unfold colors evalLayer5Aux evalLayer5Step lkiEventObjectAsGameObject CardDef.colors
  rfl

/-- CR 113.7a / 608.2h / 613.1e / 613.3: Round-tripping any object `o` through `Game.snapshot`
and `lkiEventObjectAsGameObject` preserves `g.colors o` exactly (including devoid objects
painted by post-CDA Layer-5 color-changing effects). -/
theorem colors_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.colors (lkiEventObjectAsGameObject (g.snapshot o) prepared) = g.colors o :=
  colors_lkiEventObjectAsGameObject g (g.snapshot o) prepared

/-- CR 113.7a / 702.114a: Reconstructing an `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves `Keyword.devoid` in Layer-6 keyword queries. -/
theorem hasSimpleKeyword_devoid_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasSimpleKeyword (lkiEventObjectAsGameObject eo prepared) (.mechanic .devoid) =
      eo.hasSimpleKeyword (.mechanic .devoid) := by
  rw [hasSimpleKeyword_devoid_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasDevoid (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasDevoid kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasDevoid_push]
      change (KeywordAbility.hasDevoid kws || false) = KeywordAbility.hasDevoid kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasDevoid
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasDevoid eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasDevoid_iff]
      have hne : KeywordAbility.hasDevoid #[Keyword.changeling] = false := by
        rw [hasDevoid_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasDevoid (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasDevoid eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 113.7a / 608.2h / 613.3 / 702.114a: When a devoid object was painted to a non-empty
color by a later Layer-5 effect (such as *Painter's Servant*—leaving the object colored while
retaining devoid), its LKI reconstruction `lkiEventObjectAsGameObject eo` (and
`damageSourceObjectFromLki eo`) returns that non-empty color (`isColorless = false`) in both
`Game.baseColorsL5` and `Game.colors` while still reporting `Keyword.devoid` in Layer 6. -/
theorem colors_lkiEventObjectAsGameObject_devoid_colored (g : Game) (eo : EventObject)
    (prepared : Option Bool := none)
    (hd : eo.hasSimpleKeyword (.mechanic .devoid) = true)
    (hcol : eo.colors.isColorless = false) :
    let oLki := lkiEventObjectAsGameObject eo prepared
    g.baseColorsL5 oLki = eo.colors ∧
    g.colors oLki = eo.colors ∧
    (g.colors oLki).isColorless = false ∧
    g.hasSimpleKeyword oLki (.mechanic .devoid) = true := by
  intro oLki
  have hbase := baseColorsL5_lkiEventObjectAsGameObject g eo prepared
  have hc := colors_lkiEventObjectAsGameObject g eo prepared
  have hkw := (hasSimpleKeyword_devoid_lkiEventObjectAsGameObject g eo prepared).trans hd
  exact ⟨hbase, hc, by rw [hc]; exact hcol, hkw⟩

/-- CR 113.7a / 608.2h / 702.114a: When a devoid object was colorless at snapshot time
(`eo.colors = ColorSet.empty`), its LKI reconstruction `lkiEventObjectAsGameObject eo` returns
`ColorSet.empty` (`isColorless = true`) in both `Game.baseColorsL5` and `Game.colors` while
preserving `Keyword.devoid`. -/
theorem colors_lkiEventObjectAsGameObject_devoid_colorless (g : Game) (eo : EventObject)
    (prepared : Option Bool := none)
    (hd : eo.hasSimpleKeyword (.mechanic .devoid) = true)
    (hcol : eo.colors = ColorSet.empty) :
    let oLki := lkiEventObjectAsGameObject eo prepared
    g.baseColorsL5 oLki = ColorSet.empty ∧
    g.colors oLki = ColorSet.empty ∧
    (g.colors oLki).isColorless = true ∧
    g.hasSimpleKeyword oLki (.mechanic .devoid) = true := by
  intro oLki
  have hbase := (baseColorsL5_lkiEventObjectAsGameObject g eo prepared).trans hcol
  have hc := (colors_lkiEventObjectAsGameObject g eo prepared).trans hcol
  have hkw := (hasSimpleKeyword_devoid_lkiEventObjectAsGameObject g eo prepared).trans hd
  exact ⟨hbase, hc, by rw [hc]; exact ColorSet.empty_isColorless, hkw⟩

/-- Printed-card fallback for an `isLkiSnapshot` object without explicit `lkiColors?`: when
`o.printed.lkiColors? = none` and `o.printed` is non-split with devoid, `Game.colors g o =
ColorSet.empty` and `(g.colors o).isColorless = true`. -/
theorem colors_lkiSnapshot_of_devoid_no_lkiColors (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true)
    (hlkiColors : o.printed.lkiColors? = none)
    (hsplit : o.printed.splitFace = none)
    (hd : KeywordAbility.hasDevoid o.printed.keywords = true) :
    g.colors o = ColorSet.empty ∧ (g.colors o).isColorless = true := by
  have hcol : g.colors o = ColorSet.empty := by
    unfold colors evalLayer5Aux evalLayer5Step
    simp only [hlki, ↓reduceIte]
    exact CardDef.colors_of_devoid o.printed hlkiColors hsplit hd
  exact ⟨hcol, by rw [hcol]; exact ColorSet.empty_isColorless⟩

/-- CR 613.1e: Whenever `g` has no active Layer-5 color continuous effects
(`g.layerSummary.hasColor = false`) and no battlefield permanent or command-zone emblem
carries a static ability (`staticAbilities = #[]`), `Game.colors g o` equals
`Game.baseColorsL5 g o` on every object `o` in every zone. -/
theorem colors_eq_baseColorsL5_of_no_l5_effects (g : Game) (o : GameObject)
    (hnoCol : g.layerSummary.hasColor = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.colors o = g.baseColorsL5 o := by
  by_cases hlki : o.isLkiSnapshot = true
  · unfold colors evalLayer5Aux evalLayer5Step baseColorsL5
    simp [hlki]
  · have hlkiF : o.isLkiSnapshot = false := Bool.eq_false_iff.mpr hlki
    have hbfAnyFalse :
        ∀ (p : GameObject → Bool),
          (∀ src ∈ g.battlefield, p src = false) →
          g.battlefield.any p = false := by
      intro p hp
      rw [← Array.any_toList, List.any_eq_false]
      intro src hsrc
      exact Bool.eq_false_iff.mp (hp src (Array.mem_toList_iff.mp hsrc))
    have hcmdAnyFalse :
        (g.zoneObjects .command).any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            (if g.layerSummary.hasCopy then g.baseCard src else src.printed).types.isEmpty &&
            src.printed.staticAbilities.any staticHasColorMod) = false := by
      rw [← Array.any_toList, List.any_eq_false]
      intro src hsrc
      have hsrc' : src ∈ g.zoneObjects .command := Array.mem_toList_iff.mp hsrc
      simp [hcmdNoStat src hsrc']
    unfold colors evalLayer5Aux evalLayer5Step
    simp only [hlkiF, Bool.false_eq_true, ↓reduceIte, hnoCol]
    rw [hbfAnyFalse _ (fun src hsrc => by
      rcases hbfNoStat src hsrc with hfd | hstat
      · simp [hfd]
      · simp [hstat]), hcmdAnyFalse]
    rfl

/-- CR 702.114a / 604.3 / 105.2c / 113.6a / 613.1e: In *any* zone (battlefield, stack, hand,
library, graveyard, exile, command, ante, or outside), a face-up non-LKI object whose Layer-1
base card is a non-split printed card (`lkiColors? = none`) with `Keyword.devoid` (and no
separate color-setting CDA) evaluates to `ColorSet.empty` under `Game.colors` whenever no
Layer-5 color-changing effect applies, so it is colorless, has none of the five colors, and
shares a color with nothing. -/
theorem colors_of_devoid_of_no_l5_effects (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hd : KeywordAbility.hasDevoid (g.baseCard o).keywords = true)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hnoCol : g.layerSummary.hasColor = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.colors o = ColorSet.empty ∧
    (g.colors o).isColorless = true ∧
    (∀ col : Color, (g.colors o).contains col = false) ∧
    (∀ other : ColorSet, (g.colors o).sharesColor other = false) := by
  have hcol : g.colors o = ColorSet.empty :=
    (colors_eq_baseColorsL5_of_no_l5_effects g o hnoCol hbfNoStat hcmdNoStat).trans
      (baseColorsL5_of_devoid_no_colorCda g o hlki hfd hlkiColors hsplit hd hnoCda)
  rw [hcol]
  exact ⟨rfl, ColorSet.empty_isColorless, colorSet_empty_contains_false, ColorSet.sharesColor_empty_left⟩

/-- CR 702.114a / 604.3 / 105.2c / 113.6a / 613.1e: In *any* zone, when `g` has no Layer-1
copy effects and no Layer-5 color-changing effects, any face-up non-LKI object whose printed
card is non-split (`lkiColors? = none`) with `Keyword.devoid` (and no separate color-setting
CDA) has `g.colors o = ColorSet.empty` and `(g.colors o).isColorless = true`. -/
theorem colors_of_printed_devoid_of_no_l5_effects (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoCol : g.layerSummary.hasColor = false)
    (hlkiColors : o.printed.lkiColors? = none)
    (hsplit : o.printed.splitFace = none)
    (hd : KeywordAbility.hasDevoid o.printed.keywords = true)
    (hnoCda : (o.printed.staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨ src.printed.staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.colors o = ColorSet.empty ∧ (g.colors o).isColorless = true := by
  have hbfNoStat' : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[] := by
    intro src hsrc
    simp only [hnoCopy, Bool.false_eq_true, ↓reduceIte]
    exact hbfNoStat src hsrc
  have hcol : g.colors o = ColorSet.empty :=
    (colors_eq_baseColorsL5_of_no_l5_effects g o hnoCol hbfNoStat' hcmdNoStat).trans
      (baseColorsL5_of_printed_devoid_no_copy g o hlki hfd hnoCopy hlkiColors hsplit hd hnoCda)
  exact ⟨hcol, by rw [hcol]; exact ColorSet.empty_isColorless⟩

/-- CR 702.114a / 613.1d–e: A face-up nonland battlefield permanent with devoid (and no
overriding Layer-5 color-changing effect) satisfies `Game.isColorlessNonland g o = true`. -/
theorem isColorlessNonland_of_devoid_of_no_l5_effects (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotLand : g.isLand o = false)
    (hlkiColors : (g.baseCard o).lkiColors? = none)
    (hsplit : (g.baseCard o).splitFace = none)
    (hd : KeywordAbility.hasDevoid (g.baseCard o).keywords = true)
    (hnoCda : ((g.baseCard o).staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hnoCol : g.layerSummary.hasColor = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.isColorlessNonland o = true := by
  have hmask : isFaceDownMasked o = false := by
    unfold isFaceDownMasked
    simp [hfd]
  have hcl : (g.colors o).isColorless = true :=
    (colors_of_devoid_of_no_l5_effects g o hlki hmask hlkiColors hsplit hd hnoCda
      hnoCol hbfNoStat hcmdNoStat).2.1
  unfold isColorlessNonland
  simp [hbf, hnotLand, hcl]

private def layerSummaryStepDevoid (ls : LayerSummary) (entry : EffectId × ContinuousEffect) :
    LayerSummary :=
  match entry.2 with
  | .layered sc eff _ =>
    match eff with
    | .copy _ => { ls with hasCopy := true }
    | .control _ => { ls with hasControl := true }
    | .text _ => { ls with hasText := true }
    | .setName _ => { ls with hasSetName := true }
    | .types mode _ subs _ _ remSubs _ _ _ =>
      let isBasicSet :=
        mode == .set &&
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
      { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
    | .colors .. => { ls with hasColor := true }
    | .abilities add rem =>
      let hasGrantStat := !add.staticAbilities.isEmpty
      let isRemAll := rem == .all
      let hasStat := isRemAll || hasGrantStat
      let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
      let isCw := match sc with | .creaturesWithout _ => true | _ => false
      { ls with
        hasAbilities := true
        hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
        hasStaticAbilities := ls.hasStaticAbilities || hasStat
        hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
        hasCwAbilities := ls.hasCwAbilities || isCw
        hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
        hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
    | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
      { ls with hasPtSet := true }
    | .ptModify .. | .ptCda .pumpPerArtifact =>
      { ls with hasPtModify := true }
    | .ptSwitch =>
      { ls with hasPtSwitch := true }
  | .permission _ (.colorlessGrant ..) _ =>
    { ls with hasColorlessGrant := true }
  | _ => ls

private theorem list_forIn_yield_eq_foldl_devoid {α β : Type} (xs : List α) (init : β)
    (step : β → α → β) :
    (forIn xs init (fun x b => (pure (ForInStep.yield (step b x)) : Id (ForInStep β))) : Id β) =
      pure (xs.foldl step init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (step init x)

private theorem forIn_array_eq_foldl_id_devoid {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (step : β → α → β)
    (hf : ∀ x b, f x b = pure (.yield (step b x))) :
    (forIn xs init f : Id β).run = xs.toList.foldl step init := by
  have hfn : f = fun x b => pure (.yield (step b x)) := by
    funext x b
    exact hf x b
  rw [hfn, ← Array.forIn_toList, list_forIn_yield_eq_foldl_devoid]
  rfl

private theorem layerSummary_eq_foldl_devoid (g : Game) :
    g.layerSummary = g.activeEffects.toList.foldl layerSummaryStepDevoid {} := by
  unfold layerSummary
  cases he : g.activeEffects.isEmpty with
  | true =>
    have hsz : g.activeEffects.size = 0 := Array.isEmpty_iff_size_eq_zero.mp he
    have hempty : g.activeEffects = #[] := Array.eq_empty_of_size_eq_zero hsz
    simp [hempty]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply forIn_array_eq_foldl_id_devoid
    intro ⟨_, s⟩ ls
    cases s with
    | layered sc eff d =>
      cases eff with
      | ptCda c => cases c <;> rfl
      | _ => rfl
    | permission p ps d =>
      cases ps <;> rfl
    | _ => rfl

private theorem layerSummary_push_abilityRemoval_devoid (g : Game) (eid : EffectId)
    (sc : ObjectScope) (rem : AbilityRemoval) (d : EffectDuration) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities {} rem) d) }
    g'.layerSummary.hasCopy = g.layerSummary.hasCopy ∧
    g'.layerSummary.hasControl = g.layerSummary.hasControl ∧
    g'.layerSummary.hasText = g.layerSummary.hasText ∧
    g'.layerSummary.hasType = g.layerSummary.hasType ∧
    g'.layerSummary.hasColor = g.layerSummary.hasColor ∧
    g'.layerSummary.hasBasicLandSet = g.layerSummary.hasBasicLandSet := by
  dsimp only
  rw [layerSummary_eq_foldl_devoid, layerSummary_eq_foldl_devoid]
  simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold layerSummaryStepDevoid
  simp only [Array.any_empty, Bool.or_false, and_self]

/-- CR 613.1e / 613.1f / 702.114a: Appending any Layer-6 ability-removal continuous effect
(`AbilityRemoval.all` such as *Humility* / *Dress Down*, or
`AbilityRemoval.loseKeywords #[Keyword.devoid]`) to `g.activeEffects` leaves `g.baseColorsL5 o`
and `g.colors o` equal to `ColorSet.empty` (colorless) on any face-up non-split devoid object
in any zone (when no Layer-1 copy or Layer-5 color-changing effects apply). Combined with
`applyLayer6Removal_all_hasDevoid` and `applyLayer6Removal_loseDevoid_in_loseKeywords`, an
object with devoid that loses devoid or all abilities in Layer 6 still remains colorless
because devoid's CDA already applied in Layer 5. -/
theorem colors_devoid_survives_layer6_removal (g : Game) (o : GameObject)
    (eid : EffectId) (sc : ObjectScope) (rem : AbilityRemoval) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hfd : isFaceDownMasked o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoCol : g.layerSummary.hasColor = false)
    (hlkiColors : o.printed.lkiColors? = none)
    (hsplit : o.printed.splitFace = none)
    (hd : KeywordAbility.hasDevoid o.printed.keywords = true)
    (hnoCda : (o.printed.staticAbilities.any fun
      | .characteristicDefining (.setColors _) => true
      | _ => false) = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨ src.printed.staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities {} rem) d) }
    g'.baseColorsL5 o = ColorSet.empty ∧
    g'.colors o = ColorSet.empty ∧
    (g'.colors o).isColorless = true := by
  intro g'
  have hls := layerSummary_push_abilityRemoval_devoid g eid sc rem d
  have hcopy' : g'.layerSummary.hasCopy = false := hls.1.trans hnoCopy
  have hcol' : g'.layerSummary.hasColor = false := hls.2.2.2.2.1.trans hnoCol
  have hbase : g'.baseColorsL5 o = ColorSet.empty :=
    baseColorsL5_of_printed_devoid_no_copy g' o hlki hfd hcopy' hlkiColors hsplit hd hnoCda
  have hbfNoStat' : ∀ src ∈ g'.battlefield,
      src.status.faceDown = true ∨
        (if g'.layerSummary.hasCopy then g'.baseCard src else src.printed).staticAbilities = #[] := by
    intro src hsrc
    simp only [hcopy', Bool.false_eq_true, ↓reduceIte]
    exact hbfNoStat src hsrc
  have hcolEq : g'.colors o = ColorSet.empty :=
    (colors_eq_baseColorsL5_of_no_l5_effects g' o hcol' hbfNoStat' hcmdNoStat).trans hbase
  exact ⟨hbase, hcolEq, by rw [hcolEq]; exact ColorSet.empty_isColorless⟩

end Game

namespace ColorSetMod

/-- CR 613.3 / 613.1e / 702.114a: Because devoid is a Layer-5 CDA (CR 613.3), non-CDA Layer-5
color-adding effects (`mode = .add` or `.addDedup` with `removeColors = ColorSet.empty`, such
as *Painter's Servant*) apply *after* devoid and give the devoid object the added colors. -/
theorem apply_add_empty (m : ColorSetMod)
    (hmode : m.mode = .add ∨ m.mode = .addDedup)
    (hnoRem : m.removeColors = ColorSet.empty) :
    m.apply ColorSet.empty = m.colors := by
  unfold ColorSetMod.apply
  rcases hmode with hm | hm <;>
    simp [hm, hnoRem, colorSet_union_empty_left, colorSet_diff_empty_right]

/-- CR 613.3 / 613.1e / 702.114a: Non-CDA Layer-5 color-setting effects (`mode = .set` with
`removeColors = ColorSet.empty`) apply *after* devoid and set the devoid object's colors to
`m.colors`. -/
theorem apply_set_empty (m : ColorSetMod)
    (hmode : m.mode = .set)
    (hnoRem : m.removeColors = ColorSet.empty) :
    m.apply ColorSet.empty = m.colors := by
  unfold ColorSetMod.apply
  simp [hmode, hnoRem, colorSet_diff_empty_right]

/-- CR 613.3 / 613.1e / 105.2a,c / 702.114a: When a post-CDA Layer-5 effect adds or sets a
single color `c` (`ColorSet.singleton c`) onto a devoid object (`ColorSet.empty`), the object
becomes monocolored of color `c` (`isColorless = false`, `isMonocolored = true`, and
`contains c = true`)—it is strictly that color and no longer colorless. -/
theorem apply_singleton_on_empty (m : ColorSetMod) (c : Color)
    (hmode : m.mode = .set ∨ m.mode = .add ∨ m.mode = .addDedup)
    (hcols : m.colors = ColorSet.singleton c)
    (hnoRem : m.removeColors = ColorSet.empty) :
    m.apply ColorSet.empty = ColorSet.singleton c ∧
    (m.apply ColorSet.empty).isColorless = false ∧
    (m.apply ColorSet.empty).isMonocolored = true ∧
    (m.apply ColorSet.empty).contains c = true := by
  have heq : m.apply ColorSet.empty = ColorSet.singleton c := by
    rcases hmode with hset | hadd | haddD
    · rw [apply_set_empty m hset hnoRem, hcols]
    · rw [apply_add_empty m (Or.inl hadd) hnoRem, hcols]
    · rw [apply_add_empty m (Or.inr haddD) hnoRem, hcols]
  rw [heq]
  have hnotCl : (ColorSet.singleton c).isColorless = false := by
    cases c <;> rfl
  have hcont : (ColorSet.singleton c).contains c = true := by
    cases c <;> rfl
  exact ⟨rfl, hnotCl, ColorSet.singleton_monocolored c, hcont⟩

/-- CR 613.3 / 613.1e / 702.114a: A Layer-5 color-removal modification with empty `colors`
applied to a devoid object (`ColorSet.empty`) leaves it `ColorSet.empty`. -/
theorem apply_empty_colors_preserves_empty (m : ColorSetMod)
    (hcols : m.colors = ColorSet.empty) :
    m.apply ColorSet.empty = ColorSet.empty := by
  unfold ColorSetMod.apply
  cases m.mode <;>
    simp [hcols, colorSet_union_empty_left, colorSet_diff_empty_left]

end ColorSetMod

end Mtg.Engine
