import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.TypeLine
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.73 Changeling Rule Proofs (`Mtg.Engine.Proofs.RulesChangeling`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.73
(Changeling)** (which consists solely of **CR 702.73a**) and its interactions
with CR 101.2, CR 113.6a, CR 113.7a, CR 122.1b, CR 205.3d, CR 205.3m, CR 305.7,
CR 308.2, CR 604.3, CR 612.2 / 613.1c, CR 613.1a/d/f, CR 613.3, CR 702.103b,
CR 702.178b, and CR 708.2a:

- **CR 702.73a / 604.3 / 612.2 / 613.1c** (characteristic-defining ability AST,
  canonical Oracle name, `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?`,
  tag matching, `KeywordAbility.expand Keyword.changeling` expanding exclusively
  to the `.characteristicDefining .allCreatureTypes` CDA static ability with
  `ExpandedKeyword.hasChangelingCda = true` and zero triggered/activated/special/
  spell components, Layer-3 text-change invariance of `Keyword.changeling`,
  `.characteristicDefining .allCreatureTypes`, and keyword arrays, and LKI
  `EventObject.hasSimpleKeyword ... .changeling` / `EventObject.toCardDef`
  consistency)
- **Engine non-cumulative keyword deduplication** (`SimpleKeyword.isCumulative = false`,
  `KeywordAbility.add`/`merge`/`mergeAll` deduplication,
  `countSimple ... .changeling ≤ 1` preservation, and end-to-end Layer-6
  `currentKeywords_changeling_count_le_one` / `currentKeywords_changeling_count`
  whenever the base card or LKI snapshot has at most one printed changeling
  instance; note that CR 702.73 consists solely of CR 702.73a with no separate
  redundancy subrule—these lemmas formalize the engine's non-cumulative
  keyword-list deduplication under `SimpleKeyword.isCumulative`'s default `false`
  arm)
- **CR 122.1b** (absence of changeling keyword counters:
  `CounterKind.grantedKeyword?_ne_changeling`,
  `keywordCounterAbilities_hasChangeling_false`, and
  `keywordCounterAbilities_changeling_count_zero`)
- **CR 702.73a / 604.3 / 113.6a / 113.7a / 101.2 / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (all-zone function scope `keywordFunctionsInZone zk Keyword.changeling = true`
  for every `zk : ZoneKind`, zero expanded triggers,
  `resolveProtectionKeywords` and `baseKeywordsWithCounters` characterizations
  for LKI snapshots, face-down objects, and face-up objects,
  `hasChangeling_lkiSnapshot`, `mkLayer6InitState` masked/face-up/count bounds,
  `applyLayer6Removal` — removal by `.all` and `.loseKeywords` containing
  `Keyword.changeling`, preservation under `.loseIndestructible` and
  `.loseKeywords` omitting `Keyword.changeling`, and count monotonicity —
  `applyLayer6Entry`,
  `finalizeLayer6State`, `evalLayer6Loop` / `runLayer6Entries` / `evalLayer6Aux`,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` agreement on
  both `EventObject.changeling` and `EventObject.hasSimpleKeyword .changeling`)
- **CR 702.73a / 205.3d / 205.3m / 308.2** (exact completeness of
  `CardSubtype.allCreatureSubtypes` — `s ∈ CardSubtype.allCreatureSubtypes ↔
  s.Valid ∧ s.isCreatureType = true` — and outside-the-game `CardDef.hasSubtype`
  theorems showing that creature and kindred `CardDef`s with changeling possess
  every creature subtype and no extra noncreature subtype, while non-creature,
  non-kindred `CardDef`s gain no creature subtypes per CR 205.3d)
- **CR 702.73a / 604.3 / 113.6a / 205.3d / 308.2 / 702.103b / 708.2a** (all
  non-battlefield zones — `.hand`, `.library`, `.graveyard`, `.stack`, `.exile`,
  `.command`, `.ante`, and `.outside` — in `Game.evalLayer4NonBattlefield`,
  `Game.subtypes`, `Game.hasSubtype`, and `Game.faceCdaBase`: every valid
  creature subtype is present on a face-up creature or kindred object with
  changeling or `.characteristicDefining .allCreatureTypes`, no extra
  noncreature subtypes are added, non-creature non-kindred objects including
  non-kindred Bestow Auras retain no creature subtypes per CR 205.3d / 702.103b,
  and face-down masking suppresses changeling on the stack per CR 708.2a)
- **CR 702.73a / 604.3 / 613.1d / 613.1f / 613.3 / 205.3d / 308.2 / 708.2a**
  (battlefield Layer-4 evaluation in `Game.evalLayer4Full`, `Game.subtypes`, and
  `Game.hasSubtype`: face-down permanent masking suppresses changeling per
  CR 708.2a; face-up creature/kindred permanents with changeling carry every
  valid creature subtype and no extra noncreature subtype when no overriding
  Layer-4 type-changing effect applies; CR 613.1d vs. CR 613.1f independence
  proving that appending a Layer-6 ability-removal continuous effect such as
  `AbilityRemoval.all` or `AbilityRemoval.loseKeywords #[Keyword.changeling]`
  to `g.activeEffects` leaves `g.evalLayer4Full o`, `g.subtypes o`, and
  `g.hasSubtype o s` unchanged when `g.activeEffects` carries no Layer 1–4
  effects — and showing via `TypeSetMod.apply` that later Layer-4 effects with
  `removeAllCreatureTypes = true` apply after changeling's Layer-4 CDA per
  CR 613.3 and can strip all creature subtypes, while subtype-preserving
  Layer-4 additions preserve every changeling creature type).

Note on outside-the-game deck-predicate scope: `CardDef.hasSubtype` and
`Game.evalLayer4NonBattlefield` (for `Zone.outside` and every other
non-battlefield zone) directly model CR 702.73a's `"even outside the game"`
clause, whereas `Deck.cardMatchesDeckPred` in `Deck.lean` (used for Commander
`RulebreakerSpec` subtype predicates) checks printed `c.subtypes.contains s`
rather than `c.hasSubtype s`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqCardSubtypeCh : LawfulBEq CardSubtype where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg CardSubtype.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk id => exact beq_self_eq_true id

private theorem cardType_ofNat_ctorIdxCh (t : CardType) : CardType.ofNat t.ctorIdx = t := by
  cases t <;> rfl

private local instance instLawfulBEqCardTypeCh : LawfulBEq CardType where
  eq_of_beq {a b} h := by
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp h
    have h1 := congrArg CardType.ofNat hidx
    rw [cardType_ofNat_ctorIdxCh, cardType_ofNat_ctorIdxCh] at h1
    exact h1
  rfl {a} := beq_self_eq_true a.ctorIdx

private theorem subtypeCategory_ofNat_ctorIdxCh (c : SubtypeCategory) :
    SubtypeCategory.ofNat c.ctorIdx = c := by
  cases c <;> rfl

private local instance instLawfulBEqSubtypeCategoryCh : LawfulBEq SubtypeCategory where
  eq_of_beq {a b} h := by
    have hidx : a.ctorIdx = b.ctorIdx := beq_iff_eq.mp h
    have h1 := congrArg SubtypeCategory.ofNat hidx
    rw [subtypeCategory_ofNat_ctorIdxCh, subtypeCategory_ofNat_ctorIdxCh] at h1
    exact h1
  rfl {a} := beq_self_eq_true a.ctorIdx

private local instance instLawfulBEqPlayerIdCh : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqZoneCh : LawfulBEq Zone where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;>
      first
      | rfl
      | cases h
      | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | hand p | library p | graveyard p | outside p => exact beq_self_eq_true p
    | _ => rfl

/-! ### Private `BEq`, `CardSubtype`, String & Array Helpers for `Keyword.changeling` -/

private theorem simpleKeyword_beq_changeling_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.changeling) = true ↔ sk = .changeling :=
  simpleKeyword_beq_iff sk .changeling

private theorem keyword_beq_changeling_iff (k : KeywordAbility) :
    (k == Keyword.changeling) = true ↔ k = Keyword.changeling :=
  keyword_beq_simple_iff k .changeling

private theorem hasChangeling_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasChangeling ks = ks.toList.any (· == Keyword.changeling) :=
  KeywordAbility.hasSimple_eq_any_list ks .changeling

private theorem hasChangeling_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasChangeling (a.push k) =
      (KeywordAbility.hasChangeling a || (k == Keyword.changeling)) :=
  KeywordAbility.hasSimple_push a k .changeling

private theorem list_foldl_pushDedup_mem {α : Type} [BEq α] [LawfulBEq α]
    (elems : List α) (acc : Array α) (x : α) :
    x ∈ elems.foldl (fun a y => if a.contains y then a else a.push y) acc ↔
      x ∈ acc ∨ x ∈ elems := by
  induction elems generalizing acc with
  | nil => simp
  | cons y rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hcont : acc.contains y = true
    · simp only [hcont, ↓reduceIte]
      have hyMem : y ∈ acc := Array.contains_iff_mem.mp hcont
      constructor
      · rintro (hx | hx)
        · exact Or.inl hx
        · exact Or.inr (Or.inr hx)
      · rintro (hx | rfl | hx)
        · exact Or.inl hx
        · exact Or.inl hyMem
        · exact Or.inr hx
    · simp only [hcont, Bool.false_eq_true, ↓reduceIte, Array.mem_push]
      constructor
      · rintro ((hx | rfl) | hx)
        · exact Or.inl hx
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hx)
      · rintro (hx | rfl | hx)
        · exact Or.inl (Or.inl hx)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hx

private theorem array_foldl_pushDedup_mem {α : Type} [BEq α] [LawfulBEq α]
    (acc elems : Array α) (x : α) :
    x ∈ elems.foldl (fun a y => if a.contains y then a else a.push y) acc ↔
      x ∈ acc ∨ x ∈ elems := by
  rw [← Array.foldl_toList, list_foldl_pushDedup_mem, Array.mem_toList_iff]

/-! ### 1. CR 702.73a / 604.3 / 612.2 / 613.1c — AST, Canonical Name, Tag Matching, CDA Expansion & Layer 3 -/

namespace SimpleKeyword

/-- CR 702.73a: Canonical Oracle text name of `SimpleKeyword.changeling`. -/
theorem changeling_oracleName :
    SimpleKeyword.changeling.oracleName = "changeling" := rfl

/-- CR 702.73a: `SimpleKeyword.changeling` belongs to `SimpleKeyword.all`. -/
theorem changeling_mem_all : SimpleKeyword.changeling ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all .changeling

/-- CR 702.73a: `SimpleKeyword.ofName?` parses `"changeling"` to `some .changeling`. -/
theorem changeling_ofName? :
    SimpleKeyword.ofName? "changeling" = some .changeling := by
  unfold SimpleKeyword.ofName?
  have htr : "changeling".trimAscii.copy = "changeling" :=
    trimAscii_copy_eq_self_of_no_ws "changeling" (by decide)
  have hlow : "changeling".map Char.toLower = "changeling" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.73a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Changeling"` to
`some .changeling`. -/
theorem changeling_ofName?_title :
    SimpleKeyword.ofName? "Changeling" = some .changeling := by
  unfold SimpleKeyword.ofName?
  have htr : "Changeling".trimAscii.copy = "Changeling" :=
    trimAscii_copy_eq_self_of_no_ws "Changeling" (by decide)
  have hlow : "Changeling".map Char.toLower = "changeling" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- Engine non-cumulative keyword deduplication: `SimpleKeyword.changeling.isCumulative = false`. -/
theorem changeling_not_cumulative :
    SimpleKeyword.changeling.isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.73a: Layer-3 text-changing effects leave `Keyword.changeling`
unchanged. -/
theorem applyTextChanges_changeling (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.changeling = Keyword.changeling :=
  applyTextChanges_simple .changeling tcs

/-- CR 612.2 / 613.1c / 702.73a: Layer-3 text-changing effects leave the Changeling CDA spec
`CdaSpec.allCreatureTypes` unchanged (`"every creature type"` contains no specific
creature-type word). -/
theorem applyTextChanges_cda_allCreatureTypes (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CdaSpec.allCreatureTypes =
      CdaSpec.allCreatureTypes := by
  change (if tcs.isEmpty then CdaSpec.allCreatureTypes else _) = CdaSpec.allCreatureTypes
  split <;> rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.73a: `KeywordAbility.ofSimpleName?` parses `"changeling"` to
`some Keyword.changeling`. -/
theorem ofSimpleName?_changeling :
    KeywordAbility.ofSimpleName? "changeling" = some Keyword.changeling := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "changeling".trimAscii.copy = "changeling" :=
    trimAscii_copy_eq_self_of_no_ws "changeling" (by decide)
  have hlow : "changeling".map Char.toLower = "changeling" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.changeling_ofName?]
  rfl

/-- CR 702.73a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Changeling"` to
`some Keyword.changeling`. -/
theorem ofSimpleName?_changeling_title :
    KeywordAbility.ofSimpleName? "Changeling" = some Keyword.changeling := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Changeling".trimAscii.copy = "Changeling" :=
    trimAscii_copy_eq_self_of_no_ws "Changeling" (by decide)
  have hlow : "Changeling".map Char.toLower = "changeling" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.changeling_ofName?]
  rfl

/-- CR 702.73a: `Keyword.changeling` matches the simple keyword tag `.simple sk` if and only if
`sk = .changeling`. -/
theorem matchesTag_changeling_simple_iff (sk : SimpleKeyword) :
    Keyword.changeling.matchesTag (.simple sk) = true ↔ sk = .changeling :=
  matchesTag_simple_simple_iff .changeling sk

/-- CR 702.73a: `Keyword.changeling` never matches any parameterized keyword tag. -/
theorem matchesTag_changeling_param (pt : ParamKeywordTag) :
    Keyword.changeling.matchesTag (.param pt) = false :=
  matchesTag_simple_param .changeling (by decide) pt

/-- CR 702.73a: A keyword `kw` matches `.simple .changeling` if and only if
`kw = Keyword.changeling`. -/
theorem matchesTag_eq_simple_changeling_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple .changeling) = true ↔ kw = Keyword.changeling := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.changeling) = true ↔
      KeywordAbility.simple sk = Keyword.changeling
    rw [simpleKeyword_beq_changeling_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.73a: `KeywordAbility.hasTag ks (.simple .changeling)` agrees with
`KeywordAbility.hasChangeling ks`. -/
theorem hasTag_changeling_eq_hasChangeling (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple .changeling) = KeywordAbility.hasChangeling ks := by
  unfold KeywordAbility.hasTag
  rw [hasChangeling_eq_any_list, ← Array.any_toList]
  have hfun : (fun k : KeywordAbility => k.matchesTag (.simple .changeling)) =
      (fun k : KeywordAbility => k == Keyword.changeling) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_changeling_iff k).trans (keyword_beq_changeling_iff k).symm)
  exact congrArg (List.any ks.toList) hfun

/-- CR 702.73a / 604.3: Changeling expands exclusively to the characteristic-defining static
ability `.characteristicDefining .allCreatureTypes` (`"This object is every creature type"`),
with no triggered abilities, activated abilities, special actions, or spell instructions. -/
theorem expand_changeling :
    KeywordAbility.expand Keyword.changeling =
      { staticAbilities := #[.characteristicDefining .allCreatureTypes] } := rfl

/-- CR 702.73a / 604.3: `ExpandedKeyword.hasChangelingCda` recognizes the expansion of
`Keyword.changeling`. -/
theorem expand_changeling_hasChangelingCda :
    (KeywordAbility.expand Keyword.changeling).hasChangelingCda = true := by
  unfold ExpandedKeyword.hasChangelingCda; rw [← Array.any_toList]; rfl

/-- CR 702.73a / 604.3: Expanding `Keyword.changeling` produces no triggered abilities,
activated abilities, special actions, or spell instructions. -/
theorem expand_changeling_nonStatic_empty :
    (KeywordAbility.expand Keyword.changeling).triggeredAbilities = #[] ∧
    (KeywordAbility.expand Keyword.changeling).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.changeling).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.changeling).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.73a: Layer-3 text-changing effects neither add nor remove
changeling from any keyword array. -/
theorem hasChangeling_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasChangeling (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasChangeling ks :=
  hasSimple_applyTextChanges .changeling tcs ks

/-- CR 612.2 / 613.1c / 702.73a: Layer-3 text-changing effects preserve the exact number of
changeling instances in any keyword array. -/
theorem countSimple_applyTextChanges_changeling (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) .changeling =
      KeywordAbility.countSimple ks .changeling :=
  countSimple_applyTextChanges .changeling tcs ks

end KeywordAbility

/-! ### 2. Engine Non-Cumulative Keyword Deduplication for Changeling -/

namespace Keyword

/-- Engine non-cumulative keyword deduplication: `Keyword.changeling.isCumulative = false`. -/
theorem changeling_not_cumulative : Keyword.changeling.isCumulative = false := rfl

end Keyword

namespace KeywordAbility

/-- `KeywordAbility.hasChangeling ks = true` iff `Keyword.changeling ∈ ks`. -/
theorem hasChangeling_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasChangeling ks = true ↔ Keyword.changeling ∈ ks :=
  hasSimple_iff_mem .changeling ks

/-- `countSimple ks .changeling > 0` iff `KeywordAbility.hasChangeling ks = true`. -/
theorem countSimple_changeling_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks .changeling ↔
      KeywordAbility.hasChangeling ks = true :=
  countSimple_pos_iff .changeling ks

/-- Engine non-cumulative keyword deduplication: adding `Keyword.changeling` to a keyword array
that already contains changeling is a no-op. -/
theorem add_changeling_of_hasChangeling {ks : Array KeywordAbility}
    (h : KeywordAbility.hasChangeling ks = true) :
    KeywordAbility.add ks Keyword.changeling = ks :=
  add_simple_of_hasSimple .changeling rfl h

/-- Engine non-cumulative keyword deduplication: adding `Keyword.changeling` twice equals adding
it once. -/
theorem add_changeling_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.changeling) Keyword.changeling =
      KeywordAbility.add ks Keyword.changeling := by
  apply add_changeling_of_hasChangeling
  unfold add
  by_cases h : ks.contains Keyword.changeling = true
  · simp [Keyword.changeling_not_cumulative, h]; exact h
  · simp only [Keyword.changeling_not_cumulative, h, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact (hasChangeling_iff_mem _).mpr (Array.mem_push_self)

/-- Adding `Keyword.changeling` guarantees `hasChangeling = true`. -/
theorem add_changeling_hasChangeling (ks : Array KeywordAbility) :
    KeywordAbility.hasChangeling (KeywordAbility.add ks Keyword.changeling) = true :=
  add_simple_hasSimple .changeling rfl ks

/-- Adding any keyword `k` to `ks` results in `hasChangeling = true` iff `ks` already had
changeling or `k = Keyword.changeling`. -/
theorem add_hasChangeling_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasChangeling (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasChangeling ks = true ∨ k = Keyword.changeling :=
  add_hasSimple_iff .changeling ks k

/-- Engine non-cumulative keyword deduplication: merging two singleton `#[Keyword.changeling]`
arrays collapses to a single `#[Keyword.changeling]` entry. -/
theorem merge_changeling_dup :
    KeywordAbility.merge #[Keyword.changeling] #[Keyword.changeling] =
      #[Keyword.changeling] :=
  merge_simple_dup .changeling rfl

/-- Engine non-cumulative keyword deduplication: merging `#[Keyword.changeling]` into any keyword
array that already has changeling leaves it completely unchanged. -/
theorem merge_changeling_of_hasChangeling {ks : Array KeywordAbility}
    (h : KeywordAbility.hasChangeling ks = true) :
    KeywordAbility.merge ks #[Keyword.changeling] = ks :=
  merge_simple_of_hasSimple .changeling rfl h

/-- `KeywordAbility.merge a b` has changeling iff either `a` or `b` has changeling. -/
theorem merge_hasChangeling_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasChangeling (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasChangeling a = true ∨ KeywordAbility.hasChangeling b = true :=
  merge_hasSimple_iff .changeling a b

/-- Engine non-cumulative keyword deduplication: adding `Keyword.changeling` to a keyword array
with at most one changeling entry yields exact count `1`. -/
theorem countSimple_add_changeling_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks .changeling ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.changeling) .changeling = 1 :=
  countSimple_add_simple_of_le_one .changeling rfl hle

/-- Engine non-cumulative keyword deduplication: adding any keyword `k` preserves
`countSimple ks .changeling ≤ 1`. -/
theorem countSimple_add_changeling_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks .changeling ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) .changeling ≤ 1 :=
  countSimple_add_le_one .changeling rfl ks k hle

/-- Engine non-cumulative keyword deduplication: merging any keyword array `b` into `a` preserves
`countSimple ... .changeling ≤ 1`, even if `b` contains repeated changeling entries. -/
theorem countSimple_merge_changeling_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a .changeling ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) .changeling ≤ 1 :=
  countSimple_merge_le_one .changeling rfl a b hle

/-- `KeywordAbility.mergeAll kss` has changeling iff some input array in `kss` has
changeling. -/
theorem mergeAll_hasChangeling_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasChangeling (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasChangeling ks = true :=
  mergeAll_hasSimple_iff .changeling kss

/-- Engine non-cumulative keyword deduplication: `KeywordAbility.mergeAll kss` unconditionally
contains at most one `Keyword.changeling` entry, regardless of how many changeling entries
appear across `kss`. -/
theorem countSimple_mergeAll_changeling_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) .changeling ≤ 1 :=
  countSimple_mergeAll_le_one .changeling rfl kss

end KeywordAbility

namespace EventObject

/-- CR 702.73a / 113.7a: `EventObject.hasSimpleKeyword o .changeling` agrees with
`KeywordAbility.hasChangeling` on the snapshot's recorded `keywords` array. -/
theorem hasSimpleKeyword_changeling_eq_hasChangeling (o : EventObject) :
    o.hasSimpleKeyword .changeling = KeywordAbility.hasChangeling o.keywords := rfl

/-- CR 702.73a / 113.7a: `EventObject.hasSimpleKeyword o .changeling = true` if and only if
`Keyword.changeling ∈ o.keywords`. -/
theorem hasSimpleKeyword_changeling_iff_mem (o : EventObject) :
    o.hasSimpleKeyword .changeling = true ↔ Keyword.changeling ∈ o.keywords :=
  KeywordAbility.hasChangeling_iff_mem o.keywords

/-- CR 702.73a / 113.7a: When an `EventObject` has no `printed` override (`o.printed = none`),
synthesizing its `CardDef` via `EventObject.toCardDef` gives `changeling` iff either
`o.changeling = true` or `o.hasSimpleKeyword .changeling = true` (toxic injection never alters
changeling). -/
theorem hasSimpleKeyword_changeling_toCardDef_none (o : EventObject)
    (hnone : o.printed = none) :
    KeywordAbility.hasChangeling o.toCardDef.keywords =
      (o.changeling || o.hasSimpleKeyword .changeling) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasChangeling (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasChangeling kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasChangeling_push]
      change (KeywordAbility.hasChangeling kws || false) = KeywordAbility.hasChangeling kws
      exact Bool.or_false _
  have hbase :
      KeywordAbility.hasChangeling
        (if o.changeling then KeywordAbility.merge o.keywords #[Keyword.changeling]
         else o.keywords) = (o.changeling || KeywordAbility.hasChangeling o.keywords) := by
    cases o.changeling with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_or]
      apply (KeywordAbility.merge_hasChangeling_iff _ _).mpr
      exact Or.inr ((KeywordAbility.hasChangeling_iff_mem _).mpr (by simp))
  unfold toCardDef
  simp only [hnone]
  rw [htoxic, hbase]
  rfl

/-- CR 702.73a / 113.7a: When an `EventObject` carries `printed = some c`,
`o.toCardDef.keywords` has changeling iff `c.keywords` has changeling. -/
theorem hasSimpleKeyword_changeling_toCardDef_some (o : EventObject) (c : CardDef)
    (hsome : o.printed = some c) :
    KeywordAbility.hasChangeling o.toCardDef.keywords = KeywordAbility.hasChangeling c.keywords := by
  simp [toCardDef, hsome]

end EventObject

/-! ### 3. CR 122.1b — Absence of Changeling Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters (or any other `CounterKind`) grants
`Keyword.changeling`. -/
theorem grantedKeyword?_ne_changeling (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.changeling :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.changeling rfl

end CounterKind

namespace Game

/-- CR 122.1b: `keywordCounterAbilities o` never grants `Keyword.changeling` for any permanent
or counter configuration. -/
theorem keywordCounterAbilities_hasChangeling_false (o : GameObject) :
    KeywordAbility.hasChangeling (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false .changeling
    CounterKind.grantedKeyword?_ne_changeling o

/-- CR 122.1b: `keywordCounterAbilities o` always has `0` changeling instances. -/
theorem keywordCounterAbilities_changeling_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) .changeling = 0 :=
  keywordCounterAbilities_countSimple_zero .changeling
    CounterKind.grantedKeyword?_ne_changeling o

/-! ### 4. CR 702.73a / 604.3 / 113.6a / 113.7a / 101.2 / 305.7 / 613.1a,c,f / 702.178b / 708.2a — All-Zone Scope & Layer 6 -/

/-- CR 702.73a / 604.3 / 113.6a / 702.178b: Unlike battlefield-only keywords,
`keywordFunctionsInZone` classifies `Keyword.changeling` as functioning in EVERY `ZoneKind`
(`battlefield`, `hand`, `library`, `graveyard`, `stack`, `exile`, `command`, `ante`, `outside`). -/
theorem keywordFunctionsInZone_changeling (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.changeling = true := by
  cases zk <;> rfl

/-- CR 702.73a: Any multiplicity of `Keyword.changeling` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_changeling_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.changeling) = #[] :=
  expandedKeywordTriggers_replicate_empty (KeywordAbility.simple .changeling) rfl n

/-- Resolving source-bound protection/hexproof keywords preserves
`KeywordAbility.hasChangeling`. -/
theorem resolveProtectionKeywords_hasChangeling (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasChangeling (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasChangeling ks :=
  resolveProtectionKeywords_hasSimple .changeling src ks dropUnchosen cmdId?

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.changeling`. -/
theorem resolveProtectionKeywords_countSimple_changeling (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple
        (resolveProtectionKeywords src ks dropUnchosen cmdId?) .changeling =
      KeywordAbility.countSimple ks .changeling :=
  resolveProtectionKeywords_countSimple .changeling src ks dropUnchosen cmdId?

/-- CR 113.7a / 702.73a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the
snapshot's recorded changeling status. -/
theorem baseKeywordsWithCounters_lki_hasChangeling (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasChangeling (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasChangeling o.printed.keywords :=
  baseKeywordsWithCounters_lki_hasSimple .changeling g o hlki

/-- CR 708.2a / 122.1b / 702.73a: A face-down masked non-LKI object has no changeling in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants
changeling). -/
theorem baseKeywordsWithCounters_faceDown_hasChangeling_false (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasChangeling (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasChangeling_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.73a: A face-up non-LKI object has changeling in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has changeling (regardless
of Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasChangeling (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasChangeling (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasChangeling (g.baseCard o).keywords :=
  baseKeywordsWithCounters_faceUp_hasSimple_noCounter .changeling
    CounterKind.grantedKeyword?_ne_changeling g o hlki hfd

/-- CR 113.7a / 702.73a: On an LKI snapshot, `Game.hasChangeling` evaluates directly to
`KeywordAbility.hasChangeling o.printed.keywords`. -/
theorem hasChangeling_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasChangeling o = KeywordAbility.hasChangeling o.printed.keywords :=
  hasSimpleKeyword_lkiSnapshot .changeling g o hlki

/-- CR 613.1f: `"loses all abilities"` (`AbilityRemoval.all`) removes changeling from Layer-6
keywords (note that Layer-4 subtypes already granted by changeling are unaffected; see
section 7). -/
theorem applyLayer6Removal_all_hasChangeling (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasChangeling (applyLayer6Removal trackKw isOnBf .all st).kw = false :=
  applyLayer6Removal_all_hasSimple .changeling trackKw isOnBf st

/-- CR 613.1f: `"loses indestructible"` (`AbilityRemoval.loseIndestructible`) leaves
changeling unchanged. -/
theorem applyLayer6Removal_loseIndestructible_preserves_changeling (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasChangeling
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasChangeling st.kw :=
  applyLayer6Removal_loseIndestructible_hasSimple .changeling (by decide) trackKw isOnBf st

/-- CR 613.1f: `"loses [keywords]"` removes changeling from Layer-6 keywords when
`Keyword.changeling ∈ ks`. -/
theorem applyLayer6Removal_loseChangeling_in_loseKeywords (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hmem : Keyword.changeling ∈ ks) :
    KeywordAbility.hasChangeling
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false :=
  applyLayer6Removal_loseSimple_hasSimple .changeling isOnBf ks st hmem

/-- CR 613.1f: `"loses [keywords]"` leaves changeling untouched when
`Keyword.changeling ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_changeling (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hnot : Keyword.changeling ∉ ks) :
    KeywordAbility.hasChangeling
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasChangeling st.kw :=
  applyLayer6Removal_loseKeywords_preserves_simple .changeling trackKw isOnBf ks st hnot

/-- CR 613.1f: Layer-6 ability removals never increase the count of changeling instances. -/
theorem applyLayer6Removal_countSimple_changeling_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw .changeling ≤
      KeywordAbility.countSimple st.kw .changeling :=
  applyLayer6Removal_countSimple_le .changeling trackKw isOnBf rem st

/-- CR 613.1f: Any Layer-6 entry whose `addKw` contains changeling grants changeling to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with
`trackKw = true`). -/
theorem applyLayer6Entry_hasChangeling_of_addChangeling (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasChangeling e.addKw = true) :
    KeywordAbility.hasChangeling
        (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true :=
  applyLayer6Entry_hasSimple_of_addSimple .changeling mode isOnBf tsOf cur e hadd

/-- CR 613.1f (engine non-cumulative keyword deduplication): Applying any Layer-6 entry
preserves the `countSimple ... .changeling ≤ 1` deduplication bound. -/
theorem applyLayer6Entry_countSimple_changeling_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw .changeling ≤ 1) :
    KeywordAbility.countSimple
        (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw .changeling ≤ 1 :=
  applyLayer6Entry_countSimple_le_one .changeling rfl mode trackKw isOnBf tsOf cur e hle

/-- CR 613.1f: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasChangeling`. -/
theorem evalLayer6Fast_hasChangeling_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasChangeling (g.evalLayer6Fast o).kw =
      KeywordAbility.hasChangeling (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasChangeling (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed changeling. -/
theorem mkLayer6InitState_masked_hasChangeling (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasChangeling
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
  mkLayer6InitState_masked_hasSimple .changeling mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics initBaseTs

/-- CR 613.1a,c,f: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasChangeling bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasChangeling (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasChangeling
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasChangeling bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasChangeling]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasChangeling_applyTextChanges]

/-- CR 613.1f (engine non-cumulative keyword deduplication): `mkLayer6InitState` produces at
most as many changeling entries as the evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_changeling_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw .changeling ≤
      KeywordAbility.countSimple bc.keywords .changeling :=
  mkLayer6InitState_countSimple_le .changeling mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics isMaskedOrStripped initBaseTs

/-- CR 101.2 / 613.1f: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of changeling entries. -/
theorem finalizeLayer6State_countSimple_changeling_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
        .changeling ≤
      KeywordAbility.countSimple st.kw .changeling :=
  finalizeLayer6State_countSimple_le .changeling g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st

/-- CR 613.1f (engine non-cumulative keyword deduplication): The Layer-6 dependency/timestamp
fixpoint loop `evalLayer6Loop` preserves `countSimple ... .changeling ≤ 1` across arbitrary
numbers of grants, counters, and removals. -/
theorem evalLayer6Loop_countSimple_changeling_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw .changeling ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      .changeling ≤ 1 :=
  evalLayer6Loop_countSimple_le_one .changeling rfl mode trackKw isOnBf tsOf entryApplies fuel rem cur hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): `runLayer6Entries` preserves
`countSimple ... .changeling ≤ 1` whenever `initState` has at most one changeling entry and
`finalize` does not increase changeling count. -/
theorem runLayer6Entries_countSimple_changeling_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw .changeling ≤
      KeywordAbility.countSimple s.kw .changeling)
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw .changeling ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw .changeling ≤ 1 :=
  runLayer6Entries_countSimple_le_one .changeling rfl needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies finalize hfin pending initState hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): Full Layer-6 evaluation
(`evalLayer6Aux`) produces at most one changeling entry on any object whose base card (or LKI
snapshot) has at most one printed changeling entry (`hle`), regardless of Auras, Equipment,
static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_changeling_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .changeling ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      .changeling ≤ 1 :=
  evalLayer6Aux_countSimple_le_one .changeling rfl g needStaticsTs mode fuel o hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): `Game.evalLayer6Fast g o` contains
at most one `Keyword.changeling` entry whenever `o`'s base card (or LKI snapshot) has at most
one printed changeling entry (`hle`). -/
theorem evalLayer6Fast_changeling_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .changeling ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw .changeling ≤ 1 :=
  evalLayer6Fast_countSimple_le_one .changeling rfl g o hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): `Game.evalLayer6 g o` contains at
most one `Keyword.changeling` entry whenever `o`'s base card (or LKI snapshot) has at most one
printed changeling entry (`hle`). -/
theorem evalLayer6_changeling_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .changeling ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw .changeling ≤ 1 :=
  evalLayer6_countSimple_le_one .changeling rfl g o hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): `Game.currentKeywords g o` contains
at most one `Keyword.changeling` entry whenever `o`'s base card (or LKI snapshot) has at most
one printed changeling entry (`hle`). -/
theorem currentKeywords_changeling_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .changeling ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .changeling ≤ 1 :=
  currentKeywords_countSimple_le_one .changeling rfl g o hle

/-- CR 613.1f (engine non-cumulative keyword deduplication): Exact changeling count in
`Game.currentKeywords g o` (`1` if `g.hasChangeling o = true` and `0` if
`g.hasChangeling o = false`) whenever `o`'s base card (or LKI snapshot) has at most one
printed changeling entry (`hle`). -/
theorem currentKeywords_changeling_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      .changeling ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) .changeling =
      if g.hasChangeling o then 1 else 0 :=
  currentKeywords_countSimple .changeling rfl g o hle

/-- CR 113.7a / 613.1f: `Game.snapshot g o` records the exact Layer-6 changeling status of `o`
in both `EventObject.hasSimpleKeyword .changeling` and `EventObject.changeling`. -/
theorem snapshot_hasChangeling_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .changeling =
      KeywordAbility.hasChangeling (g.evalLayer6Fast o).kw :=
  rfl

/-- CR 113.7a / 613.1f: `(g.snapshot o).changeling` agrees with
`(g.snapshot o).hasSimpleKeyword .changeling` and `(g.evalLayer6Fast o).kw`. -/
theorem snapshot_changeling_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).changeling = KeywordAbility.hasChangeling (g.evalLayer6Fast o).kw :=
  rfl

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.hasSimpleKeyword .changeling`. -/
theorem snapshot_hasChangeling_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword .changeling =
      KeywordAbility.hasChangeling (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasChangeling_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `EventObject.changeling`. -/
theorem snapshot_changeling_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).changeling = KeywordAbility.hasChangeling (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasChangeling_eq_evalLayer6 g o

end Game

/-! ### 5. CR 702.73a / 205.3d / 205.3m / 308.2 — `allCreatureSubtypes` Completeness & Outside-the-Game `CardDef.hasSubtype` -/

namespace CardSubtype

/-- CR 205.3m / 702.73a: `CardSubtype.allCreatureSubtypes` contains a subtype `s` if and only
if `s` is a valid interned subtype (`s.Valid`) whose category is `.creature`
(`s.isCreatureType = true`). -/
theorem mem_allCreatureSubtypes_iff (s : CardSubtype) :
    s ∈ CardSubtype.allCreatureSubtypes ↔ s.Valid ∧ s.isCreatureType = true := by
  constructor
  · intro hmem
    have hvalid : s.Valid := allCreatureSubtypes_valid s hmem
    unfold allCreatureSubtypes at hmem
    rw [Array.mem_filterMap] at hmem
    rcases hmem with ⟨e, he, hcond⟩
    split at hcond
    · next hkind =>
      cases hcond
      rcases Array.mem_iff_getElem.mp he with ⟨i, hi, hget⟩
      have hid : subtypeEntries[i].subtype.id.toNat = i := subtypeEntries_id_eq i hi
      have hsid : e.subtype.id.toNat = i := by rw [← hget]; exact hid
      have hentry : e.subtype.entry hvalid = e := by
        unfold CardSubtype.entry
        simp only [hsid]
        exact hget
      have hcr : e.subtype.isCreatureType = true := by
        unfold isCreatureType kind
        simp only [hvalid, ↓reduceDIte, hentry]
        exact hkind
      exact ⟨hvalid, hcr⟩
    · cases hcond
  · rintro ⟨hvalid, hcr⟩
    unfold allCreatureSubtypes
    rw [Array.mem_filterMap]
    let i := s.id.toNat
    have hi : i < subtypeEntries.size := hvalid
    refine ⟨subtypeEntries[i], Array.getElem_mem hi, ?_⟩
    have hkind : (subtypeEntries[i].kind == .creature) = true := by
      unfold isCreatureType kind entry at hcr
      simp only [hvalid, ↓reduceDIte] at hcr
      exact hcr
    have hsubEq : subtypeEntries[i].subtype = s := by
      cases s with
      | mk sid =>
        have hnat : subtypeEntries[i].subtype.id.toNat = sid.toNat := subtypeEntries_id_eq i hi
        exact congrArg CardSubtype.mk (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hnat))
    simp only [hkind, ↓reduceIte, hsubEq]

/-- CR 205.3m / 702.73a: `CardSubtype.allCreatureSubtypes.contains s = true` iff
`s.Valid ∧ s.isCreatureType = true`. -/
theorem allCreatureSubtypes_contains_iff (s : CardSubtype) :
    CardSubtype.allCreatureSubtypes.contains s = true ↔ s.Valid ∧ s.isCreatureType = true := by
  rw [Array.contains_iff_mem]
  exact mem_allCreatureSubtypes_iff s

/-- CR 205.3m: Every member of `CardSubtype.allCreatureSubtypes` is a creature type. -/
theorem isCreatureType_of_mem_allCreatureSubtypes {s : CardSubtype}
    (h : s ∈ CardSubtype.allCreatureSubtypes) :
    s.isCreatureType = true :=
  ((mem_allCreatureSubtypes_iff s).mp h).2

/-- CR 205.3m: No member of `CardSubtype.allCreatureSubtypes` is a noncreature subtype. -/
theorem isNoncreature_false_of_mem_allCreatureSubtypes {s : CardSubtype}
    (h : s ∈ CardSubtype.allCreatureSubtypes) :
    s.isNoncreature = false := by
  rw [isNoncreature_eq_not_isCreatureType, isCreatureType_of_mem_allCreatureSubtypes h]
  rfl

end CardSubtype

namespace CardDef

/-- CR 702.73a / 205.3m: Outside the game (on a standalone `CardDef`), any creature card with
changeling has every creature subtype. -/
theorem hasSubtype_of_changeling_creature (c : CardDef) (s : CardSubtype)
    (hch : KeywordAbility.hasChangeling c.keywords = true)
    (hcr : c.hasType .creature = true)
    (hs : s.isCreatureType = true) :
    c.hasSubtype s = true := by
  unfold CardDef.hasSubtype
  rw [CardSubtype.isNoncreature_eq_not_isCreatureType, hs, hch, hcr]
  simp

/-- CR 702.73a / 205.3m / 308.2: Outside the game (on a standalone `CardDef`), any kindred card
with changeling has every creature subtype. -/
theorem hasSubtype_of_changeling_kindred (c : CardDef) (s : CardSubtype)
    (hch : KeywordAbility.hasChangeling c.keywords = true)
    (hkin : c.hasType .kindred = true)
    (hs : s.isCreatureType = true) :
    c.hasSubtype s = true := by
  unfold CardDef.hasSubtype
  rw [CardSubtype.isNoncreature_eq_not_isCreatureType, hs, hch, hkin]
  simp

/-- CR 702.73a / 205.3d: Changeling never grants noncreature subtypes (e.g., land, artifact, or
enchantment subtypes) to a `CardDef`; `c.hasSubtype s` reduces to printed `c.subtypes`. -/
theorem hasSubtype_changeling_noncreature_subtype_iff (c : CardDef) (s : CardSubtype)
    (hs : s.isNoncreature = true) :
    c.hasSubtype s = c.subtypes.any (· == s) := by
  unfold CardDef.hasSubtype
  simp [hs]

/-- CR 205.3d / 702.73a: A card that is neither a creature nor a kindred cannot gain creature
subtypes from changeling; `c.hasSubtype s` reduces to printed `c.subtypes`. -/
theorem hasSubtype_changeling_noncreature_nonkindred_iff (c : CardDef) (s : CardSubtype)
    (hnc : c.hasType .creature = false)
    (hnk : c.hasType .kindred = false) :
    c.hasSubtype s = c.subtypes.any (· == s) := by
  unfold CardDef.hasSubtype
  simp [hnc, hnk]

/-- CR 702.73a / 205.3d / 205.3m / 308.2: Exact subtype characterization for a `CardDef` with
changeling: `c.hasSubtype s = true` iff `s` is printed on `c`, or `c` is a creature or kindred
card and `s` is a creature subtype. -/
theorem hasSubtype_changeling_iff (c : CardDef) (s : CardSubtype)
    (hch : KeywordAbility.hasChangeling c.keywords = true) :
    c.hasSubtype s = true ↔
      s ∈ c.subtypes ∨
        ((c.hasType .creature = true ∨ c.hasType .kindred = true) ∧ s.isCreatureType = true) := by
  unfold CardDef.hasSubtype
  rw [hch, CardSubtype.isNoncreature_eq_not_isCreatureType]
  simp only [Bool.or_eq_true, Bool.true_and, Bool.and_eq_true, Bool.not_not,
    Array.any_eq_true, beq_iff_eq]
  constructor
  · rintro (⟨i, hi, hget⟩ | h)
    · exact Or.inl (hget ▸ Array.getElem_mem hi)
    · exact Or.inr h
  · rintro (hmem | h)
    · rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, hget⟩
      exact Or.inl ⟨i, hi, hget⟩
    · exact Or.inr h

end CardDef

/-! ### 6. CR 702.73a / 604.3 / 113.6a / 205.3d / 308.2 / 702.103b / 708.2a — All Non-Battlefield Zones -/

namespace Game

private theorem cardDef_hasSimpleKeyword_changeling_iff (c : CardDef) :
    c.hasSimpleKeyword .changeling = KeywordAbility.hasChangeling c.keywords := rfl

private theorem mem_if_pushDedup {α : Type} [BEq α] [LawfulBEq α]
    (cond : Bool) (acc elems : Array α) (x : α) (hx : x ∈ acc) :
    x ∈ (if cond = true then elems.foldl (fun a y => if a.contains y then a else a.push y) acc else acc) := by
  cases cond
  · exact hx
  · exact (array_foldl_pushDedup_mem acc elems x).mpr (Or.inl hx)

/-- CR 702.73a / 604.3 / 113.6a / 205.3m / 308.2: In any non-battlefield zone (`hand`,
`library`, `graveyard`, `stack`, `exile`, `command`, `ante`, or `outside`), an unmasked object
whose Layer-1 base card has `Keyword.changeling` and whose Layer-4 non-battlefield types
include `.creature` or `.kindred` has EVERY valid creature subtype `s` in
`Game.evalLayer4NonBattlefield`. -/
theorem evalLayer4NonBattlefield_mem_of_changeling (g : Game) (o : GameObject)
    (s : CardSubtype)
    (hfd : isFaceDownMasked o = false)
    (hch : (g.baseCard o).hasSimpleKeyword .changeling = true)
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true)
    (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    s ∈ (g.evalLayer4NonBattlefield o).subtypes := by
  unfold evalLayer4NonBattlefield at htype ⊢
  cases hbest : isBestowAura o <;>
    simp only [hbest, hfd, Bool.false_eq_true, ↓reduceIte] at htype ⊢ <;>
    rcases htype with hc | hk
  · simp only [hch, hc, Bool.not_false, Bool.true_or, Bool.true_and, ↓reduceIte]
    apply mem_if_pushDedup
    rw [array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · simp only [hch, hk, Bool.not_false, Bool.true_or, Bool.or_true, Bool.true_and, ↓reduceIte]
    apply mem_if_pushDedup
    rw [array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · simp only [hch, hc, Bool.not_false, Bool.true_or, Bool.true_and, ↓reduceIte]
    apply mem_if_pushDedup
    rw [array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · simp only [hch, hk, Bool.not_false, Bool.true_or, Bool.or_true, Bool.true_and, ↓reduceIte]
    apply mem_if_pushDedup
    rw [array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)

/-- CR 702.73a / 604.3 / 113.6a / 205.3m / 308.2: In any non-battlefield zone, an unmasked
object whose Layer-1 base card carries the expanded CDA static ability
`.characteristicDefining .allCreatureTypes` (with no Layer-3 text changes) and whose Layer-4
non-battlefield types include `.creature` or `.kindred` has every valid creature subtype `s`
in `Game.evalLayer4NonBattlefield`. -/
theorem evalLayer4NonBattlefield_mem_of_allCreatureTypes_cda (g : Game) (o : GameObject)
    (s : CardSubtype)
    (hfd : isFaceDownMasked o = false)
    (hnoTc : (g.evalLayer3 o).isEmpty = true)
    (hcda : StaticAbility.characteristicDefining .allCreatureTypes ∈ (g.baseCard o).staticAbilities)
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true)
    (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    s ∈ (g.evalLayer4NonBattlefield o).subtypes := by
  have hne : (g.baseCard o).staticAbilities.isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro hemp
    have hsz : (g.baseCard o).staticAbilities.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hemp
    rcases Array.mem_iff_getElem.mp hcda with ⟨i, hi, _⟩
    omega
  have hany : ∀ (f : StaticAbility → Bool),
      f (.characteristicDefining .allCreatureTypes) = true →
      (g.baseCard o).staticAbilities.any f = true := by
    intro f hf
    rw [Array.any_eq_true]
    rcases Array.mem_iff_getElem.mp hcda with ⟨i, hi, hget⟩
    exact ⟨i, hi, hget ▸ hf⟩
  unfold evalLayer4NonBattlefield at htype ⊢
  cases hbest : isBestowAura o <;>
    simp only [hbest, hfd, hne, hnoTc, Bool.or_false, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte] at htype ⊢ <;>
    rcases htype with hc | hk
  · simp only [hc, Bool.true_or, Bool.and_true, ↓reduceIte]
    apply mem_if_pushDedup
    rw [hany _ rfl, Bool.or_true]
    simp only [↓reduceIte, array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · simp only [hk, Bool.or_true, Bool.and_true, ↓reduceIte]
    apply mem_if_pushDedup
    rw [hany _ rfl, Bool.or_true]
    simp only [↓reduceIte, array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · simp only [hc, Bool.true_or, Bool.and_true, ↓reduceIte]
    apply mem_if_pushDedup
    rw [hany _ rfl, Bool.or_true]
    simp only [↓reduceIte, array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · simp only [hk, Bool.or_true, Bool.and_true, ↓reduceIte]
    apply mem_if_pushDedup
    rw [hany _ rfl, Bool.or_true]
    simp only [↓reduceIte, array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)

/-- CR 702.73a / 604.3 / 113.6a / 205.3d: In any non-battlefield zone, changeling never adds
a noncreature subtype `s` (`s.isNoncreature = true`) to `Game.evalLayer4NonBattlefield`: a
noncreature subtype is present in `subtypes` only if it already came from the object's base
or Layer-3 subtypes before changeling expansion. -/
theorem evalLayer4NonBattlefield_noncreature_subtype_of_changeling (g : Game) (o : GameObject)
    (s : CardSubtype)
    (hfd : isFaceDownMasked o = false)
    (hnotBestow : isBestowAura o = false)
    (hnoSetTypes : (g.baseCard o).staticAbilities = #[])
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true)
    (hsNonCr : s.isNoncreature = true) :
    s ∈ (g.evalLayer4NonBattlefield o).subtypes ↔
      s ∈ (if (g.evalLayer3 o).isEmpty then (g.baseCard o).subtypes
        else (g.baseCard o).subtypes.map (TextChange.applySubtype (g.evalLayer3 o))) := by
  unfold evalLayer4NonBattlefield at htype ⊢
  simp only [hfd, hnotBestow, hnoSetTypes, Array.isEmpty_empty, Bool.or_true, Bool.false_eq_true,
    Bool.not_false, Bool.true_and, Bool.or_false, Bool.false_and, Array.any_empty, Array.foldl_empty,
    ↓reduceIte] at htype ⊢
  have hck : ((g.baseCard o).types.contains .creature || (g.baseCard o).types.contains .kindred) = true :=
    Bool.or_eq_true _ _ |>.mpr htype
  simp only [hck, Bool.and_true, ↓reduceIte]
  cases hch : (g.baseCard o).hasSimpleKeyword .changeling with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]
  | true =>
    simp only [↓reduceIte]
    rw [array_foldl_pushDedup_mem]
    constructor
    · rintro (hmem | hmemCr)
      · exact hmem
      · exfalso
        have hfalse := CardSubtype.isNoncreature_false_of_mem_allCreatureSubtypes hmemCr
        rw [hsNonCr] at hfalse
        exact Bool.noConfusion hfalse
    · exact Or.inl

/-- CR 702.73a / 205.3d: In any non-battlefield zone, if an object's Layer-4 types contain
neither `.creature` nor `.kindred` (including non-kindred Bestow Auras on the stack per
CR 702.103b), `Game.evalLayer4NonBattlefield` never contains any creature subtype, even when
the object has changeling. -/
theorem evalLayer4NonBattlefield_no_creature_subtypes_of_noncreature_nonkindred
    (g : Game) (o : GameObject) (s : CardSubtype)
    (hnc : (g.evalLayer4NonBattlefield o).types.contains .creature = false)
    (hnk : (g.evalLayer4NonBattlefield o).types.contains .kindred = false)
    (hs : s.isCreatureType = true) :
    s ∉ (g.evalLayer4NonBattlefield o).subtypes := by
  unfold evalLayer4NonBattlefield at hnc hnk ⊢
  dsimp only at hnc hnk ⊢
  simp only [hnc, hnk, Bool.or_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Array.mem_filter]
  intro ⟨_, hnoncr⟩
  rw [CardSubtype.isNoncreature_eq_not_isCreatureType, hs] at hnoncr
  exact Bool.noConfusion hnoncr

/-- CR 702.73a / 205.3d / 702.103b: A non-kindred Bestow Aura on the stack has `.creature`
removed and thus contains no creature subtypes in `evalLayer4NonBattlefield`, even if the base
card has changeling. -/
theorem evalLayer4NonBattlefield_bestow_nonkindred_no_creature_subtypes
    (g : Game) (o : GameObject) (s : CardSubtype)
    (hbestow : isBestowAura o = true)
    (hnk : (g.evalLayer4NonBattlefield o).types.contains .kindred = false)
    (hs : s.isCreatureType = true) :
    s ∉ (g.evalLayer4NonBattlefield o).subtypes := by
  have hnc : (g.evalLayer4NonBattlefield o).types.contains .creature = false := by
    have hfiltNotMem : ∀ (ts : Array CardType),
        let ts' := ts.filter (· != .creature)
        let ts'' := if ts'.contains .enchantment then ts' else ts'.push .enchantment
        ts''.contains .creature = false := by
      intro ts
      dsimp only
      apply Bool.eq_false_iff.mpr
      intro hmem
      rw [Array.contains_iff_mem] at hmem
      by_cases henc : (ts.filter (· != .creature)).contains .enchantment = true
      · simp only [henc, ↓reduceIte] at hmem
        rcases Array.mem_filter.mp hmem with ⟨_, hne⟩
        exact Bool.noConfusion hne
      · simp only [henc, Bool.false_eq_true, ↓reduceIte, Array.mem_push] at hmem
        rcases hmem with hfilt | hEq
        · rcases Array.mem_filter.mp hfilt with ⟨_, hne⟩
          exact Bool.noConfusion hne
        · exact nomatch hEq
    unfold evalLayer4NonBattlefield
    simp only [hbestow, ↓reduceIte]
    exact hfiltNotMem _
  exact evalLayer4NonBattlefield_no_creature_subtypes_of_noncreature_nonkindred
    g o s hnc hnk hs

/-- CR 708.2a / 702.73a: A face-down masked non-battlefield object (a face-down Morph/Manifest
spell on the stack) has `subtypes = #[]` in `Game.evalLayer4NonBattlefield`, suppressing
changeling completely. -/
theorem evalLayer4NonBattlefield_faceDownMasked_subtypes (g : Game) (o : GameObject)
    (hfd : isFaceDownMasked o = true)
    (hnf : o.status.faceDownForest = false)
    (hnc : o.status.faceDownCyberman = false := by rfl)
    (hnotBestow : isBestowAura o = false) :
    (g.evalLayer4NonBattlefield o).subtypes = #[] := by
  unfold evalLayer4NonBattlefield
  have hbc : g.baseCard o =
      { name := "", types := #[.creature],
        keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[],
        power := some (.fixed 2), toughness := some (.fixed 2) } := by
    have hfd' : o.status.faceDown = true := (Bool.and_eq_true _ _).mp hfd |>.1
    unfold baseCard copiableValues
    simp [hfd, hfd', hnf, hnc]
  have htcs : g.evalLayer3 o = #[] := by
    unfold evalLayer3
    simp [hfd]
  simp [hfd, hnotBestow, hbc, htcs]

/-- CR 702.73a / 604.3 / 113.6a: In any non-battlefield zone (`!o.isOnBattlefield`), an
unmasked non-LKI object with `Keyword.changeling` whose Layer-4 non-battlefield types include
`.creature` or `.kindred` has every valid creature subtype in `Game.subtypes` whenever no
non-battlefield creature-type replacement effect (such as *Conspiracy*) overrides its creature
types. -/
theorem subtypes_nonBattlefield_mem_of_changeling (g : Game) (o : GameObject)
    (s : CardSubtype)
    (hlki : o.isLkiSnapshot = false)
    (hnb : o.isOnBattlefield = false)
    (hfd : isFaceDownMasked o = false)
    (hch : (g.baseCard o).hasSimpleKeyword .changeling = true)
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true)
    (hnoSet : (g.nonBfPeerCreatureSubtypeEntries o).any (fun e => e.2.2.1) = false)
    (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    s ∈ g.subtypes o := by
  have hmem := evalLayer4NonBattlefield_mem_of_changeling g o s hfd hch htype hsValid hsCr
  have hsubs1 : s ∈ g.applyNonBfPeerCreatureSubtypeMods o
      ((g.evalLayer4NonBattlefield o).types.contains .creature)
      (g.evalLayer4NonBattlefield o).subtypes := by
    unfold applyNonBfPeerCreatureSubtypeMods
    simp only [hnoSet]
    split
    · exact hmem
    · split
      · exact hmem
      · have hfold : ∀ (es : List ((Nat × Nat) × Nat × Bool × Array CardSubtype))
            (init : Array CardSubtype), s ∈ init →
            s ∈ es.foldl (fun subs (_, _, _, addSubs) =>
              addSubs.foldl (fun a x => if a.contains x then a else a.push x) subs) init := by
          intro es
          induction es with
          | nil => intro init h; exact h
          | cons e rest ih =>
            intro init h
            exact ih _ ((array_foldl_pushDedup_mem init e.2.2.2 s).mpr (Or.inl h))
        rw [← Array.foldl_toList]
        exact hfold _ _ hmem
  have hsubs2 : ∀ (init : Array CardSubtype) (ts1 : Array CardType), s ∈ init →
      s ∈ (if (o.zone == .stack && g.layerSummary.hasType) = true then
        g.activeEffects.foldl (fun subs x =>
          match x.2 with
          | .layered (.objects ids) (.types .add mTs mSubs mSups remTs remSubs remSups remAllCr remAllLand) d =>
            if mTs.isEmpty && mSups.isEmpty && remTs.isEmpty && remSubs.isEmpty && remSups.isEmpty &&
                !remAllCr && !remAllLand && ids.contains o.id && g.durationActive d then
              let corr :=
                if ts1.contains .creature || ts1.contains .kindred then mSubs
                else mSubs.filter CardSubtype.isNoncreature
              corr.foldl (fun a x => if a.contains x then a else a.push x) subs
            else subs
          | _ => subs) init
      else init) := by
    intro init ts1 hinit
    split
    · rw [← Array.foldl_toList]
      generalize g.activeEffects.toList = effs
      induction effs generalizing init with
      | nil => exact hinit
      | cons e rest ih =>
        simp only [List.foldl_cons]
        apply ih
        cases he : e.2 with
        | layered scope le dur =>
          cases scope with
          | objects ids =>
            cases le with
            | types mode mTs mSubs mSups remTs remSubs remSups remAllCr remAllLand =>
              cases mode with
              | add =>
                dsimp only
                split
                · exact (array_foldl_pushDedup_mem init _ s).mpr (Or.inl hinit)
                · exact hinit
              | _ => exact hinit
            | _ => exact hinit
          | _ => exact hinit
        | _ => exact hinit
    · exact hinit
  unfold subtypes evalLayer4 evalLayer4Full evalLayer4NonBattlefieldWithPeers
  simp only [hlki, hnb, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  apply hsubs2
  by_cases hland : ((if (g.nonBfPeerAddedNonCreatureTypes o (g.evalLayer4NonBattlefield o).types).isEmpty then
      (g.evalLayer4NonBattlefield o).types
    else
      (g.nonBfPeerAddedNonCreatureTypes o (g.evalLayer4NonBattlefield o).types).foldl
        (fun a x => if a.contains x then a else a.push x)
        (g.evalLayer4NonBattlefield o).types).contains .land) = true
  · simp only [hland, ↓reduceIte]
    split
    · exact hsubs1
    · exact (array_foldl_pushDedup_mem _ _ s).mpr (Or.inl hsubs1)
  · simp only [hland]
    exact hsubs1

/-- CR 702.73a / 604.3 / 113.6a: In any non-battlefield zone (including `.hand`, `.library`,
`.graveyard`, `.stack`, `.exile`, `.command`, `.ante`, and `.outside`), an unmasked non-LKI
object with `Keyword.changeling` (matching `o.printed` when `g.layerSummary.hasCopy = false`,
or via `g.baseCard o` when `g.layerSummary.hasCopy = true`) and `.creature`/`.kindred` type
satisfies `g.hasSubtype o s = true` for every valid creature subtype `s` whenever no
non-battlefield creature-type replacement effect (such as *Conspiracy*) overrides it. -/
theorem hasSubtype_nonBattlefield_of_changeling (g : Game) (o : GameObject)
    (s : CardSubtype)
    (hlki : o.isLkiSnapshot = false)
    (hnb : o.isOnBattlefield = false)
    (hfd : isFaceDownMasked o = false)
    (hchBase : (g.baseCard o).hasSimpleKeyword .changeling = true)
    (hchFast : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword .changeling = true)
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true)
    (hnoSet : (g.nonBfPeerCreatureSubtypeEntries o).any (fun e => e.2.2.1) = false)
    (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    g.hasSubtype o s = true := by
  have hmem : s ∈ g.subtypes o :=
    subtypes_nonBattlefield_mem_of_changeling g o s hlki hnb hfd hchBase htype hnoSet hsValid hsCr
  have hcont : (g.subtypes o).contains s = true := Array.contains_iff_mem.mpr hmem
  unfold hasSubtype
  simp only [hlki, Bool.false_eq_true, ↓reduceIte]
  by_cases hbestow : isBestowAura o = true
  · simp only [hbestow, ↓reduceIte]
    unfold subtypes evalLayer4 at hcont
    exact hcont
  · simp only [hbestow, hnb, Bool.false_eq_true, Bool.not_false,
      ↓reduceIte, hchFast, Bool.not_true, Bool.and_false, Bool.false_and]
    exact hcont

/-- CR 702.73a / 604.3 / 113.6a: When `g.layerSummary.hasCopy = false` (no active Layer-1
copy effects), `g.baseCard o = o.printed` for any unmasked non-LKI non-battlefield-Room object,
giving a direct `hasSubtype` corollary for every non-battlefield zone (including `.hand`,
`.library`, `.graveyard`, `.stack`, `.exile`, `.command`, `.ante`, and `.outside`). -/
theorem hasSubtype_nonBattlefield_of_printed_changeling (g : Game) (o : GameObject)
    (s : CardSubtype)
    (hlki : o.isLkiSnapshot = false)
    (hnb : o.isOnBattlefield = false)
    (hfd : isFaceDownMasked o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnotRoom : o.zone ≠ .battlefield ∨ o.printed.isRoomCard = false)
    (hch : o.printed.hasSimpleKeyword .changeling = true)
    (htype : (g.evalLayer4NonBattlefield o).types.contains .creature = true ∨
      (g.evalLayer4NonBattlefield o).types.contains .kindred = true)
    (hnoSet : (g.nonBfPeerCreatureSubtypeEntries o).any (fun e => e.2.2.1) = false)
    (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    g.hasSubtype o s = true := by
  have hnotBfRoom : (o.zone == .battlefield && o.printed.isRoomCard) = false := by
    rcases hnotRoom with hz | hr
    · have : (o.zone == .battlefield) = false := beq_false_of_ne hz
      simp [this]
    · simp [hr]
  have hfe : isFaceDownExiled o = false := by
    cases hfe' : isFaceDownExiled o with
    | false => rfl
    | true =>
      have ⟨hfdT, hzEx⟩ : o.status.faceDown = true ∧ o.zone = .exile := by
        unfold isFaceDownExiled at hfe'
        simpa [Bool.and_eq_true, beq_iff_eq] using hfe'
      have hbcEmpty : g.baseCard o = { name := "" } := by
        unfold baseCard copiableValues isFaceDownMasked isFaceDownExiled
        rw [hfdT, hzEx]; rfl
      have hnbEv : (g.evalLayer4NonBattlefield o).types = #[] := by
        unfold evalLayer4NonBattlefield isBestowAura
        rw [hbcEmpty, hzEx]
        simp [isFaceDownMasked]
      rw [hnbEv] at htype
      rcases htype with h | h <;> simp at h
  have hbc : g.baseCard o = o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    rcases hnotRoom with hz | hr
    · have : (o.zone == .battlefield) = false := beq_false_of_ne hz
      simp [hlki, hfd, hfe, hnoCopy, this]
    · simp [hlki, hfd, hfe, hnoCopy, hr]
  have hfb : g.fastBaseCard g.layerSummary.hasCopy o = o.printed := by
    rw [hnoCopy]
    unfold fastBaseCard
    rcases hnotRoom with hz | hr
    · have : (o.zone == .battlefield) = false := beq_false_of_ne hz
      simp [this, hbc]
    · simp [hr, hbc]
  apply hasSubtype_nonBattlefield_of_changeling g o s hlki hnb hfd
  · rw [hbc]; exact hch
  · rw [hfb]; exact hch
  · exact htype
  · exact hnoSet
  · exact hsValid
  · exact hsCr

/-- CR 708.2a / 702.73a: On `Game.faceCdaBase` (used for stack spell casting and alternate
faces), a face-down spell (`face.name == ""` or non-exile face-down card) has
`isChangeling = false` and `subtypes = #[]`. -/
theorem faceCdaBase_faceDown (g : Game) (card : GameObject) (face : CardDef)
    (caster? : Option PlayerId := none)
    (hfd : (face.name == "" || (card.zone != .exile && card.status.faceDown)) = true) :
    (g.faceCdaBase card face caster?).isChangeling = false ∧
    (g.faceCdaBase card face caster?).subtypes = #[] := by
  unfold faceCdaBase
  simp [hfd]

/-- CR 702.73a / 604.3 / 205.3m / 308.2: On `Game.faceCdaBase`, a face-up face carrying
`Keyword.changeling` (with `.creature` or `.kindred` in its CDA types) has
`isChangeling = true` and contains every valid creature subtype `s`. -/
theorem faceCdaBase_faceUp_changeling (g : Game) (card : GameObject) (face : CardDef)
    (caster? : Option PlayerId := none) (s : CardSubtype)
    (hfd : (face.name == "" || (card.zone != .exile && card.status.faceDown)) = false)
    (hch : face.hasSimpleKeyword .changeling = true)
    (htype : (g.faceCdaBase card face caster?).types.contains .creature = true ∨
      (g.faceCdaBase card face caster?).types.contains .kindred = true)
    (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    (g.faceCdaBase card face caster?).isChangeling = true ∧
    s ∈ (g.faceCdaBase card face caster?).subtypes := by
  unfold faceCdaBase at htype ⊢
  dsimp only at htype ⊢
  simp only [hfd, Bool.false_eq_true, ↓reduceIte] at htype ⊢
  rcases htype with hc | hk
  · simp only [hch, hc, Bool.true_or, Bool.true_and, ↓reduceIte, true_and]
    rw [array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · simp only [hch, hk, Bool.true_or, Bool.or_true, Bool.true_and, ↓reduceIte, true_and]
    rw [array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)

/-! ### 7. CR 702.73a / 604.3 / 613.1d,f / 613.3 / 205.3d / 308.2 / 708.2a — Battlefield Layer 4 & Layer 6 Independence -/

/-- CR 113.7a: On an LKI snapshot, `Game.evalLayer4Full` returns the snapshot's frozen
`types`, `subtypes`, and `supertypes`. -/
theorem evalLayer4Full_lkiSnapshot_eq (g : Game) (o : GameObject)
    (ls? : Option LayerSummary := none)
    (hlki : o.isLkiSnapshot = true) :
    g.evalLayer4Full o ls? =
      { types := o.printed.types, subtypes := o.printed.subtypes,
        supertypes := o.printed.supertypes } := by
  unfold evalLayer4Full
  simp [hlki]

/-- CR 702.73a / 604.3: On any non-battlefield non-LKI object, `Game.evalLayer4Full` delegates
directly to `Game.evalLayer4NonBattlefieldWithPeers`. -/
theorem evalLayer4Full_nonBattlefield_eq (g : Game) (o : GameObject)
    (ls? : Option LayerSummary := none)
    (hlki : o.isLkiSnapshot = false)
    (hnb : o.isOnBattlefield = false) :
    g.evalLayer4Full o ls? = g.evalLayer4NonBattlefieldWithPeers o := by
  unfold evalLayer4Full
  simp [hlki, hnb]

private theorem forIn_array_noop_id {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β))
    (hnoop : ∀ x ∈ xs, f x init = pure (.yield init)) :
    (forIn xs init f : Id β) = pure init := by
  rw [← Array.forIn_toList]
  suffices ∀ l : List α, (∀ x ∈ l, f x init = pure (.yield init)) →
      (forIn l init f : Id β) = pure init by
    exact this xs.toList (fun x hx => hnoop x (Array.mem_toList_iff.mp hx))
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a rest ih =>
    intro hl
    simp only [List.forIn_cons]
    rw [hl a List.mem_cons_self]
    exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))

private theorem evalLayer4Branch_subtypes_of_empty
    {α : Type} (pend : Array α) (hpend : pend = #[])
    (t1 : Array CardType) (s1 : Array CardSubtype) (u1 : Array Supertype)
    (elseBranch : Layer4Result) :
    (if pend.isEmpty then { types := t1, subtypes := s1, supertypes := u1 }
     else elseBranch).subtypes = s1 := by
  rw [hpend]
  rfl

private theorem evalLayer4Branch_no_creature_subtypes
    (cond : Bool) (t1 t2 : Array CardType) (s1 s2 : Array CardSubtype)
    (u1 u2 : Array Supertype) (st2 : Bool) (s : CardSubtype)
    (hs : s.isCreatureType = true) :
    let eff := fun (ts : Array CardType) (subs : Array CardSubtype) =>
      if ts.contains .creature || ts.contains .kindred then subs
      else subs.filter CardSubtype.isNoncreature
    let r : Layer4Result :=
      if cond then { types := t1, subtypes := eff t1 s1, supertypes := u1 }
      else { types := t2, subtypes := eff t2 s2, supertypes := u2,
             strippedRulesTextByBasicLandSet := st2 }
    r.types.contains .creature = false → r.types.contains .kindred = false →
    s ∉ r.subtypes := by
  dsimp only
  cases cond <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    intro hnc hnk hmem <;>
    simp only [hnc, hnk, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.mem_filter] at hmem
  · have hnoncr := hmem.2
    rw [CardSubtype.isNoncreature_eq_not_isCreatureType, hs] at hnoncr
    exact Bool.noConfusion hnoncr
  · have hnoncr := hmem.2
    rw [CardSubtype.isNoncreature_eq_not_isCreatureType, hs] at hnoncr
    exact Bool.noConfusion hnoncr

/-- CR 708.2a / 702.73a: On a face-down battlefield permanent (`o.status.faceDown = true`)
with no face-up Layer-4 static abilities on the battlefield or in command and no active Layer-4
type effects, changeling is completely masked and `evalLayer4Full` yields `subtypes = #[]`. -/
theorem evalLayer4Full_battlefield_faceDown_subtypes_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = true)
    (hnf : o.status.faceDownForest = false)
    (hnc : o.status.faceDownCyberman = false := by rfl)
    (hnotBestow : isBestowAura o = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        ((g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities = #[] ∧
         (src.id != o.id || !(g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
           (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false) :
    (g.evalLayer4Full o).subtypes = #[] := by
  have hmask : isFaceDownMasked o = true := by
    unfold isFaceDownMasked
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true, beq_iff_eq] at hbf
    simp [hfd, hbf.1]
  have hbc : g.baseCard o =
      { name := "", types := #[.creature],
        keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[],
        power := some (.fixed 2), toughness := some (.fixed 2) } := by
    unfold baseCard copiableValues
    simp [hmask, hfd, hnf, hnc]
  have hfb : g.fastBaseCard g.layerSummary.hasCopy o =
      { name := "", types := #[.creature],
        keywords := if o.status.faceDownWard then #[.ward (CostSpec.ofMana (ManaCost.ofGeneric 2))] else #[],
        power := some (.fixed 2), toughness := some (.fixed 2) } := by
    unfold fastBaseCard
    simp [hfd, hbc]
  unfold evalLayer4Full
  simp only [hlki, hbf, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  have hpend : (g.evalLayer4Prepare o none).pending = #[] := by
    unfold evalLayer4Prepare evalLayer4PrepareWith
    simp only [Option.getD_none, hfd, ↓reduceIte, hfb,
      Bool.false_eq_true, hnoType, Array.isEmpty_empty, Bool.true_or, Bool.false_and]
    dsimp only [Id.run, bind, pure]
    rw [forIn_array_noop_id g.battlefield #[]]
    · dsimp only [Id.run, bind, pure]
      rw [forIn_array_noop_id (g.zoneObjects .command) #[]]
      · rfl
      · intro src hsrc
        have hst := hcmdNoStat src hsrc
        simp only [hst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        rfl
    · intro src hsrc
      rcases hbfNoStat src hsrc with hsrcFd | ⟨hst, hnoLm⟩
      · simp only [hsrcFd, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rfl
      · have hlmFalse : (src.id == o.id &&
            (g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
              (.mechanic .livingMetal)) = false := by
          cases hid : (src.id == o.id) with
          | false => rfl
          | true =>
            have hne : (src.id != o.id) = false := by simp [bne, hid]
            rw [hne, Bool.false_or] at hnoLm
            cases hlm : (g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
                (.mechanic .livingMetal) with
            | false => rfl
            | true => simp [hlm] at hnoLm
        have hifNoop : ∀ {α : Type} (c : Bool) (body : Array α),
            body = #[] →
            (if c = true then (pure (ForInStep.yield body) : Id _) else pure (ForInStep.yield #[])) =
              pure (ForInStep.yield #[]) := by
          intro α c body hb; rw [hb]; cases c <;> rfl
        apply hifNoop
        simp only [hst, Bool.not_false, Bool.true_and, hlmFalse, Array.isEmpty_empty,
          Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold evalLayer4Finish
  rw [hpend]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  have hnoCh : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword .changeling = false := by
    rw [hfb]
    cases o.status.faceDownWard <;>
      simp [CardDef.hasSimpleKeyword, KeywordAbility.hasSimple, Array.contains] <;>
      rfl
  unfold evalLayer4Prepare evalLayer4PrepareWith
  simp only [Option.getD_none, hfd, Bool.true_or, hnotBestow, Bool.false_eq_true, ↓reduceIte, hnoCh]
  simp [hfb]

/-- CR 702.73a / 604.3 / 613.1d / 613.3 / 205.3m / 308.2: On a battlefield permanent with no
external Layer-4 static abilities on the battlefield or in command (allowing arbitrary
non-Layer-4 permanents on the battlefield, including `o` itself!) and no active Layer-4 type
effects, a face-up creature or kindred permanent carrying `Keyword.changeling` has every valid
creature subtype `s` in `Game.evalLayer4Full`, while gaining no extra noncreature subtype. -/
theorem evalLayer4Full_battlefield_changeling_of_no_l4_effects (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoRec : o.attachedTo = none)
    (hch : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword .changeling = true)
    (hnoLm : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword
      (.mechanic .livingMetal) = false)
    (hnoOwnStat : (g.fastBaseCard g.layerSummary.hasCopy o).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        ((g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities = #[] ∧
         (src.id != o.id || !(g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
           (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (htype :
      let bc := g.fastBaseCard g.layerSummary.hasCopy o
      bc.types.contains .creature = true ∨ bc.types.contains .kindred = true)
    (s : CardSubtype) :
    (s.Valid → s.isCreatureType = true → s ∈ (g.evalLayer4Full o).subtypes) ∧
    (s.isNoncreature = true →
      (s ∈ (g.evalLayer4Full o).subtypes ↔
        let bc := g.fastBaseCard g.layerSummary.hasCopy o
        let oTcs := if g.layerSummary.hasText then g.evalLayer3 o else #[]
        s ∈ (if oTcs.isEmpty then bc.subtypes else bc.subtypes.map (TextChange.applySubtype oTcs)))) := by
  let bc := g.fastBaseCard g.layerSummary.hasCopy o
  let oTcs := if g.layerSummary.hasText then g.evalLayer3 o else #[]
  let textSubs := if oTcs.isEmpty then bc.subtypes else bc.subtypes.map (TextChange.applySubtype oTcs)
  have hinitT :
      (if bc.hasProtectionFromChosenCardType then bc.types
       else match o.status.chosenCardType with
         | some t => if bc.types.contains t then bc.types else bc.types.push t
         | none => bc.types).contains .creature = true ∨
      (if bc.hasProtectionFromChosenCardType then bc.types
       else match o.status.chosenCardType with
         | some t => if bc.types.contains t then bc.types else bc.types.push t
         | none => bc.types).contains .kindred = true := by
    have hsub : ∀ t : CardType, bc.types.contains t = true →
        (if bc.hasProtectionFromChosenCardType then bc.types
         else match o.status.chosenCardType with
           | some ct => if bc.types.contains ct then bc.types else bc.types.push ct
           | none => bc.types).contains t = true := by
      intro t ht
      split
      · exact ht
      · cases o.status.chosenCardType with
        | none => exact ht
        | some ct =>
          dsimp only
          split
          · exact ht
          · rw [Array.contains_iff_mem, Array.mem_push]
            exact Or.inl (Array.contains_iff_mem.mp ht)
    rcases htype with hc | hk
    · exact Or.inl (hsub .creature hc)
    · exact Or.inr (hsub .kindred hk)
  have hck :
      ((if bc.hasProtectionFromChosenCardType then bc.types
        else match o.status.chosenCardType with
          | some t => if bc.types.contains t then bc.types else bc.types.push t
          | none => bc.types).contains .creature ||
       (if bc.hasProtectionFromChosenCardType then bc.types
        else match o.status.chosenCardType with
          | some t => if bc.types.contains t then bc.types else bc.types.push t
          | none => bc.types).contains .kindred) = true :=
    Bool.or_eq_true _ _ |>.mpr hinitT
  have hsubsEq : (g.evalLayer4Full o).subtypes =
      CardSubtype.allCreatureSubtypes.foldl
        (fun a x => if a.contains x then a else a.push x) textSubs := by
    unfold evalLayer4Full
    simp only [hlki, hbf, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    have hpend : (g.evalLayer4Prepare o none).pending = #[] := by
      unfold evalLayer4Prepare evalLayer4PrepareWith
      simp only [Option.getD_none, hfd, hnoRec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        hnoType, hnoOwnStat, Array.isEmpty_empty,
        Bool.not_false, Bool.true_and, hnoLm, Bool.and_false, Bool.false_and]
      dsimp only [Id.run, bind, pure]
      rw [forIn_array_noop_id g.battlefield #[]]
      · dsimp only [Id.run, bind, pure]
        have hbranchZero : ∀ {α : Type} {P : Prop} [Decidable P] (a b z : α),
            a = z → b = z → (if _ : P then a else b) = z := by
          intro α P _ a b z ha hb
          split <;> assumption
        have hforInInit : ∀ {α β : Type} (xs : Array α) (init z : β)
            (f : α → β → Id (ForInStep β)),
            init = z →
            (∀ x ∈ xs, f x z = pure (.yield z)) →
            (forIn xs init f : Id β) = pure z := by
          intro α β xs init z f hinit hnoop
          subst hinit
          exact forIn_array_noop_id xs init f hnoop
        apply hbranchZero
        · apply hforInInit
          · rfl
          · intro src hsrc
            have hst := hcmdNoStat src hsrc
            simp only [hst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte]
            rfl
        · exact forIn_array_noop_id (g.zoneObjects .command) #[] _ (fun src hsrc => by
            have hst := hcmdNoStat src hsrc
            simp only [hst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte]
            rfl)
      · intro src hsrc
        rcases hbfNoStat src hsrc with hsrcFd | ⟨hst, hnoLmSrc⟩
        · simp only [hsrcFd, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rfl
        · have hlmFalse : (src.id == o.id &&
              (g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
                (.mechanic .livingMetal)) = false := by
            cases hid : (src.id == o.id) with
            | false => rfl
            | true =>
              have hne : (src.id != o.id) = false := by simp [bne, hid]
              rw [hne, Bool.false_or] at hnoLmSrc
              cases hlm : (g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
                  (.mechanic .livingMetal) with
              | false => rfl
              | true => simp [hlm] at hnoLmSrc
          have hifNoop : ∀ {α : Type} (c : Bool) (body : Array α),
              body = #[] →
              (if c = true then (pure (ForInStep.yield body) : Id _) else pure (ForInStep.yield #[])) =
                pure (ForInStep.yield #[]) := by
            intro α c body hb; rw [hb]; cases c <;> rfl
          apply hifNoop
          simp only [hst, hlmFalse, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
    unfold evalLayer4Finish
    rw [hpend]
    simp only [Array.isEmpty_empty, ↓reduceIte]
    unfold evalLayer4Prepare evalLayer4PrepareWith
    simp only [Option.getD_none, hfd, Bool.false_eq_true, ↓reduceIte,
      hnotBestow, hnoOwnStat, Array.isEmpty_empty, Array.any_empty, Array.foldl_empty,
      Bool.or_false, Bool.false_or, hch]
    have hbranch : ∀ (ts : Array CardType) (subs : Array CardSubtype)
        (h : (ts.contains .creature || ts.contains .kindred) = true),
        let subs0 :=
          if (ts.contains .creature || ts.contains .kindred) = true then
            CardSubtype.allCreatureSubtypes.foldl
              (fun a x => if a.contains x then a else a.push x) subs
          else subs
        (if (ts.contains .creature || ts.contains .kindred) = true then subs0
         else subs0.filter CardSubtype.isNoncreature) =
        CardSubtype.allCreatureSubtypes.foldl
          (fun a x => if a.contains x then a else a.push x) subs := by
      intro ts subs h
      simp only [h, ↓reduceIte]
    exact hbranch _ textSubs hck
  rw [hsubsEq]
  constructor
  · intro hsValid hsCr
    rw [array_foldl_pushDedup_mem]
    exact Or.inr ((CardSubtype.mem_allCreatureSubtypes_iff s).mpr ⟨hsValid, hsCr⟩)
  · intro hsNonCr
    rw [array_foldl_pushDedup_mem]
    constructor
    · rintro (hmem | hmemCr)
      · exact hmem
      · exfalso
        have hfalse := CardSubtype.isNoncreature_false_of_mem_allCreatureSubtypes hmemCr
        rw [hsNonCr] at hfalse
        exact Bool.noConfusion hfalse
    · exact Or.inl

/-- CR 702.73a / 604.3 / 613.1d / 205.3m / 308.2: Lifted `Game.hasSubtype` corollary on the
battlefield under no external Layer-4 type-changing effects: a face-up creature or kindred
permanent with changeling satisfies `g.hasSubtype o s = true` for every valid creature subtype
`s`. -/
theorem hasSubtype_battlefield_of_changeling_of_no_l4_effects (g : Game) (o : GameObject)
    (s : CardSubtype)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoRec : o.attachedTo = none)
    (hch : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword .changeling = true)
    (hnoLm : (g.fastBaseCard g.layerSummary.hasCopy o).hasSimpleKeyword
      (.mechanic .livingMetal) = false)
    (hnoOwnStat : (g.fastBaseCard g.layerSummary.hasCopy o).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        ((g.fastBaseCard g.layerSummary.hasCopy src).staticAbilities = #[] ∧
         (src.id != o.id || !(g.fastBaseCard g.layerSummary.hasCopy src).hasSimpleKeyword
           (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (htype :
      let bc := g.fastBaseCard g.layerSummary.hasCopy o
      bc.types.contains .creature = true ∨ bc.types.contains .kindred = true)
    (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    g.hasSubtype o s = true := by
  have hmem : s ∈ (g.evalLayer4Full o).subtypes :=
    (evalLayer4Full_battlefield_changeling_of_no_l4_effects g o hlki hbf hfd hnotBestow hnoRec
      hch hnoLm hnoOwnStat hnoType hbfNoStat hcmdNoStat htype s).1 hsValid hsCr
  unfold hasSubtype
  simp only [hlki, hnotBestow, hbf, Bool.false_eq_true, Bool.not_true,
    ↓reduceIte, hch, Bool.and_false, Bool.false_and]
  exact Array.contains_iff_mem.mpr hmem

/-- CR 205.3d / 702.73a: On the battlefield, `Game.evalLayer4Full` always strips creature
subtypes whenever its resulting `types` contain neither `.creature` nor `.kindred`, even when
the permanent has changeling. -/
theorem evalLayer4Full_battlefield_no_creature_subtypes_of_noncreature_nonkindred
    (g : Game) (o : GameObject) (s : CardSubtype)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hnc : (g.evalLayer4Full o).types.contains .creature = false)
    (hnk : (g.evalLayer4Full o).types.contains .kindred = false)
    (hs : s.isCreatureType = true) :
    s ∉ (g.evalLayer4Full o).subtypes := by
  have hfilter : ∀ (ts : Array CardType) (subs : Array CardSubtype),
      ts.contains .creature = false → ts.contains .kindred = false →
      s ∉ (if (ts.contains .creature || ts.contains .kindred) = true then subs
           else subs.filter CardSubtype.isNoncreature) := by
    intro ts subs h1 h2 hmem
    simp only [h1, h2, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Array.mem_filter] at hmem
    have hnoncr := hmem.2
    rw [CardSubtype.isNoncreature_eq_not_isCreatureType, hs] at hnoncr
    exact Bool.noConfusion hnoncr
  have hfinishWith : ∀ (partyOf : PartySizeOracle) (prep : Layer4Prepared),
      (g.evalLayer4FinishWith partyOf o prep).types.contains .creature = false →
      (g.evalLayer4FinishWith partyOf o prep).types.contains .kindred = false →
      s ∉ (g.evalLayer4FinishWith partyOf o prep).subtypes := by
    intro partyOf prep hc hk
    unfold evalLayer4FinishWith at hc hk ⊢
    dsimp only at hc hk ⊢
    exact evalLayer4Branch_no_creature_subtypes _ _ _ _ _ _ _ _ s hs hc hk
  unfold evalLayer4Full evalLayer4Finish at hnc hnk ⊢
  rw [ite_eq_right_of_eq_false _ _ (by simp [hlki]),
    ite_eq_right_of_eq_false _ _ (by simp [hbf])] at hnc hnk ⊢
  by_cases hemp : (g.evalLayer4Prepare o none).pending.isEmpty = true
  · simp only [hemp, ↓reduceIte] at hnc hnk ⊢
    exact hfilter _ _ hnc hnk
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte] at hnc hnk ⊢
    by_cases hparty : g.hasAnyPartyL4Static none = true
    · simp only [hparty, ↓reduceIte] at hnc hnk ⊢
      cases hfind : (g.evalLayer4Board none).find? (fun e => e.obj.id == o.id) with
      | none =>
        simp only [hfind] at hnc hnk ⊢
        exact hfinishWith _ _ hnc hnk
      | some e =>
        simp only [hfind] at hnc hnk ⊢
        exact hfilter _ _ hnc hnk
    · simp only [hparty, Bool.false_eq_true, ↓reduceIte] at hnc hnk ⊢
      split at hnc
      · rename_i hpu
        simp only [hpu, ↓reduceIte] at hnk ⊢
        exact hfinishWith _ _ hnc hnk
      · rename_i hpu
        simp only [hpu, Bool.false_eq_true, ↓reduceIte] at hnk ⊢
        exact hfinishWith _ _ hnc hnk

private def layerSummaryStep (ls : LayerSummary) (entry : EffectId × ContinuousEffect) :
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
  | .gameRule (.cantHaveKeywords _ _ kws) _ =>
    if !kws.isEmpty then { ls with hasCantHaveKeywords := true } else ls
  | .gameRule (.mergedPermanent _) _ =>
    { ls with hasCopy := true }
  | _ => ls

private theorem list_forIn_yield_eq_foldl {α β : Type} (xs : List α) (init : β)
    (step : β → α → β) :
    (forIn xs init (fun x b => (pure (ForInStep.yield (step b x)) : Id (ForInStep β))) : Id β) =
      pure (xs.foldl step init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (step init x)

private theorem forIn_array_eq_foldl_id {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (step : β → α → β)
    (hf : ∀ x b, f x b = pure (.yield (step b x))) :
    (forIn xs init f : Id β).run = xs.toList.foldl step init := by
  have hfn : f = fun x b => pure (.yield (step b x)) := by
    funext x b
    exact hf x b
  rw [hfn, ← Array.forIn_toList, list_forIn_yield_eq_foldl]
  rfl

private theorem layerSummary_eq_foldl (g : Game) :
    g.layerSummary = g.activeEffects.toList.foldl layerSummaryStep {} := by
  unfold layerSummary
  cases he : g.activeEffects.isEmpty with
  | true =>
    have hsz : g.activeEffects.size = 0 := Array.isEmpty_iff_size_eq_zero.mp he
    have hempty : g.activeEffects = #[] := Array.eq_empty_of_size_eq_zero hsz
    simp [hempty]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply forIn_array_eq_foldl_id
    intro ⟨_, s⟩ ls
    cases s with
    | layered sc eff d =>
      cases eff with
      | ptCda c => cases c <;> rfl
      | _ => rfl
    | permission p ps d =>
      cases ps <;> rfl
    | gameRule r d =>
      cases r with
      | cantHaveKeywords _ _ kws =>
        dsimp only [layerSummaryStep]
        cases (!kws.isEmpty) <;> rfl
      | _ => rfl
    | _ => rfl

private theorem layerSummary_push_abilityRemoval (g : Game) (eid : EffectId)
    (sc : ObjectScope) (rem : AbilityRemoval) (d : EffectDuration) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities {} rem) d) }
    g'.layerSummary.hasCopy = g.layerSummary.hasCopy ∧
    g'.layerSummary.hasControl = g.layerSummary.hasControl ∧
    g'.layerSummary.hasText = g.layerSummary.hasText ∧
    g'.layerSummary.hasType = g.layerSummary.hasType ∧
    g'.layerSummary.hasBasicLandSet = g.layerSummary.hasBasicLandSet := by
  dsimp only
  rw [layerSummary_eq_foldl, layerSummary_eq_foldl]
  simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold layerSummaryStep
  simp only [Array.any_empty, Bool.or_false, and_self]

/-- CR 613.1d / 613.1f / 702.73a: When `g` has no Layer-1 copy or Layer-3 text active
continuous effects (`hasCopy = false`, `hasText = false`), appending any Layer-6
ability-removal effect — including `AbilityRemoval.all` (*Humility* / *Dress Down*) or
`AbilityRemoval.loseKeywords #[Keyword.changeling]` — to `g.activeEffects` leaves
`Game.evalLayer4NonBattlefield` completely unchanged on every object. -/
theorem evalLayer4NonBattlefield_eq_of_push_abilityRemoval (g : Game) (o : GameObject)
    (eid : EffectId) (sc : ObjectScope) (rem : AbilityRemoval) (d : EffectDuration)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoText : g.layerSummary.hasText = false) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities {} rem) d) }
    g'.evalLayer4NonBattlefield o = g.evalLayer4NonBattlefield o := by
  intro g'
  have hls := layerSummary_push_abilityRemoval g eid sc rem d
  have hcopy' : g'.layerSummary.hasCopy = false := hls.1.trans hnoCopy
  have htext' : g'.layerSummary.hasText = false := hls.2.2.1.trans hnoText
  have hbase : g'.baseCard o = g.baseCard o := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hnoCopy, hcopy']
  have hl3 : g'.evalLayer3 o = g.evalLayer3 o := by
    unfold evalLayer3
    simp [hnoText, htext']
  unfold evalLayer4NonBattlefield
  simp only [hbase, hl3]

/-- CR 613.1d / 613.1f / 702.73a: Appending any Layer-6 ability-removal continuous effect
(`AbilityRemoval.all` such as *Humility* / *Dress Down*, or
`AbilityRemoval.loseKeywords #[Keyword.changeling]`) to `g.activeEffects` preserves every
valid creature subtype `s` in `(g'.evalLayer4Full o).subtypes`, `g'.subtypes o`, and
`g'.hasSubtype o s = true` on a face-up battlefield creature or kindred permanent with
changeling (when no Layer-1 copy or Layer-4 type-changing effects apply). Combined with
`applyLayer6Removal_all_hasChangeling`, a permanent with changeling that loses changeling or
all abilities in Layer 6 still retains every creature type because changeling's CDA already
applied in Layer 4. -/
theorem evalLayer4Full_battlefield_changeling_survives_layer6_removal (g : Game) (o : GameObject)
    (eid : EffectId) (sc : ObjectScope) (rem : AbilityRemoval) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoRec : o.attachedTo = none)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoType : g.layerSummary.hasType = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hch : o.printed.hasSimpleKeyword .changeling = true)
    (hnoLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        ((g.fastBaseCard false src).staticAbilities = #[] ∧
         (src.id != o.id || !(g.fastBaseCard false src).hasSimpleKeyword (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (htype : o.printed.types.contains .creature = true ∨ o.printed.types.contains .kindred = true)
    (s : CardSubtype) (hsValid : s.Valid) (hsCr : s.isCreatureType = true) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities {} rem) d) }
    s ∈ (g'.evalLayer4Full o).subtypes ∧
    s ∈ g'.subtypes o ∧
    g'.hasSubtype o s = true := by
  intro g'
  have hls := layerSummary_push_abilityRemoval g eid sc rem d
  have hcopy' : g'.layerSummary.hasCopy = false := hls.1.trans hnoCopy
  have htype' : g'.layerSummary.hasType = false := hls.2.2.2.1.trans hnoType
  have hfbO : g'.fastBaseCard g'.layerSummary.hasCopy o = o.printed := by
    rw [hcopy']
    unfold fastBaseCard
    simp [hfd, hnotRoom]
  have hbfNoStat' : ∀ src ∈ g'.battlefield,
      src.status.faceDown = true ∨
        ((g'.fastBaseCard g'.layerSummary.hasCopy src).staticAbilities = #[] ∧
         (src.id != o.id || !(g'.fastBaseCard g'.layerSummary.hasCopy src).hasSimpleKeyword
           (.mechanic .livingMetal)) = true) := by
    intro src hsrc
    have hfbEq : g'.fastBaseCard g'.layerSummary.hasCopy src = g.fastBaseCard false src := by
      rw [hcopy']
      unfold fastBaseCard baseCard copiableValues unmaskedCopiableValues
      simp [hnoCopy, hcopy']
    rw [hfbEq]
    exact hbfNoStat src hsrc
  have hmem : s ∈ (g'.evalLayer4Full o).subtypes :=
    (evalLayer4Full_battlefield_changeling_of_no_l4_effects g' o hlki hbf hfd hnotBestow hnoRec
      (by rw [hfbO]; exact hch)
      (by rw [hfbO]; exact hnoLm)
      (by rw [hfbO]; exact hnoOwnStat)
      htype' hbfNoStat' hcmdNoStat
      (by rw [hfbO]; exact htype) s).1 hsValid hsCr
  have hhas : g'.hasSubtype o s = true :=
    hasSubtype_battlefield_of_changeling_of_no_l4_effects g' o s hlki hbf hfd hnotBestow hnoRec
      (by rw [hfbO]; exact hch)
      (by rw [hfbO]; exact hnoLm)
      (by rw [hfbO]; exact hnoOwnStat)
      htype' hbfNoStat' hcmdNoStat
      (by rw [hfbO]; exact htype) hsValid hsCr
  exact ⟨hmem, hmem, hhas⟩

/-- CR 613.3 / 613.1d / 205.3m / 702.73a: Because changeling is a Layer-4 CDA (CR 613.3),
non-CDA Layer-4 effects apply *after* changeling; a Layer-4 `TypeSetMod` (`mode = .set` or
`mode = .add`) with `removeAllCreatureTypes = true` and no added creature subtypes (such as
*Nameless Inversion*) strips every creature subtype (including all subtypes granted by
changeling). -/
theorem typeSetMod_apply_removeAllCreatureTypes_strips_creature_subtypes
    (m : TypeSetMod) (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) (s : CardSubtype)
    (hmode : m.mode = .set ∨ m.mode = .add)
    (hrem : m.removeAllCreatureTypes = true)
    (hnoCrAdd : ∀ x ∈ m.subtypes, x.isCreatureType = false)
    (hs : s.isCreatureType = true) :
    s ∉ (m.apply ts subs sups).2.1 := by
  have hcr : s.kind = .creature := beq_iff_eq.mp hs
  have hstrip : ∀ {xs : Array CardSubtype},
      s ∈ xs.filter (fun x => x.kind != .creature) → False := by
    intro xs hx
    have hnotCr := (Array.mem_filter.mp hx).2
    rw [hcr] at hnotCr
    exact Bool.noConfusion hnotCr
  unfold TypeSetMod.apply
  rcases hmode with hm | hm
  · rw [hm]
    dsimp only
    simp only [hrem, ↓reduceIte]
    intro hmem
    by_cases hremSub : m.removeSubtypes.isEmpty = true
    · simp only [hremSub, ↓reduceIte] at hmem
      exact hstrip hmem
    · simp only [hremSub, Bool.false_eq_true, ↓reduceIte] at hmem
      exact hstrip (Array.mem_filter.mp hmem).1
  · rw [hm]
    dsimp only
    simp only [hrem, ↓reduceIte, Array.mem_append]
    rintro (hleft | hright)
    · by_cases hremSub : m.removeSubtypes.isEmpty = true
      · simp only [hremSub, ↓reduceIte] at hleft
        by_cases hremLand : m.removeAllLandTypes = true
        · simp only [hremLand, ↓reduceIte] at hleft
          exact hstrip (Array.mem_filter.mp hleft).1
        · simp only [hremLand, Bool.false_eq_true, ↓reduceIte] at hleft
          exact hstrip hleft
      · simp only [hremSub, Bool.false_eq_true, ↓reduceIte] at hleft
        have h1 := (Array.mem_filter.mp hleft).1
        by_cases hremLand : m.removeAllLandTypes = true
        · simp only [hremLand, ↓reduceIte] at h1
          exact hstrip (Array.mem_filter.mp h1).1
        · simp only [hremLand, Bool.false_eq_true, ↓reduceIte] at h1
          exact hstrip h1
    · have hbad := hnoCrAdd s hright
      rw [hs] at hbad
      exact Bool.noConfusion hbad

/-- CR 613.3 / 613.1d / 702.73a: Conversely, a subtype-preserving Layer-4 additive
modification (`mode = .add` with empty `removeTypes`, empty `removeSubtypes`, and
`removeAllCreatureTypes = false`) preserves every creature subtype already granted by
changeling. -/
theorem typeSetMod_apply_additive_preserves_creature_subtype
    (m : TypeSetMod) (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) (s : CardSubtype)
    (hmode : m.mode = .add)
    (hnoRemT : m.removeTypes.isEmpty = true)
    (hnoRemCr : m.removeAllCreatureTypes = false)
    (hnoRemSub : m.removeSubtypes.isEmpty = true)
    (hsCr : s.isCreatureType = true)
    (hsMem : s ∈ subs) :
    s ∈ (m.apply ts subs sups).2.1 := by
  have hnotLand : (s.kind != .land) = true := by
    have hcr : s.kind = .creature := beq_iff_eq.mp hsCr
    rw [hcr]
    rfl
  unfold TypeSetMod.apply
  rw [hmode]
  dsimp only
  simp only [hnoRemT, hnoRemCr, hnoRemSub, Bool.false_eq_true, ↓reduceIte, Array.mem_append]
  left
  split
  · exact Array.mem_filter.mpr ⟨hsMem, hnotLand⟩
  · exact hsMem

end Game
end Mtg.Engine
