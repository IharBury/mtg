import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.LayersLayer6Agreement

/-!
# CR 702.161 Living Metal Rule Proofs (`Mtg.Engine.Proofs.RulesLivingMetal`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 702.161
(Living metal)** (sole subrule **CR 702.161a** on the 6 November 2026
Comprehensive Rules) and its interactions with CR 101.2, CR 113.2c, CR 113.6,
CR 113.7a, CR 122.1b, CR 205.1a–b, CR 305.7, CR 612.2 / 613.1c,
CR 613.1a,d,f, CR 613.6, CR 614.12, CR 702.26b, CR 702.178b, CR 708.2a, and
CR 805.4a / 810.2:

- **CR 702.161a** (AST, canonical Oracle name, `MechanicKeyword.ofName?` /
  `SimpleKeyword.ofName?` / `KeywordAbility.ofSimpleName?`, `KeywordTag`
  matching and `hasTag` equivalence, `KeywordAbility.expand Keyword.livingMetal`
  expanding exclusively to the Layer-4 static ability
  `.continuous (some .isYourTurn) StaticAbility.scopeSelf (.modifyTypes KeywordAbility.livingMetalTypeMod)`
  with zero triggered/activated/special/cost/spell components, Layer-3
  text-change invariance of `Keyword.livingMetal`, `livingMetalTypeMod`, and
  keyword arrays, and LKI `EventObject` / `staticLkiHasKeyword` /
  `viewHasKeywordWith` consistency)
- **CR 113.2c** (non-cumulative redundancy of multiple instances:
  `isCumulative = false`, `KeywordAbility.add` / `merge` / `mergeAll`
  deduplication, `countSimple ... (.mechanic .livingMetal) ≤ 1` preservation,
  and end-to-end Layer-6 `currentKeywords_livingMetal_count_le_one` /
  `currentKeywords_livingMetal_count` whenever the base card or LKI snapshot
  has at most one printed living metal instance; note that CR 702.161 consists
  solely of CR 702.161a with no separate redundancy subrule—redundancy follows
  from CR 113.2c, Layer-6 deduplication, single-entry Layer-4 emission on
  `hasSimpleKeyword`, and idempotence of `livingMetalTypeMod.apply`)
- **CR 122.1b** (absence of living metal keyword counters:
  `CounterKind.grantedKeyword?_ne_livingMetal`,
  `keywordCounterAbilities_hasLivingMetal_false`, and
  `keywordCounterAbilities_livingMetal_count_zero`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (battlefield-only zone scope `keywordFunctionsInZone`, zero expanded
  triggers, `resolveProtectionKeywords` and `baseKeywordsWithCounters`
  characterizations for LKI snapshots, face-down objects, and face-up objects,
  `hasLivingMetal_lkiSnapshot`, `hasLivingMetal_lkiEventObjectAsGameObject`,
  `mkLayer6InitState` masked/face-up/count bounds, `applyLayer6Removal` /
  `applyLayer6Entry` / `finalizeLayer6State` / `evalLayer6Loop` /
  `runLayer6Entries` / `evalLayer6Aux` living metal semantics and
  `countSimple ≤ 1` preservation, `evalLayer6Fast` vs. `evalLayer6` agreement,
  and `Game.snapshot` consistency on both `keywords` and Layer-4 `types`)
- **CR 702.161a / 205.1a / 205.1b / 305.7** (pure `KeywordAbility.livingMetalTypeMod`
  algebraic laws: exact `mem_iff` characterization adding `.artifact` and
  `.creature` in addition to existing types without duplicating already-present
  types, exact preservation of subtypes and supertypes per CR 205.1b,
  idempotence under repeated application, non-stripping under
  `stepLayer4Stripped` per CR 305.7, and `TypeSetMod.apply` composition with a
  non-empty `mode = .set` modifier per CR 205.1a via
  `typeSetMod_set_overwrites_livingMetal`)
- **CR 702.161a / 113.6 / 702.26b / 708.2a** (non-battlefield zones—hand,
  library, graveyard, stack, exile, command, ante, outside—phased-out
  battlefield permanents, and face-down battlefield masking: living metal never
  animates off the battlefield, while phased out, or while face down)
- **CR 702.161a / 613.1a,d / 614.12 / 805.4a / 810.2** (battlefield Layer-4
  turn-dependent evaluation in `Game.evalLayer4Full`, `Game.types`,
  `Game.hasType`, `Game.isArtifact`, `Game.isCreature`, and `Game.snapshot` for
  both normal battlefield permanents and CR 614.12 synthetic entering
  permanents: during the controller's or shared team's turn
  (`g.isOnActiveTeam ctrl = true`), the permanent is an artifact creature in
  addition to its other types while preserving supertypes and
  `strippedRulesTextByBasicLandSet = false`; during an opponent's turn
  (`g.isOnActiveTeam ctrl = false`), living metal does not add `.artifact` or
  `.creature`; and for a face-up synthetic entering permanent absent from
  `g.battlefield` with no external Layer 1–4 effects or static abilities,
  replacing `Keyword.livingMetal` with its expanded CR 702.161a static ability
  produces identical `evalLayer4Full` results on both turns)
- **CR 613.1d / 613.1f / 613.6** (Layer-4 vs. Layer-6 separation:
  appending Layer-6 ability-removal continuous effects such as
  `AbilityRemoval.all` or `AbilityRemoval.loseKeywords #[Keyword.livingMetal]`
  leaves the permanent an artifact creature (`isArtifact = true`,
  `isCreature = true`, and every printed card type preserved via `hasType`)
  during its controller's or shared team's turn even though Layer 6 removes
  `Keyword.livingMetal`; conversely, appending a pure Layer-6 keyword-granting
  continuous effect does not retroactively animate a permanent without Layer-1
  living metal in Layer 4).
-/

namespace Mtg.Engine

private local instance instLawfulBEqCardTypeLm : LawfulBEq CardType where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqObjectIdLm : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdLm : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

/-! ### Private `BEq`, String, `Array` & `ForIn` Helpers for `Keyword.livingMetal` -/

private theorem mechanicKeyword_beq_livingMetal_iff (mk : MechanicKeyword) :
    (mk == MechanicKeyword.livingMetal) = true ↔ mk = .livingMetal := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem livingMetal_beq_mechanicKeyword_iff (mk : MechanicKeyword) :
    (MechanicKeyword.livingMetal == mk) = true ↔ mk = .livingMetal := by
  cases mk <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem simpleKeyword_beq_livingMetal_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .livingMetal) = true ↔ sk = .mechanic .livingMetal := by
  cases sk with
  | mechanic mk =>
    change (mk == MechanicKeyword.livingMetal) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .livingMetal
    rw [mechanicKeyword_beq_livingMetal_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem livingMetal_beq_simpleKeyword_iff (sk : SimpleKeyword) :
    (SimpleKeyword.mechanic .livingMetal == sk) = true ↔ sk = .mechanic .livingMetal := by
  cases sk with
  | mechanic mk =>
    change (MechanicKeyword.livingMetal == mk) = true ↔
      SimpleKeyword.mechanic mk = .mechanic .livingMetal
    rw [livingMetal_beq_mechanicKeyword_iff]
    exact ⟨fun h => congrArg SimpleKeyword.mechanic h, fun h => SimpleKeyword.mechanic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_livingMetal_iff (k : KeywordAbility) :
    (k == Keyword.livingMetal) = true ↔ k = Keyword.livingMetal := by
  cases k with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .livingMetal) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .livingMetal)
    rw [simpleKeyword_beq_livingMetal_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem livingMetal_beq_keyword_iff (k : KeywordAbility) :
    (Keyword.livingMetal == k) = true ↔ k = Keyword.livingMetal := by
  cases k with
  | simple sk =>
    change (SimpleKeyword.mechanic .livingMetal == sk) = true ↔
      KeywordAbility.simple sk = .simple (.mechanic .livingMetal)
    rw [livingMetal_beq_simpleKeyword_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem keyword_beq_livingMetal_symm (k : KeywordAbility) :
    (Keyword.livingMetal == k) = (k == Keyword.livingMetal) :=
  Bool.eq_iff_iff.mpr ((livingMetal_beq_keyword_iff k).trans (keyword_beq_livingMetal_iff k).symm)

private theorem list_countLivingMetal_foldl (xs : List KeywordAbility) (init : Nat) :
    xs.foldl (fun n k => if k == Keyword.livingMetal then n + 1 else n) init =
      init + xs.foldl (fun n k => if k == Keyword.livingMetal then n + 1 else n) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.livingMetal) = true
    · simp only [hk, ↓reduceIte]
      rw [ih (init + 1), ih 1]
      omega
    · simp only [hk]
      exact ih init

private theorem countSimple_livingMetal_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.countSimple (ks.push k) (.mechanic .livingMetal) =
      KeywordAbility.countSimple ks (.mechanic .livingMetal) +
        if (k == Keyword.livingMetal) then 1 else 0 := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  by_cases hk : (k == Keyword.livingMetal) = true
  · simp [Keyword.livingMetal] at hk ⊢
    simp [hk]
  · simp [Keyword.livingMetal] at hk ⊢
    simp [hk]

private theorem hasLivingMetal_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal ks = ks.toList.any (· == Keyword.livingMetal) := by
  unfold KeywordAbility.hasLivingMetal KeywordAbility.hasSimple
  rw [Array.contains_eq_any_beq, ← Array.any_toList]
  have hfun : (fun x : KeywordAbility => Keyword.livingMetal == x) =
      (fun x : KeywordAbility => x == Keyword.livingMetal) := by
    funext x
    exact keyword_beq_livingMetal_symm x
  exact congrArg (List.any ks.toList) hfun

private theorem hasLivingMetal_push (a : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasLivingMetal (a.push k) =
      (KeywordAbility.hasLivingMetal a || (k == Keyword.livingMetal)) := by
  rw [hasLivingMetal_eq_any_list, hasLivingMetal_eq_any_list, Array.toList_push, List.any_append,
    List.any_cons, List.any_nil, Bool.or_false]

private theorem list_countLivingMetal_eq_zero_of_any_false {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.livingMetal) = false) :
    xs.foldl (fun n k => if k == Keyword.livingMetal then n + 1 else n) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rcases h with ⟨hk, hrest⟩
    simp only [List.foldl_cons, hk, Bool.false_eq_true, ↓reduceIte]
    exact ih hrest

private theorem countSimple_livingMetal_eq_zero_of_not_hasLivingMetal {ks : Array KeywordAbility}
    (h : KeywordAbility.hasLivingMetal ks = false) :
    KeywordAbility.countSimple ks (.mechanic .livingMetal) = 0 := by
  rw [hasLivingMetal_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countLivingMetal_eq_zero_of_any_false h

private theorem list_countLivingMetal_pos_of_any_true {xs : List KeywordAbility}
    (h : xs.any (· == Keyword.livingMetal) = true) :
    0 < xs.foldl (fun n k => if k == Keyword.livingMetal then n + 1 else n) 0 := by
  induction xs with
  | nil => simp at h
  | cons k rest ih =>
    simp only [List.any_cons, Bool.or_eq_true] at h
    simp only [List.foldl_cons]
    by_cases hk : (k == Keyword.livingMetal) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countLivingMetal_foldl rest 1]
      omega
    · have hrest : rest.any (· == Keyword.livingMetal) = true := by
        rcases h with h1 | h2
        · exact absurd h1 hk
        · exact h2
      simp only [hk]
      exact ih hrest

private theorem countSimple_livingMetal_pos_of_hasLivingMetal {ks : Array KeywordAbility}
    (h : KeywordAbility.hasLivingMetal ks = true) :
    0 < KeywordAbility.countSimple ks (.mechanic .livingMetal) := by
  rw [hasLivingMetal_eq_any_list] at h
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList]
  exact list_countLivingMetal_pos_of_any_true h

private theorem list_filter_countLivingMetal_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    (xs.filter p).foldl (fun n k => if k == Keyword.livingMetal then n + 1 else n) 0 ≤
      xs.foldl (fun n k => if k == Keyword.livingMetal then n + 1 else n) 0 := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons, List.foldl_cons]
    cases hp : p k
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hk : (k == Keyword.livingMetal) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countLivingMetal_foldl rest 1]
        omega
      · simp only [hk]
        exact ih
    · simp only [↓reduceIte, List.foldl_cons]
      by_cases hk : (k == Keyword.livingMetal) = true
      · simp only [hk, ↓reduceIte]
        rw [list_countLivingMetal_foldl (rest.filter p) 1, list_countLivingMetal_foldl rest 1]
        omega
      · simp only [hk]
        exact ih

private theorem array_filter_countSimple_livingMetal_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.countSimple (ks.filter p) (.mechanic .livingMetal) ≤
      KeywordAbility.countSimple ks (.mechanic .livingMetal) := by
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_filter]
  exact list_filter_countLivingMetal_le ks.toList p

private theorem trimAscii_copy_eq_self_of_ends_non_ws (s : String)
    (hhead : (s.toList.head?.map Char.isWhitespace).getD false = false)
    (hlast : (s.toList.getLast?.map Char.isWhitespace).getD false = false) :
    s.trimAscii.copy = s := by
  have hstart : s.startsWith Char.isWhitespace = false := by
    rw [String.startsWith_bool_eq_head?]
    cases hl : s.toList with
    | nil => rfl
    | cons c rest =>
      simp only [hl, List.head?_cons, Option.map_some, Option.getD_some] at hhead
      simp [hhead]
  have hend : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    cases hl : s.toList.getLast? with
    | none => rfl
    | some c =>
      simp only [hl, Option.map_some, Option.getD_some] at hlast
      simp [hlast]
  change (s.toSlice.trimAsciiStart.trimAsciiEnd).copy = s
  unfold String.Slice.trimAsciiStart String.Slice.trimAsciiEnd
  rw [String.dropWhile_toSlice, String.dropWhile_eq_toSlice hstart,
    String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

/-! ### 1. CR 702.161a — AST, Canonical Name, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace MechanicKeyword

/-- CR 702.161a: Canonical Oracle text name of `MechanicKeyword.livingMetal`. -/
theorem livingMetal_oracleName : MechanicKeyword.livingMetal.oracleName = "living metal" := rfl

/-- CR 702.161a: `MechanicKeyword.livingMetal` belongs to `MechanicKeyword.all`. -/
theorem livingMetal_mem_all : MechanicKeyword.livingMetal ∈ MechanicKeyword.all := by
  simp [MechanicKeyword.all]

/-- CR 702.161a: `MechanicKeyword.ofName?` parses `"living metal"` to `some .livingMetal`. -/
theorem livingMetal_ofName? : MechanicKeyword.ofName? "living metal" = some .livingMetal := rfl

/-- CR 113.2c / 702.161a: Multiple instances of living metal on the same permanent are redundant
(`MechanicKeyword.isCumulative = false`). -/
theorem livingMetal_not_cumulative : MechanicKeyword.livingMetal.isCumulative = false := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.161a: Canonical Oracle text name of `SimpleKeyword.mechanic .livingMetal`. -/
theorem livingMetal_oracleName :
    (SimpleKeyword.mechanic .livingMetal).oracleName = "living metal" := rfl

/-- CR 702.161a: `SimpleKeyword.mechanic .livingMetal` belongs to `SimpleKeyword.all`. -/
theorem livingMetal_mem_all : SimpleKeyword.mechanic .livingMetal ∈ SimpleKeyword.all := by
  simp [SimpleKeyword.all, MechanicKeyword.all]

/-- CR 702.161a: `SimpleKeyword.ofName?` parses `"living metal"` to
`some (.mechanic .livingMetal)`. -/
theorem livingMetal_ofName? :
    SimpleKeyword.ofName? "living metal" = some (.mechanic .livingMetal) := by
  unfold SimpleKeyword.ofName?
  have htr : "living metal".trimAscii.copy = "living metal" :=
    trimAscii_copy_eq_self_of_ends_non_ws "living metal" (by decide) (by decide)
  have hlow : "living metal".map Char.toLower = "living metal" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.161a: `SimpleKeyword.ofName?` parses capitalized Oracle text `"Living metal"` to
`some (.mechanic .livingMetal)`. -/
theorem livingMetal_ofName?_title :
    SimpleKeyword.ofName? "Living metal" = some (.mechanic .livingMetal) := by
  unfold SimpleKeyword.ofName?
  have htr : "Living metal".trimAscii.copy = "Living metal" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Living metal" (by decide) (by decide)
  have hlow : "Living metal".map Char.toLower = "living metal" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 113.2c / 702.161a: Multiple instances of living metal on the same permanent are redundant
(`SimpleKeyword.isCumulative = false`). -/
theorem livingMetal_not_cumulative :
    (SimpleKeyword.mechanic .livingMetal).isCumulative = false := rfl

end SimpleKeyword

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.161a: Layer-3 text-changing effects leave `Keyword.livingMetal`
unchanged. -/
theorem applyTextChanges_livingMetal (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.livingMetal = Keyword.livingMetal := by
  change (if tcs.isEmpty then Keyword.livingMetal else _) = Keyword.livingMetal
  split <;> rfl

/-- CR 612.2 / 613.1c / 702.161a: Layer-3 text-changing effects leave
`KeywordAbility.livingMetalTypeMod` unchanged (it mentions card types `.artifact` and `.creature`,
neither a color word nor a creature/land subtype). -/
theorem applyTextChanges_livingMetalTypeMod (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs KeywordAbility.livingMetalTypeMod =
      KeywordAbility.livingMetalTypeMod := by
  unfold KeywordAbility.livingMetalTypeMod
  change (if tcs.isEmpty then _ else _) = _
  split
  · rfl
  · change TypeSetMod.mk SetOrAdd.add #[CardType.artifact, CardType.creature]
      (HasTextChange.applyTextChanges tcs #[]) #[] #[]
      (HasTextChange.applyTextChanges tcs #[]) #[] false false = _
    have hempty : ∀ (xs : Array CardSubtype), xs = #[] →
        HasTextChange.applyTextChanges tcs xs = #[] := by
      intro xs hx; subst hx
      change (if tcs.isEmpty || (#[] : Array CardSubtype).isEmpty then #[] else _) = #[]
      simp
    rw [hempty #[] rfl]

end HasTextChange

/-- CR 612.1 / 612.2 / 207.2a / 702.1 / 702.161a: Text-changing effects leave `Keyword.livingMetal`
unchanged. -/
theorem livingMetal_textChange_id (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.livingMetal = Keyword.livingMetal :=
  HasTextChange.applyTextChanges_livingMetal tcs

namespace KeywordAbility

/-- CR 702.161a: `KeywordAbility.ofSimpleName?` parses `"living metal"` to
`some Keyword.livingMetal`. -/
theorem ofSimpleName?_livingMetal :
    KeywordAbility.ofSimpleName? "living metal" = some Keyword.livingMetal := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "living metal".trimAscii.copy = "living metal" :=
    trimAscii_copy_eq_self_of_ends_non_ws "living metal" (by decide) (by decide)
  have hlow : "living metal".map Char.toLower = "living metal" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.livingMetal_ofName?]
  rfl

/-- CR 702.161a: `KeywordAbility.ofSimpleName?` parses capitalized Oracle text `"Living metal"` to
`some Keyword.livingMetal`. -/
theorem ofSimpleName?_livingMetal_title :
    KeywordAbility.ofSimpleName? "Living metal" = some Keyword.livingMetal := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Living metal".trimAscii.copy = "Living metal" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Living metal" (by decide) (by decide)
  have hlow : "Living metal".map Char.toLower = "living metal" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.livingMetal_ofName?]
  rfl

/-- CR 702.161a: `Keyword.livingMetal` matches `.simple (.mechanic .livingMetal)`. -/
theorem matchesTag_livingMetal :
    Keyword.livingMetal.matchesTag (.simple (.mechanic .livingMetal)) = true := rfl

/-- CR 702.161a: `Keyword.livingMetal` matches the simple keyword tag `.simple sk` if and only if
`sk = .mechanic .livingMetal`. -/
theorem matchesTag_livingMetal_simple_iff (sk : SimpleKeyword) :
    Keyword.livingMetal.matchesTag (.simple sk) = true ↔ sk = .mechanic .livingMetal := by
  change (SimpleKeyword.mechanic .livingMetal == sk) = true ↔ sk = .mechanic .livingMetal
  exact livingMetal_beq_simpleKeyword_iff sk

/-- CR 702.161a: `Keyword.livingMetal` never matches any parameterized keyword tag. -/
theorem matchesTag_livingMetal_param (pt : ParamKeywordTag) :
    Keyword.livingMetal.matchesTag (.param pt) = false := rfl

/-- CR 702.161a: A keyword `kw` matches the living metal tag `.simple (.mechanic .livingMetal)` if
and only if `kw = Keyword.livingMetal`. -/
theorem matchesTag_eq_simple_livingMetal_iff (kw : KeywordAbility) :
    kw.matchesTag (.simple (.mechanic .livingMetal)) = true ↔ kw = Keyword.livingMetal := by
  cases kw with
  | simple sk =>
    change (sk == SimpleKeyword.mechanic .livingMetal) = true ↔
      KeywordAbility.simple sk = Keyword.livingMetal
    rw [simpleKeyword_beq_livingMetal_iff]
    exact ⟨fun h => congrArg KeywordAbility.simple h, fun h => KeywordAbility.simple.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.161a: `KeywordAbility.hasTag ks (.simple (.mechanic .livingMetal))` agrees with
`KeywordAbility.hasLivingMetal ks`. -/
theorem hasTag_livingMetal_eq_hasLivingMetal (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .livingMetal)) =
      KeywordAbility.hasLivingMetal ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasLivingMetal_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.simple (.mechanic .livingMetal))) =
      (fun k : KeywordAbility => k == Keyword.livingMetal) := by
    funext k
    exact Bool.eq_iff_iff.mpr
      ((matchesTag_eq_simple_livingMetal_iff k).trans (keyword_beq_livingMetal_iff k).symm)
  exact congrArg (List.any ks.toList) hfn

/-- CR 702.161a: Exact `KeywordAbility.expand Keyword.livingMetal` definition: exclusively the
Layer-4 static ability `"During your turn, this permanent is an artifact creature in addition to
its other types."`. -/
theorem expand_livingMetal :
    KeywordAbility.expand Keyword.livingMetal =
      { staticAbilities := #[
          .continuous (some .isYourTurn) StaticAbility.scopeSelf
            (.modifyTypes KeywordAbility.livingMetalTypeMod)] } := rfl

/-- CR 702.161a: Living metal expands purely to its Layer-4 static ability, with zero triggered,
activated, special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_livingMetal_static :
    (KeywordAbility.expand Keyword.livingMetal).staticAbilities = #[
      .continuous (some .isYourTurn) StaticAbility.scopeSelf
        (.modifyTypes KeywordAbility.livingMetalTypeMod)] ∧
    (KeywordAbility.expand Keyword.livingMetal).triggeredAbilities = #[] ∧
    (KeywordAbility.expand Keyword.livingMetal).activatedAbilities = #[] ∧
    (KeywordAbility.expand Keyword.livingMetal).specialActions = #[] ∧
    (KeywordAbility.expand Keyword.livingMetal).additionalCosts = #[] ∧
    (KeywordAbility.expand Keyword.livingMetal).alternativeCosts = #[] ∧
    (KeywordAbility.expand Keyword.livingMetal).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.161a: Layer-3 text-changing effects neither add nor remove living metal
from any keyword array. -/
theorem hasLivingMetal_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasLivingMetal ks := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.livingMetal) =
        (k == Keyword.livingMetal) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.livingMetal) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.hasLivingMetal
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) =
    KeywordAbility.hasLivingMetal ks
  split
  · rfl
  · rw [hasLivingMetal_eq_any_list, hasLivingMetal_eq_any_list, Array.toList_map, List.any_map]
    have hcomp : ((· == Keyword.livingMetal) ∘ HasTextChange.applyTextChanges tcs) =
        (· == Keyword.livingMetal) := by
      funext k
      exact hsingle k
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.161a: Layer-3 text-changing effects preserve the exact number of
living metal instances in any keyword array. -/
theorem countSimple_applyTextChanges_livingMetal (tcs : Array TextChange)
    (ks : Array KeywordAbility) :
    KeywordAbility.countSimple (HasTextChange.applyTextChanges tcs ks) (.mechanic .livingMetal) =
      KeywordAbility.countSimple ks (.mechanic .livingMetal) := by
  have hsingle : ∀ k : KeywordAbility,
      (HasTextChange.applyTextChanges tcs k == Keyword.livingMetal) =
        (k == Keyword.livingMetal) := by
    intro k
    change ((if tcs.isEmpty then k else _) == Keyword.livingMetal) = _
    split
    · rfl
    · cases k <;> rfl
  change KeywordAbility.countSimple
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs))
      (.mechanic .livingMetal) =
    KeywordAbility.countSimple ks (.mechanic .livingMetal)
  split
  · rfl
  · unfold KeywordAbility.countSimple
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    have hstep : ∀ (n : Nat) (k : KeywordAbility),
        (if (HasTextChange.applyTextChanges tcs k == Keyword.livingMetal) = true then n + 1 else n) =
        (if (k == Keyword.livingMetal) = true then n + 1 else n) := by
      intro n k
      rw [hsingle k]
    have hfn :
        (fun n k =>
          if (HasTextChange.applyTextChanges tcs k == Keyword.livingMetal) = true then n + 1 else n) =
        (fun n k => if (k == Keyword.livingMetal) = true then n + 1 else n) := by
      funext n k; exact hstep n k
    exact congrArg (fun f => List.foldl f 0 ks.toList) hfn

/-! ### 2. CR 113.2c — Non-Cumulative Redundancy & Deduplication -/

/-- CR 113.2c / 702.161a: Multiple instances of living metal on the same permanent are redundant. -/
theorem livingMetal_not_cumulative : Keyword.livingMetal.isCumulative = false := rfl

/-- `KeywordAbility.hasLivingMetal ks = true` if and only if `Keyword.livingMetal ∈ ks`. -/
theorem hasLivingMetal_iff_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal ks = true ↔ Keyword.livingMetal ∈ ks := by
  rw [hasLivingMetal_eq_any_list, List.any_eq_true, ← Array.mem_toList_iff]
  constructor
  · rintro ⟨k, hmem, hbeq⟩
    rw [(keyword_beq_livingMetal_iff k).mp hbeq] at hmem
    exact hmem
  · intro hmem
    exact ⟨Keyword.livingMetal, hmem, rfl⟩

/-- `0 < KeywordAbility.countSimple ks (.mechanic .livingMetal)` if and only if
`KeywordAbility.hasLivingMetal ks = true`. -/
theorem countSimple_livingMetal_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.countSimple ks (.mechanic .livingMetal) ↔
      KeywordAbility.hasLivingMetal ks = true := by
  constructor
  · intro hpos
    cases h : KeywordAbility.hasLivingMetal ks with
    | true => rfl
    | false =>
      have hz := countSimple_livingMetal_eq_zero_of_not_hasLivingMetal h
      omega
  · exact countSimple_livingMetal_pos_of_hasLivingMetal

/-- CR 113.2c: Adding `Keyword.livingMetal` to a keyword array that already has living metal is a
no-op. -/
theorem add_livingMetal_of_hasLivingMetal {ks : Array KeywordAbility}
    (h : KeywordAbility.hasLivingMetal ks = true) :
    KeywordAbility.add ks Keyword.livingMetal = ks := by
  unfold add
  have hcont : ks.contains Keyword.livingMetal = true := h
  simp [livingMetal_not_cumulative, hcont]

/-- Adding `Keyword.livingMetal` guarantees `hasLivingMetal = true`. -/
theorem add_livingMetal_hasLivingMetal (ks : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal (KeywordAbility.add ks Keyword.livingMetal) = true := by
  by_cases h : KeywordAbility.hasLivingMetal ks = true
  · rw [add_livingMetal_of_hasLivingMetal h]; exact h
  · have hfalse : ks.contains Keyword.livingMetal = false := Bool.eq_false_iff.mpr h
    rw [hasLivingMetal_iff_mem]
    unfold add
    simp only [livingMetal_not_cumulative, hfalse, Bool.not_false, Bool.or_true, ↓reduceIte]
    exact Array.mem_push_self

/-- CR 113.2c: Adding `Keyword.livingMetal` twice is identical to adding it once. -/
theorem add_livingMetal_twice (ks : Array KeywordAbility) :
    KeywordAbility.add (KeywordAbility.add ks Keyword.livingMetal) Keyword.livingMetal =
      KeywordAbility.add ks Keyword.livingMetal :=
  add_livingMetal_of_hasLivingMetal (add_livingMetal_hasLivingMetal ks)

/-- Adding any keyword `k` yields `hasLivingMetal = true` iff `ks` already had living metal or
`k = Keyword.livingMetal`. -/
theorem add_hasLivingMetal_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasLivingMetal (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasLivingMetal ks = true ∨ k = Keyword.livingMetal := by
  rw [hasLivingMetal_iff_mem, hasLivingMetal_iff_mem]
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
      · exact (hasLivingMetal_iff_mem ks).mp hcont

/-- CR 113.2c: Merging two living metal instances deduplicates to a single entry. -/
theorem merge_livingMetal_dedup :
    KeywordAbility.merge #[Keyword.livingMetal] #[Keyword.livingMetal] =
      #[Keyword.livingMetal] := by
  have hlm : KeywordAbility.hasLivingMetal #[Keyword.livingMetal] = true :=
    (hasLivingMetal_iff_mem _).mpr (by simp)
  unfold merge
  simp [add_livingMetal_of_hasLivingMetal hlm]

/-- CR 113.2c: Merging `#[Keyword.livingMetal]` into an array that already has living metal is a
no-op. -/
theorem merge_livingMetal_of_hasLivingMetal {ks : Array KeywordAbility}
    (h : KeywordAbility.hasLivingMetal ks = true) :
    KeywordAbility.merge ks #[Keyword.livingMetal] = ks := by
  unfold merge
  simp [add_livingMetal_of_hasLivingMetal h]

private theorem foldl_add_hasLivingMetal_iff (xs : List KeywordAbility)
    (a : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal (xs.foldl add a) = true ↔
      KeywordAbility.hasLivingMetal a = true ∨ Keyword.livingMetal ∈ xs := by
  induction xs generalizing a with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (add a k), add_hasLivingMetal_iff]
    constructor
    · rintro ((ha | rfl) | hrest)
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hrest)
    · rintro (ha | (rfl | hrest))
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hrest

/-- Merging two keyword arrays has living metal iff either input array has living metal. -/
theorem merge_hasLivingMetal_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasLivingMetal a = true ∨ KeywordAbility.hasLivingMetal b = true := by
  unfold merge
  rw [← Array.foldl_toList, foldl_add_hasLivingMetal_iff, Array.mem_toList_iff,
    ← hasLivingMetal_iff_mem]

/-- CR 113.2c: Adding `Keyword.livingMetal` to an array with at most one living metal instance
produces exactly one living metal instance. -/
theorem countSimple_add_livingMetal_of_le_one {ks : Array KeywordAbility}
    (hle : KeywordAbility.countSimple ks (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks Keyword.livingMetal)
      (.mechanic .livingMetal) = 1 := by
  by_cases h : KeywordAbility.hasLivingMetal ks = true
  · rw [add_livingMetal_of_hasLivingMetal h]
    have hpos := countSimple_livingMetal_pos_of_hasLivingMetal h
    omega
  · have hfalse : KeywordAbility.hasLivingMetal ks = false := Bool.eq_false_iff.mpr h
    have hz := countSimple_livingMetal_eq_zero_of_not_hasLivingMetal hfalse
    have hcont : ks.contains Keyword.livingMetal = false := hfalse
    unfold add
    simp only [livingMetal_not_cumulative, hcont, Bool.not_false, Bool.or_true, ↓reduceIte]
    rw [countSimple_livingMetal_push, hz]
    have hbeq : (Keyword.livingMetal == Keyword.livingMetal) = true := rfl
    simp [hbeq]

/-- CR 113.2c: Adding any keyword `k` to an array with at most one living metal instance preserves
`countSimple ... (.mechanic .livingMetal) ≤ 1`. -/
theorem countSimple_add_livingMetal_le_one (ks : Array KeywordAbility) (k : KeywordAbility)
    (hle : KeywordAbility.countSimple ks (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.add ks k) (.mechanic .livingMetal) ≤ 1 := by
  by_cases hk : (k == Keyword.livingMetal) = true
  · have heq : k = Keyword.livingMetal := (keyword_beq_livingMetal_iff k).mp hk
    subst heq
    rw [countSimple_add_livingMetal_of_le_one hle]
    exact Nat.le_refl 1
  · unfold add
    split
    · rw [countSimple_livingMetal_push]
      have hkF : (k == Keyword.livingMetal) = false := Bool.eq_false_iff.mpr hk
      simp only [hkF, Bool.false_eq_true, ↓reduceIte]
      omega
    · exact hle

/-- CR 113.2c: Merging any keyword array `b` into an array `a` with at most one living metal
instance never exceeds one living metal instance. -/
theorem countSimple_merge_livingMetal_le_one (a b : Array KeywordAbility)
    (hle : KeywordAbility.countSimple a (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (KeywordAbility.merge a b) (.mechanic .livingMetal) ≤ 1 := by
  unfold merge
  rw [← Array.foldl_toList]
  induction b.toList generalizing a with
  | nil => exact hle
  | cons k rest ih =>
    simp only [List.foldl_cons]
    exact ih (add a k) (countSimple_add_livingMetal_le_one a k hle)

private theorem foldl_merge_hasLivingMetal_iff (xss : List (Array KeywordAbility))
    (acc : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal (xss.foldl merge acc) = true ↔
      KeywordAbility.hasLivingMetal acc = true ∨
        ∃ ks ∈ xss, KeywordAbility.hasLivingMetal ks = true := by
  induction xss generalizing acc with
  | nil => simp
  | cons ks rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (merge acc ks), merge_hasLivingMetal_iff]
    constructor
    · rintro ((hacc | hks) | ⟨ys, hys, hlm⟩)
      · exact Or.inl hacc
      · exact Or.inr ⟨ks, Or.inl rfl, hks⟩
      · exact Or.inr ⟨ys, Or.inr hys, hlm⟩
    · rintro (hacc | ⟨ys, (rfl | hys), hlm⟩)
      · exact Or.inl (Or.inl hacc)
      · exact Or.inl (Or.inr hlm)
      · exact Or.inr ⟨ys, hys, hlm⟩

/-- `KeywordAbility.mergeAll kss` has living metal iff some input array in `kss` has living
metal. -/
theorem mergeAll_hasLivingMetal_iff (kss : Array (Array KeywordAbility)) :
    KeywordAbility.hasLivingMetal (KeywordAbility.mergeAll kss) = true ↔
      ∃ ks ∈ kss, KeywordAbility.hasLivingMetal ks = true := by
  unfold mergeAll
  rw [← Array.foldl_toList, foldl_merge_hasLivingMetal_iff]
  have hempty : KeywordAbility.hasLivingMetal #[] = false := by
    simp [KeywordAbility.hasLivingMetal, KeywordAbility.hasSimple]
  simp only [hempty, Bool.false_eq_true, false_or, Array.mem_toList_iff]

/-- CR 113.2c: `KeywordAbility.mergeAll kss` unconditionally contains at most one
`Keyword.livingMetal` instance, regardless of how many living metal entries appear across
`kss`. -/
theorem countSimple_mergeAll_livingMetal_le_one (kss : Array (Array KeywordAbility)) :
    KeywordAbility.countSimple (KeywordAbility.mergeAll kss) (.mechanic .livingMetal) ≤ 1 := by
  unfold mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xss : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.countSimple acc (.mechanic .livingMetal) ≤ 1 →
      KeywordAbility.countSimple (xss.foldl merge acc) (.mechanic .livingMetal) ≤ 1 by
    exact this kss.toList #[] (by decide)
  intro xss
  induction xss with
  | nil => intro acc hacc; exact hacc
  | cons ks rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    exact ih (merge acc ks) (countSimple_merge_livingMetal_le_one acc ks hacc)

end KeywordAbility

/-! ### 3. CR 113.7a — LKI `EventObject` Consistency & `viewHasKeywordWith` -/

namespace EventObject

/-- CR 113.7a / 702.161a: `EventObject.hasSimpleKeyword o (.mechanic .livingMetal)` agrees with
`KeywordAbility.hasLivingMetal o.keywords`. -/
theorem hasSimpleKeyword_livingMetal_eq_hasLivingMetal (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .livingMetal) = KeywordAbility.hasLivingMetal o.keywords := rfl

/-- CR 113.7a / 702.161a: `o.hasSimpleKeyword (.mechanic .livingMetal) = true` iff
`Keyword.livingMetal ∈ o.keywords`. -/
theorem hasSimpleKeyword_livingMetal_iff_mem (o : EventObject) :
    o.hasSimpleKeyword (.mechanic .livingMetal) = true ↔ Keyword.livingMetal ∈ o.keywords :=
  KeywordAbility.hasLivingMetal_iff_mem o.keywords

/-- CR 113.7a / 702.161a: Reconstructing a `CardDef` from an `EventObject` with `printed = none`
preserves living metal (neither changeling merging nor toxic injection adds or removes living
metal). -/
theorem hasSimpleKeyword_livingMetal_toCardDef_none (o : EventObject) (hpr : o.printed = none) :
    o.toCardDef.hasSimpleKeyword (.mechanic .livingMetal) =
      o.hasSimpleKeyword (.mechanic .livingMetal) := by
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasLivingMetal (if cond then kws.push (.toxic o.toxic) else kws) =
        KeywordAbility.hasLivingMetal kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasLivingMetal_push]
      change (KeywordAbility.hasLivingMetal kws || false) = KeywordAbility.hasLivingMetal kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasLivingMetal
      (if o.changeling = true then KeywordAbility.merge o.keywords #[Keyword.changeling]
       else o.keywords) = KeywordAbility.hasLivingMetal o.keywords := by
    cases o.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasLivingMetal_iff]
      have hne : KeywordAbility.hasLivingMetal #[Keyword.changeling] = false := by
        rw [hasLivingMetal_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasLivingMetal o.toCardDef.keywords =
    KeywordAbility.hasLivingMetal o.keywords
  unfold EventObject.toCardDef
  simp only [hpr]
  rw [htoxic, hch]

/-- CR 113.7a / 702.161a: Reconstructing a `CardDef` from an `EventObject` with `printed = some c`
yields `c.hasSimpleKeyword (.mechanic .livingMetal)`. -/
theorem hasSimpleKeyword_livingMetal_toCardDef_some (o : EventObject) (c : CardDef)
    (hpr : o.printed = some c) :
    o.toCardDef.hasSimpleKeyword (.mechanic .livingMetal) =
      c.hasSimpleKeyword (.mechanic .livingMetal) := by
  unfold EventObject.toCardDef
  simp [hpr]

end EventObject

/-! ### 4. CR 122.1b — No Living Metal Keyword Counter Exists -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grants `Keyword.livingMetal`. -/
theorem grantedKeyword?_ne_livingMetal (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.livingMetal := by
  cases k <;> simp [grantedKeyword?, Keyword.livingMetal]

end CounterKind

namespace EvalExpr

/-- CR 113.7a / 702.161a: Evaluating an `ObjectPred.hasKeyword` living metal test against any LKI
`EventObject` view agrees with `KeywordAbility.hasLivingMetal eo.keywords`. -/
theorem viewHasKeywordWith_lki_livingMetal (ops : CharacteristicOps) (g : Game)
    (eo : EventObject) :
    viewHasKeywordWith ops g (.lki eo) (.simple (.mechanic .livingMetal)) =
      KeywordAbility.hasLivingMetal eo.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  rw [KeywordAbility.hasTag_livingMetal_eq_hasLivingMetal]
  cases KeywordAbility.hasLivingMetal eo.keywords <;> rfl

/-- CR 113.7a / 702.161a: Evaluating an `ObjectPred.hasKeyword` living metal test against any live
LKI-snapshot `GameObject` view (`o.isLkiSnapshot = true`) agrees with
`KeywordAbility.hasLivingMetal o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lkiSnapshot_livingMetal (ops : CharacteristicOps) (g : Game)
    (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops g (.live o) (.simple (.mechanic .livingMetal)) =
      KeywordAbility.hasLivingMetal o.printed.keywords := by
  unfold viewHasKeywordWith
  dsimp only
  simp only [hlki, ↓reduceIte]
  unfold Game.staticLkiHasKeyword
  rw [KeywordAbility.hasTag_livingMetal_eq_hasLivingMetal]
  cases KeywordAbility.hasLivingMetal o.printed.keywords <;> rfl

end EvalExpr

namespace Game

/-- CR 113.7a / 702.161a: `staticLkiHasKeyword` for the living metal tag agrees with
`KeywordAbility.hasLivingMetal` on the LKI snapshot's frozen keywords. -/
theorem staticLkiHasKeyword_livingMetal (o : GameObject) :
    staticLkiHasKeyword o (.simple (.mechanic .livingMetal)) =
      KeywordAbility.hasLivingMetal o.printed.keywords := by
  unfold staticLkiHasKeyword
  rw [KeywordAbility.hasTag_livingMetal_eq_hasLivingMetal]
  cases KeywordAbility.hasLivingMetal o.printed.keywords <;> rfl

private theorem foldl_keywordCounters_hasLivingMetal_false (o : GameObject)
    (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility)
    (hnone : ∀ p ∈ entries, p.2 ≠ Keyword.livingMetal)
    (hacc : KeywordAbility.hasLivingMetal acc = false) :
    KeywordAbility.hasLivingMetal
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
    have hrest : ∀ q ∈ rest, q.2 ≠ Keyword.livingMetal :=
      fun q hq => hnone q (List.mem_cons_of_mem _ hq)
    have hkw : kw ≠ Keyword.livingMetal := hnone (k, kw) List.mem_cons_self
    simp only [List.foldl_cons]
    apply ih _ hrest
    split
    · apply Bool.eq_false_iff.mpr
      intro hmem
      rw [KeywordAbility.merge_hasLivingMetal_iff] at hmem
      rcases hmem with haccT | hkwArr
      · exact Bool.noConfusion (hacc.symm.trans haccT)
      · rw [KeywordAbility.hasLivingMetal_iff_mem] at hkwArr
        split at hkwArr
        · exact hkw (Array.eq_of_mem_replicate hkwArr).symm
        · rw [← Array.mem_toList_iff] at hkwArr
          simp only [List.mem_singleton] at hkwArr
          exact hkw hkwArr.symm
    · exact hacc

/-- CR 122.1b / 702.161a: Keyword counters on `o` never grant `Keyword.livingMetal`. -/
theorem keywordCounterAbilities_hasLivingMetal_false (o : GameObject) :
    KeywordAbility.hasLivingMetal (keywordCounterAbilities o) = false := by
  unfold keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.hasLivingMetal, KeywordAbility.hasSimple]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnone : ∀ p ∈ CounterKind.keywordCounters.toList, p.2 ≠ Keyword.livingMetal := by
      intro p hp
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp [hgk] at hmap
        subst hmap
        intro heq
        exact CounterKind.grantedKeyword?_ne_livingMetal k (hgk.trans (congrArg some heq))
    exact foldl_keywordCounters_hasLivingMetal_false o CounterKind.keywordCounters.toList #[]
      hnone (by simp [KeywordAbility.hasLivingMetal, KeywordAbility.hasSimple])

/-- CR 122.1b / 113.2c: `keywordCounterAbilities o` always contains zero `Keyword.livingMetal`
instances. -/
theorem keywordCounterAbilities_livingMetal_count_zero (o : GameObject) :
    KeywordAbility.countSimple (keywordCounterAbilities o) (.mechanic .livingMetal) = 0 :=
  countSimple_livingMetal_eq_zero_of_not_hasLivingMetal
    (keywordCounterAbilities_hasLivingMetal_false o)

/-! ### 5. CR 101.2 / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a — Zone Scope, LKI, Face-Down, Snapshot & Layer 6 -/

/-- CR 113.6 / 702.161a / 702.178b: Living metal functions exclusively on the battlefield. -/
theorem keywordFunctionsInZone_livingMetal (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.livingMetal = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.161a: Living metal is a static ability and produces no triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_livingMetal_empty :
    expandedKeywordTriggers #[Keyword.livingMetal] = #[] := rfl

/-- CR 702.161a: Any multiplicity of `Keyword.livingMetal` expands to zero triggered abilities in
`expandedKeywordTriggers`. -/
theorem expandedKeywordTriggers_livingMetal_replicate (n : Nat) :
    expandedKeywordTriggers (Array.replicate n Keyword.livingMetal) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_replicate]
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

private def resolveProtStepLivingMetal (src : GameObject) (cmdId? : Option ColorSet)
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

private theorem resolveProtStepLivingMetal_hasLivingMetal (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.hasLivingMetal
      (resolveProtStepLivingMetal src cmdId? dropUnchosen acc k) =
      (KeywordAbility.hasLivingMetal acc || (k == Keyword.livingMetal)) := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.hasLivingMetal
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
        KeywordAbility.hasLivingMetal a := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, hasLivingMetal_push]
        change (KeywordAbility.hasLivingMetal a || false) = KeywordAbility.hasLivingMetal a
        exact Bool.or_false _
  unfold resolveProtStepLivingMetal
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.livingMetal) = false := rfl
    rw [hne, Bool.or_false]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasLivingMetal_push]; exact Bool.or_false _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasLivingMetal_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
        | none =>
          dsimp only
          split
          · rfl
          · rw [hasLivingMetal_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [hasLivingMetal_push]; exact Bool.or_false _
    | _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.livingMetal) = false := rfl
    rw [hne, Bool.or_false]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasLivingMetal_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
          | none =>
            dsimp only
            split
            · rfl
            · rw [hasLivingMetal_push]; exact Bool.or_false _
        | _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
      | _ => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
    | none => dsimp only; rw [hasLivingMetal_push]; exact Bool.or_false _
  | _ => exact hasLivingMetal_push acc _

private theorem resolveProtectionKeywords_foldl_hasLivingMetal (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.hasLivingMetal
      (ks.foldl (resolveProtStepLivingMetal src cmdId? dropUnchosen) acc) =
      (KeywordAbility.hasLivingMetal acc || ks.any (· == Keyword.livingMetal)) := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, resolveProtStepLivingMetal_hasLivingMetal, Bool.or_assoc]

/-- Resolving source-bound protection/hexproof keywords never adds or removes
`Keyword.livingMetal`. -/
theorem resolveProtectionKeywords_hasLivingMetal (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasLivingMetal (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasLivingMetal ks := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepLivingMetal src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_hasLivingMetal, hasLivingMetal_eq_any_list ks]
  have hempty : KeywordAbility.hasLivingMetal #[] = false := by
    simp [KeywordAbility.hasLivingMetal, KeywordAbility.hasSimple]
  rw [hempty]
  exact Bool.false_or _

private theorem resolveProtStepLivingMetal_countSimple_livingMetal (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool) (acc : Array KeywordAbility)
    (k : KeywordAbility) :
    KeywordAbility.countSimple
      (resolveProtStepLivingMetal src cmdId? dropUnchosen acc k) (.mechanic .livingMetal) =
      KeywordAbility.countSimple acc (.mechanic .livingMetal) +
        if (k == Keyword.livingMetal) then 1 else 0 := by
  have hcmdFold : ∀ (cols : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
      KeywordAbility.countSimple
        (cols.foldl (fun a c =>
          if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a)
        (.mechanic .livingMetal) =
        KeywordAbility.countSimple a (.mechanic .livingMetal) := by
    intro cols cmdCI
    induction cols with
    | nil => intro a; rfl
    | cons c rest ihc =>
      intro a
      simp only [List.foldl_cons]
      split
      · exact ihc a
      · rw [ihc, countSimple_livingMetal_push]
        change KeywordAbility.countSimple a (.mechanic .livingMetal) +
          (if false = true then 1 else 0) = _
        simp
  unfold resolveProtStepLivingMetal
  cases k with
  | protection q =>
    have hne : (KeywordAbility.protection q == Keyword.livingMetal) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q with
    | chosenCardType =>
      cases src.status.chosenCardType with
      | some _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_livingMetal_push]; exact Nat.add_zero _
    | color cr =>
      cases cr with
      | chosenOnSource =>
        cases src.status.chosenColor with
        | some _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_livingMetal_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
    | subtype sr =>
      cases sr with
      | chosenOnSource =>
        cases src.status.chosenCreatureType with
        | some _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
        | none =>
          dsimp only
          split
          · rfl
          · rw [countSimple_livingMetal_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
    | notInCommanderIdentity =>
      cases cmdId? with
      | some cmdCI => exact hcmdFold Color.all cmdCI acc
      | none =>
        dsimp only
        split
        · rfl
        · rw [countSimple_livingMetal_push]; exact Nat.add_zero _
    | _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
  | hexproof q? =>
    have hne : (KeywordAbility.hexproof q? == Keyword.livingMetal) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    cases q? with
    | some q =>
      cases q with
      | color cr =>
        cases cr with
        | chosenOnSource =>
          cases src.status.chosenColor with
          | some _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_livingMetal_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
      | subtype sr =>
        cases sr with
        | chosenOnSource =>
          cases src.status.chosenCreatureType with
          | some _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
          | none =>
            dsimp only
            split
            · rfl
            · rw [countSimple_livingMetal_push]; exact Nat.add_zero _
        | _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
      | _ => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
    | none => dsimp only; rw [countSimple_livingMetal_push]; exact Nat.add_zero _
  | _ => exact countSimple_livingMetal_push acc _

private theorem resolveProtectionKeywords_foldl_countSimple_livingMetal (src : GameObject)
    (cmdId? : Option ColorSet) (dropUnchosen : Bool)
    (ks : List KeywordAbility) (acc : Array KeywordAbility) :
    KeywordAbility.countSimple
      (ks.foldl (resolveProtStepLivingMetal src cmdId? dropUnchosen) acc)
      (.mechanic .livingMetal) =
      KeywordAbility.countSimple acc (.mechanic .livingMetal) +
        ks.foldl (fun n k => if k == Keyword.livingMetal then n + 1 else n) 0 := by
  induction ks generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, resolveProtStepLivingMetal_countSimple_livingMetal]
    by_cases hk : (k == Keyword.livingMetal) = true
    · simp only [hk, ↓reduceIte]
      rw [list_countLivingMetal_foldl rest 1]
      omega
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- Resolving source-bound protection/hexproof keywords preserves the exact count of
`Keyword.livingMetal`. -/
theorem resolveProtectionKeywords_countSimple_livingMetal (src : GameObject)
    (ks : Array KeywordAbility) (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.countSimple (resolveProtectionKeywords src ks dropUnchosen cmdId?)
      (.mechanic .livingMetal) =
      KeywordAbility.countSimple ks (.mechanic .livingMetal) := by
  have hdef : resolveProtectionKeywords src ks dropUnchosen cmdId? =
      ks.toList.foldl (resolveProtStepLivingMetal src cmdId? dropUnchosen) #[] := by
    unfold resolveProtectionKeywords
    rw [← Array.foldl_toList]
    rfl
  rw [hdef, resolveProtectionKeywords_foldl_countSimple_livingMetal]
  unfold KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact Nat.zero_add _

/-- CR 113.7a / 702.161a: On an LKI snapshot, `baseKeywordsWithCounters` preserves the snapshot's
recorded living metal status. -/
theorem baseKeywordsWithCounters_lki_hasLivingMetal (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.hasLivingMetal (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasLivingMetal o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_hasLivingMetal o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.161a: A face-down masked non-LKI object has no living metal in
`baseKeywordsWithCounters` (printed abilities are masked and no keyword counter grants living
metal). -/
theorem baseKeywordsWithCounters_faceDown_hasLivingMetal (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasLivingMetal (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, hfd]
  exact keywordCounterAbilities_hasLivingMetal_false o

/-- CR 613.1a / 613.1c / 122.1b / 702.161a: A face-up non-LKI object has living metal in
`baseKeywordsWithCounters` iff its Layer-1 copy-evaluated base card has living metal (regardless of
Layer-3 text changes or keyword counters). -/
theorem baseKeywordsWithCounters_faceUp_hasLivingMetal (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.hasLivingMetal (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasLivingMetal (g.baseCard o).keywords := by
  apply Bool.eq_iff_iff.mpr
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.merge_hasLivingMetal_iff, resolveProtectionKeywords_hasLivingMetal,
    keywordCounterAbilities_hasLivingMetal_false]
  by_cases hemp : (g.evalLayer3 o).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasLivingMetal_applyTextChanges, or_false]

/-- CR 113.7a / 702.161a: On an LKI snapshot, `Game.hasLivingMetal` evaluates directly to
`KeywordAbility.hasLivingMetal o.printed.keywords`. -/
theorem hasLivingMetal_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.hasLivingMetal o = KeywordAbility.hasLivingMetal o.printed.keywords := by
  unfold hasLivingMetal hasSimpleKeyword currentKeywords evalLayer6Aux evalLayer6Step
    evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_hasLivingMetal o o.printed.keywords false

/-- CR 113.7a / 702.161a: Reconstructing an `EventObject` snapshot via
`lkiEventObjectAsGameObject` preserves living metal in `Game.hasLivingMetal`. -/
theorem hasLivingMetal_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.hasLivingMetal (lkiEventObjectAsGameObject eo prepared) =
      eo.hasSimpleKeyword (.mechanic .livingMetal) := by
  rw [hasLivingMetal_lkiSnapshot g (lkiEventObjectAsGameObject eo prepared) rfl]
  have htoxic : ∀ (kws : Array KeywordAbility) (cond : Bool),
      KeywordAbility.hasLivingMetal (if cond then kws.push (.toxic eo.toxic) else kws) =
        KeywordAbility.hasLivingMetal kws := by
    intro kws cond
    cases cond with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [hasLivingMetal_push]
      change (KeywordAbility.hasLivingMetal kws || false) = KeywordAbility.hasLivingMetal kws
      exact Bool.or_false _
  have hch : KeywordAbility.hasLivingMetal
      (if eo.changeling = true then KeywordAbility.merge eo.keywords #[Keyword.changeling]
       else eo.keywords) = KeywordAbility.hasLivingMetal eo.keywords := by
    cases eo.changeling with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [KeywordAbility.merge_hasLivingMetal_iff]
      have hne : KeywordAbility.hasLivingMetal #[Keyword.changeling] = false := by
        rw [hasLivingMetal_eq_any_list]; rfl
      simp [hne]
  change KeywordAbility.hasLivingMetal (lkiEventObjectAsGameObject eo prepared).printed.keywords =
    KeywordAbility.hasLivingMetal eo.keywords
  unfold lkiEventObjectAsGameObject
  dsimp only
  rw [htoxic, hch]

/-- CR 613.1f / 702.161a: `"loses all abilities"` (`AbilityRemoval.all`) removes living metal in
Layer 6. -/
theorem applyLayer6Removal_all_hasLivingMetal (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.hasLivingMetal (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.hasLivingMetal, KeywordAbility.hasSimple]

/-- CR 613.1f / 702.161a: `"loses indestructible"` leaves living metal untouched. -/
theorem applyLayer6Removal_loseIndestructible_hasLivingMetal (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.hasLivingMetal
      (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasLivingMetal st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasLivingMetal_iff_mem, KeywordAbility.hasLivingMetal_iff_mem,
      Array.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩
  · rfl

/-- CR 613.1f / 702.161a: `"loses [keywords]"` removes living metal in Layer 6 when
`Keyword.livingMetal ∈ ks`. -/
theorem applyLayer6Removal_loseLivingMetal_hasLivingMetal (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hmem : Keyword.livingMetal ∈ ks) :
    KeywordAbility.hasLivingMetal
      (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw = false := by
  dsimp only [applyLayer6Removal]
  simp only [↓reduceIte]
  apply Bool.eq_false_iff.mpr
  intro hlm
  rw [KeywordAbility.hasLivingMetal_iff_mem, Array.mem_filter] at hlm
  rcases hlm with ⟨_, hkeep⟩
  simp only [Bool.not_eq_true', ← Array.any_toList, List.any_eq_false] at hkeep
  have hbad := hkeep Keyword.livingMetal (Array.mem_toList_iff.mpr hmem)
  exact hbad rfl

/-- CR 613.1f / 702.161a: `"loses [keywords]"` leaves living metal untouched when
`Keyword.livingMetal ∉ ks`. -/
theorem applyLayer6Removal_loseKeywords_preserves_livingMetal (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (hnot : Keyword.livingMetal ∉ ks) :
    KeywordAbility.hasLivingMetal
      (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.hasLivingMetal st.kw := by
  dsimp only [applyLayer6Removal]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [KeywordAbility.hasLivingMetal_iff_mem, KeywordAbility.hasLivingMetal_iff_mem,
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
        have hsk : sk = .mechanic .livingMetal := (simpleKeyword_beq_livingMetal_iff sk).mp hmatch
        subst hsk
        exact hnot hr'
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | ward _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
  · rfl

/-- CR 613.1f / 113.2c: Layer-6 ability removals never increase the count of living metal
instances. -/
theorem applyLayer6Removal_countSimple_livingMetal_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.countSimple (applyLayer6Removal trackKw isOnBf rem st).kw
      (.mechanic .livingMetal) ≤
      KeywordAbility.countSimple st.kw (.mechanic .livingMetal) := by
  cases rem with
  | none => exact Nat.le_refl _
  | loseIndestructible =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_livingMetal_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    dsimp only [applyLayer6Removal]
    split
    · exact array_filter_countSimple_livingMetal_le st.kw _
    · exact Nat.le_refl _
  | all =>
    change KeywordAbility.countSimple #[] (.mechanic .livingMetal) ≤ _
    exact Nat.zero_le _

/-- CR 613.1f / 702.161a: Any Layer-6 entry whose `addKw` contains living metal grants living metal
in `Layer6State.kw` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasLivingMetal_of_addLivingMetal (mode : Layer6Mode) (isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hadd : KeywordAbility.hasLivingMetal e.addKw = true) :
    KeywordAbility.hasLivingMetal (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasLivingMetal_iff _ _).mpr (Or.inr hadd)
  | statics =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasLivingMetal_iff _ _).mpr (Or.inr hadd)
  | full =>
    simp only [↓reduceIte]
    exact (KeywordAbility.merge_hasLivingMetal_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 113.2c: Applying any Layer-6 entry preserves the single-instance living metal
bound `countSimple ... (.mechanic .livingMetal) ≤ 1`. -/
theorem applyLayer6Entry_countSimple_livingMetal_le_one (mode : Layer6Mode)
    (trackKw isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (applyLayer6Entry mode trackKw isOnBf tsOf cur e).kw
      (.mechanic .livingMetal) ≤ 1 := by
  have hbase : KeywordAbility.countSimple
      (applyLayer6Removal trackKw isOnBf e.rem cur).kw (.mechanic .livingMetal) ≤ 1 :=
    Nat.le_trans (applyLayer6Removal_countSimple_livingMetal_le trackKw isOnBf e.rem cur) hle
  unfold applyLayer6Entry
  cases mode with
  | keywords =>
    exact KeywordAbility.countSimple_merge_livingMetal_le_one _ _ hbase
  | statics =>
    cases trackKw with
    | true =>
      exact KeywordAbility.countSimple_merge_livingMetal_le_one _ _ hbase
    | false =>
      exact hbase
  | full =>
    exact KeywordAbility.countSimple_merge_livingMetal_le_one _ _ hbase

/-- CR 613.1f / 702.161a: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.hasLivingMetal`. -/
theorem evalLayer6Fast_hasLivingMetal_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasLivingMetal (g.evalLayer6Fast o).kw =
      KeywordAbility.hasLivingMetal (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasLivingMetal (g.evalLayer6Fast_kw o)

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed living metal. -/
theorem mkLayer6InitState_masked_hasLivingMetal (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasLivingMetal
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  simp [mkLayer6InitState, KeywordAbility.hasLivingMetal, KeywordAbility.hasSimple]

/-- CR 613.1a,c,f / 702.161a: For any unmasked, unstripped object, `mkLayer6InitState` preserves
`KeywordAbility.hasLivingMetal bc.keywords` when tracking keywords (`trackKw = true`),
regardless of Layer-3 text changes. -/
theorem mkLayer6InitState_faceUp_hasLivingMetal (mode : Layer6Mode)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.hasLivingMetal
      (mkLayer6InitState mode true o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw =
      KeywordAbility.hasLivingMetal bc.keywords := by
  unfold mkLayer6InitState
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Bool.and_false]
  rw [resolveProtectionKeywords_hasLivingMetal]
  by_cases hemp : oTcs.isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte,
      KeywordAbility.hasLivingMetal_applyTextChanges]

/-- CR 613.1f / 113.2c: `mkLayer6InitState` produces at most as many living metal instances as the
evaluated base card's printed `keywords`. -/
theorem mkLayer6InitState_countSimple_livingMetal_le (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (isMaskedOrStripped : Bool) (initBaseTs : Nat × Nat) :
    KeywordAbility.countSimple
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        isMaskedOrStripped initBaseTs).kw (.mechanic .livingMetal) ≤
      KeywordAbility.countSimple bc.keywords (.mechanic .livingMetal) := by
  unfold mkLayer6InitState
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · dsimp only
      rw [resolveProtectionKeywords_countSimple_livingMetal]
      split
      · exact Nat.le_refl _
      · rw [KeywordAbility.countSimple_applyTextChanges_livingMetal]
        exact Nat.le_refl _

/-- CR 101.2 / 613.1f / 113.2c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering) never increases the count of living metal instances. -/
theorem finalizeLayer6State_countSimple_livingMetal_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.countSimple
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw
      (.mechanic .livingMetal) ≤
      KeywordAbility.countSimple st.kw (.mechanic .livingMetal) := by
  unfold finalizeLayer6State
  dsimp only
  split
  · split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_countSimple_livingMetal_le true true _ st
    · exact Nat.le_refl _
  · split
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_livingMetal_le true true _ st
      · exact Nat.le_refl _
    · dsimp only
      split
      · split
        · exact Nat.le_refl _
        · exact applyLayer6Removal_countSimple_livingMetal_le true true _ st
      · exact Nat.le_refl _

/-- CR 613.1f / 113.2c: The Layer-6 dependency/timestamp fixpoint loop `evalLayer6Loop`
preserves `countSimple ... (.mechanic .livingMetal) ≤ 1` across arbitrary numbers of grants,
counters, and removals. -/
theorem evalLayer6Loop_countSimple_livingMetal_le_one (mode : Layer6Mode) (trackKw isOnBf : Bool)
    (tsOf : Layer6UnifiedEntry → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (fuel : Nat) (rem : Array Layer6UnifiedEntry) (cur : Layer6State)
    (hle : KeywordAbility.countSimple cur.kw (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple
      (evalLayer6Loop entryApplies (applyLayer6Entry mode trackKw isOnBf tsOf) fuel rem cur).kw
      (.mechanic .livingMetal) ≤ 1 := by
  induction fuel generalizing rem cur with
  | zero => exact hle
  | succ f ih =>
    unfold evalLayer6Loop
    dsimp only
    split
    · exact ih _ _
        (applyLayer6Entry_countSimple_livingMetal_le_one mode trackKw isOnBf tsOf cur _ hle)
    · exact hle

/-- CR 613.1f / 113.2c: `runLayer6Entries` preserves
`countSimple ... (.mechanic .livingMetal) ≤ 1` whenever `initState` has at most one living metal
instance and `finalize` does not increase living metal count. -/
theorem runLayer6Entries_countSimple_livingMetal_le_one (needStaticsTs : Bool)
    (mode : Layer6Mode) (trackKw isOnBf : Bool) (oObjTs : Unit → Nat × Nat)
    (mkResolveTs : (Nat × Nat) → L6TsSource → Nat × Nat)
    (entryApplies : Layer6State → Layer6UnifiedEntry → Bool)
    (finalize : Layer6State → Layer6State)
    (hfin : ∀ s, KeywordAbility.countSimple (finalize s).kw (.mechanic .livingMetal) ≤
      KeywordAbility.countSimple s.kw (.mechanic .livingMetal))
    (pending : Array (L6TsSource × Layer6UnifiedEntry)) (initState : Layer6State)
    (hle : KeywordAbility.countSimple initState.kw (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple
      (runLayer6Entries needStaticsTs mode trackKw isOnBf oObjTs mkResolveTs entryApplies
        finalize pending initState).kw (.mechanic .livingMetal) ≤ 1 := by
  unfold runLayer6Entries
  dsimp only
  split
  · exact Nat.le_trans (hfin initState) hle
  · split
    · split
      · exact Nat.le_trans (hfin _)
          (applyLayer6Entry_countSimple_livingMetal_le_one mode trackKw isOnBf _ initState _ hle)
      · exact Nat.le_trans (hfin initState) hle
    · exact Nat.le_trans (hfin _)
        (evalLayer6Loop_countSimple_livingMetal_le_one mode trackKw isOnBf _ entryApplies _ _
          initState hle)

/-- CR 613.1f / 113.2c: Full Layer-6 evaluation (`evalLayer6Aux`) produces at most one living
metal instance on any object whose base card (or LKI snapshot) has at most one printed living metal
instance (`hle`), regardless of Auras, Equipment, static abilities, or continuous effects in `g`. -/
theorem evalLayer6Aux_countSimple_livingMetal_le_one (g : Game) (needStaticsTs : Bool)
    (mode : Layer6Mode) (fuel : Nat) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (evalLayer6Aux g needStaticsTs mode fuel o).kw
      (.mechanic .livingMetal) ≤ 1 := by
  have hstep : ∀ evalPeer?,
      KeywordAbility.countSimple
        (evalLayer6Step g needStaticsTs mode evalPeer? o).kw (.mechanic .livingMetal) ≤ 1 := by
    intro evalPeer?
    unfold evalLayer6Step
    by_cases hlki : o.isLkiSnapshot = true
    · simp only [hlki, ↓reduceIte] at hle ⊢
      unfold evalLayer6LkiSnapshot
      dsimp only
      split
      · exact Nat.zero_le _
      · rw [resolveProtectionKeywords_countSimple_livingMetal]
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
      apply runLayer6Entries_countSimple_livingMetal_le_one
      · intro s
        exact finalizeLayer6State_countSimple_livingMetal_le g mode _ o _ _ _ _ s
      · exact Nat.le_trans
          (mkLayer6InitState_countSimple_livingMetal_le mode _ o _ _ _ _ _ _)
          (by rw [hbc]; exact hle)
  cases fuel with
  | zero => exact hstep none
  | succ f => exact hstep (some (fun need m x => evalLayer6Aux g need m f x))

/-- CR 113.2c / 613.1f: `Game.evalLayer6Fast g o` contains at most one `Keyword.livingMetal`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed living metal instance
(`hle`). -/
theorem evalLayer6Fast_livingMetal_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6Fast o).kw (.mechanic .livingMetal) ≤ 1 :=
  evalLayer6Aux_countSimple_livingMetal_le_one g false .full 2 o hle

/-- CR 113.2c / 613.1f: `Game.evalLayer6 g o` contains at most one `Keyword.livingMetal`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed living metal instance
(`hle`). -/
theorem evalLayer6_livingMetal_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (g.evalLayer6 o).kw (.mechanic .livingMetal) ≤ 1 :=
  evalLayer6Aux_countSimple_livingMetal_le_one g true .full 2 o hle

/-- CR 113.2c / 613.1f: `Game.currentKeywords g o` contains at most one `Keyword.livingMetal`
instance whenever `o`'s base card (or LKI snapshot) has at most one printed living metal instance
(`hle`). -/
theorem currentKeywords_livingMetal_count_le_one (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .livingMetal) ≤ 1 :=
  evalLayer6Aux_countSimple_livingMetal_le_one g false .keywords 2 o hle

/-- CR 113.2c / 613.1f: Exact living metal instance count in `Game.currentKeywords g o` (`1` if
`g.hasLivingMetal o = true` and `0` if `g.hasLivingMetal o = false`) whenever `o`'s base card
(or LKI snapshot) has at most one printed living metal instance (`hle`). -/
theorem currentKeywords_livingMetal_count (g : Game) (o : GameObject)
    (hle : KeywordAbility.countSimple
      (if o.isLkiSnapshot then o.printed.keywords else (g.baseCard o).keywords)
      (.mechanic .livingMetal) ≤ 1) :
    KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .livingMetal) =
      if g.hasLivingMetal o then 1 else 0 := by
  have hbound := currentKeywords_livingMetal_count_le_one g o hle
  cases hlm : g.hasLivingMetal o with
  | true =>
    simp only [↓reduceIte]
    have hpos : 0 < KeywordAbility.countSimple (g.currentKeywords o) (.mechanic .livingMetal) :=
      (KeywordAbility.countSimple_livingMetal_pos_iff _).mpr hlm
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact countSimple_livingMetal_eq_zero_of_not_hasLivingMetal hlm

/-- CR 113.7a / 613.1f / 702.161a: `Game.snapshot g o` records the exact Layer-6 living metal
status of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasLivingMetal_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .livingMetal) =
      KeywordAbility.hasLivingMetal (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.161a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on living metal. -/
theorem snapshot_hasLivingMetal_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).hasSimpleKeyword (.mechanic .livingMetal) =
      KeywordAbility.hasLivingMetal (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasLivingMetal_eq_evalLayer6 g o

/-- CR 113.7a / 613.1d / 702.161a: `Game.snapshot g o` records the exact Layer-4 types evaluated
by `g.evalLayer4Full o`. -/
theorem snapshot_types_eq_evalLayer4Full (g : Game) (o : GameObject) :
    (g.snapshot o).types = (g.evalLayer4Full o).types := rfl

/-! ### 6. CR 702.161a / 205.1a / 205.1b / 305.7 — Pure `livingMetalTypeMod` Layer-4 Laws -/

private theorem pushDedup_artifact_creature_eq (ts : Array CardType) :
    (#[CardType.artifact, CardType.creature]).foldl
      (fun a x => if a.contains x then a else a.push x) ts =
      let ts1 := if ts.contains .artifact then ts else ts.push .artifact
      if ts1.contains .creature then ts1 else ts1.push .creature := by
  rfl

/-- CR 702.161a / 205.1b: Exact `types` expansion of applying `KeywordAbility.livingMetalTypeMod`:
appends `.artifact` if absent, then appends `.creature` if absent. -/
theorem livingMetalTypeMod_apply_types_eq (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) :
    (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 =
      let ts1 := if ts.contains .artifact then ts else ts.push .artifact
      if ts1.contains .creature then ts1 else ts1.push .creature := by
  unfold KeywordAbility.livingMetalTypeMod TypeSetMod.apply
  rfl

/-- CR 702.161a / 205.1b: Applying `KeywordAbility.livingMetalTypeMod` yields a card-type array
whose elements are precisely `ts` together with `.artifact` and `.creature`
(`"an artifact creature in addition to its other types"`). -/
theorem livingMetalTypeMod_apply_mem_iff (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) (t : CardType) :
    t ∈ (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 ↔
      t ∈ ts ∨ t = .artifact ∨ t = .creature := by
  rw [livingMetalTypeMod_apply_types_eq]
  dsimp only
  have hpush : ∀ (xs : Array CardType) (a : CardType),
      t ∈ (if xs.contains a then xs else xs.push a) ↔ t ∈ xs ∨ t = a := by
    intro xs a
    cases hc : xs.contains a with
    | true =>
      simp only [↓reduceIte]
      have ha : a ∈ xs := Array.contains_iff_mem.mp hc
      exact ⟨Or.inl, fun h => h.elim id (fun heq => heq ▸ ha)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Array.mem_push]
  rw [hpush, hpush]
  constructor
  · intro h
    rcases h with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h
    rcases h with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

/-- CR 702.161a: Applying `KeywordAbility.livingMetalTypeMod` always includes `.artifact`. -/
theorem livingMetalTypeMod_apply_mem_artifact (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) :
    CardType.artifact ∈ (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 :=
  (livingMetalTypeMod_apply_mem_iff ts subs sups .artifact).mpr (Or.inr (Or.inl rfl))

/-- CR 702.161a: Applying `KeywordAbility.livingMetalTypeMod` always includes `.creature`. -/
theorem livingMetalTypeMod_apply_mem_creature (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) :
    CardType.creature ∈ (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 :=
  (livingMetalTypeMod_apply_mem_iff ts subs sups .creature).mpr (Or.inr (Or.inr rfl))

/-- CR 702.161a / 205.1b: Applying `KeywordAbility.livingMetalTypeMod` preserves every existing
card type in `ts`. -/
theorem livingMetalTypeMod_apply_preserves_type (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) {t : CardType} (ht : t ∈ ts) :
    t ∈ (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 :=
  (livingMetalTypeMod_apply_mem_iff ts subs sups t).mpr (Or.inl ht)

/-- CR 702.161a / 205.1b: Applying `KeywordAbility.livingMetalTypeMod` preserves every
subtype unchanged (e.g., `Vehicle`, creature subtypes, etc.). -/
theorem livingMetalTypeMod_apply_preserves_subtypes (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) :
    (KeywordAbility.livingMetalTypeMod.apply ts subs sups).2.1 = subs := by
  unfold KeywordAbility.livingMetalTypeMod TypeSetMod.apply
  simp

/-- CR 702.161a / 205.1b: Applying `KeywordAbility.livingMetalTypeMod` preserves every supertype
unchanged (e.g., `Legendary`, `Snow`). -/
theorem livingMetalTypeMod_apply_preserves_supertypes (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype) :
    (KeywordAbility.livingMetalTypeMod.apply ts subs sups).2.2 = sups := by
  unfold KeywordAbility.livingMetalTypeMod TypeSetMod.apply
  rfl

/-- CR 702.161a / 113.2c: When `ts` already contains both `.artifact` and `.creature`,
`KeywordAbility.livingMetalTypeMod.apply` is a no-op (no duplicate types are appended). -/
theorem livingMetalTypeMod_apply_eq_of_artifact_creature (ts : Array CardType)
    (subs : Array CardSubtype) (sups : Array Supertype)
    (hart : CardType.artifact ∈ ts) (hcre : CardType.creature ∈ ts) :
    KeywordAbility.livingMetalTypeMod.apply ts subs sups = (ts, subs, sups) := by
  have ha : ts.contains .artifact = true := Array.contains_iff_mem.mpr hart
  have hc : ts.contains .creature = true := Array.contains_iff_mem.mpr hcre
  have h1 : (KeywordAbility.livingMetalTypeMod.apply ts subs sups).1 = ts := by
    rw [livingMetalTypeMod_apply_types_eq]
    dsimp only
    rw [ha]
    simp only [↓reduceIte, hc]
  have h2 := livingMetalTypeMod_apply_preserves_subtypes ts subs sups
  have h3 := livingMetalTypeMod_apply_preserves_supertypes ts subs sups
  cases hres : KeywordAbility.livingMetalTypeMod.apply ts subs sups with
  | mk r1 r23 =>
    cases r23 with
    | mk r2 r3 =>
      rw [hres] at h1 h2 h3
      dsimp only at h1 h2 h3
      rw [h1, h2, h3]

/-- CR 113.2c / 702.161a: `KeywordAbility.livingMetalTypeMod.apply` is strictly idempotent:
applying it twice is identical to applying it once. -/
theorem livingMetalTypeMod_apply_idempotent (ts : Array CardType) (subs : Array CardSubtype)
    (sups : Array Supertype) :
    let r := KeywordAbility.livingMetalTypeMod.apply ts subs sups
    KeywordAbility.livingMetalTypeMod.apply r.1 r.2.1 r.2.2 = r := by
  dsimp only
  exact livingMetalTypeMod_apply_eq_of_artifact_creature _ _ _
    (livingMetalTypeMod_apply_mem_artifact ts subs sups)
    (livingMetalTypeMod_apply_mem_creature ts subs sups)

/-- CR 305.7 / 702.161a: Living metal is an additive type-changing effect (`mode = .add`) and never
turns `strippedRulesTextByBasicLandSet` from `false` to `true` in `stepLayer4Stripped`. -/
theorem stepLayer4Stripped_livingMetalTypeMod_false
    (next : Array CardType × Array CardSubtype × Array Supertype) :
    stepLayer4Stripped KeywordAbility.livingMetalTypeMod next false = false := by
  unfold stepLayer4Stripped KeywordAbility.livingMetalTypeMod
  split <;> simp

/-- CR 205.1a / 613.1d: Under `TypeSetMod.apply` composition, composing a `mode = .set`
`TypeSetMod` with non-empty `types` (for example, *Song of the Dryads*'s set-mode modifier with
`types := #[.land]`) after `livingMetalTypeMod` replaces the card-type array and removes
`.artifact` and `.creature` whenever neither is in `m.types`. -/
theorem typeSetMod_set_overwrites_livingMetal (m : TypeSetMod)
    (ts : Array CardType) (subs : Array CardSubtype) (sups : Array Supertype)
    (hmode : m.mode = .set) (hne : m.types.isEmpty = false)
    (hnoArt : CardType.artifact ∉ m.types) (hnoCre : CardType.creature ∉ m.types) :
    let r := KeywordAbility.livingMetalTypeMod.apply ts subs sups
    CardType.artifact ∉ (m.apply r.1 r.2.1 r.2.2).1 ∧
    CardType.creature ∉ (m.apply r.1 r.2.1 r.2.2).1 := by
  dsimp only
  unfold TypeSetMod.apply
  rw [hmode]
  dsimp only
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨hnoArt, hnoCre⟩
  · constructor
    · intro hmem; exact hnoArt (Array.mem_filter.mp hmem).1
    · intro hmem; exact hnoCre (Array.mem_filter.mp hmem).1

/-! ### 7. CR 702.161a / 113.6 / 702.26b / 708.2a — Non-Battlefield Zones, Phased-Out & Face-Down Masking -/

private theorem forIn_array_noop_lm {α β : Type} (xs : Array α) (init : β)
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

private theorem list_forIn_append_lm {α β : Type} (l1 l2 : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (mid : β)
    (h1 : (forIn l1 init f : Id β) = pure mid)
    (hother1 : ∀ x ∈ l1, ∀ b, f x b = pure (.yield b)) :
    (forIn (l1 ++ l2) init f : Id β) = forIn l2 mid f := by
  induction l1 generalizing init with
  | nil =>
    have hmid : init = mid := h1
    subst hmid
    rfl
  | cons a rest ih =>
    simp only [List.cons_append, List.forIn_cons]
    rw [hother1 a List.mem_cons_self init]
    simp only [List.forIn_cons, hother1 a List.mem_cons_self init] at h1
    exact ih init h1 (fun x hx => hother1 x (List.mem_cons_of_mem _ hx))

private theorem list_forIn_single_step_lm {α β : Type} (l1 l2 : List α) (a : α) (init : β)
    (f : α → β → Id (ForInStep β)) (next : β)
    (h1 : ∀ x ∈ l1, ∀ b, f x b = pure (.yield b))
    (ha : f a init = pure (.yield next))
    (h2 : ∀ x ∈ l2, f x next = pure (.yield next)) :
    (forIn (l1 ++ a :: l2) init f : Id β) = pure next := by
  have hl1 : (forIn l1 init f : Id β) = pure init := by
    induction l1 with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.forIn_cons, h1 x List.mem_cons_self init]
      exact ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
  rw [list_forIn_append_lm l1 (a :: l2) init f init hl1 h1]
  simp only [List.forIn_cons, ha]
  change (forIn l2 next f : Id β) = pure next
  induction l2 with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons]
    rw [h2 x List.mem_cons_self]
    change (forIn rest next f : Id β) = pure next
    exact ih (fun y hy => h2 y (List.mem_cons_of_mem _ hy))

private theorem list_split_unique_id (xs : Array GameObject) (o : GameObject)
    (hmem : o ∈ xs) (hdist : DistinctObjectIds xs) :
    ∃ l1 l2 : List GameObject,
      xs.toList = l1 ++ o :: l2 ∧
      (∀ x ∈ l1, x ∈ xs ∧ x.id ≠ o.id) ∧
      (∀ x ∈ l2, x ∈ xs ∧ x.id ≠ o.id) := by
  rcases Array.mem_iff_getElem.mp hmem with ⟨k, hk, hget⟩
  have hlen : xs.toList.length = xs.size := Array.length_toList
  have hsplit : xs.toList = xs.toList.take k ++ xs[k] :: xs.toList.drop (k + 1) := by
    have h1 := (List.take_append_drop k xs.toList).symm
    have hdrop : xs.toList.drop k = xs[k] :: xs.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
      rfl
    rw [hdrop] at h1
    exact h1
  rw [hget] at hsplit
  refine ⟨xs.toList.take k, xs.toList.drop (k + 1), hsplit, ?_, ?_⟩
  · intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, hxj⟩
    have hjlt : j < k := by
      rw [List.length_take] at hj
      omega
    have hjxs : j < xs.size := by omega
    have hxeq : x = xs[j] := by
      rw [← hxj, List.getElem_take]
      rfl
    refine ⟨hxeq ▸ Array.getElem_mem hjxs, ?_⟩
    intro hid
    have hjk : j = k := hdist j k hjxs hk (by rw [← hxeq, hid, hget])
    omega
  · intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨j, hj, hxj⟩
    have hjxs : k + 1 + j < xs.size := by
      rw [List.length_drop] at hj
      omega
    have hxeq : x = xs[k + 1 + j] := by
      rw [← hxj, List.getElem_drop]
      rfl
    refine ⟨hxeq ▸ Array.getElem_mem hjxs, ?_⟩
    intro hid
    have hjk : k + 1 + j = k := hdist (k + 1 + j) k hjxs hk (by rw [← hxeq, hid, hget])
    omega

/-- CR 702.161a / 113.6 / 702.26b: Off the battlefield (hand, library, graveyard, stack, exile,
command, ante, outside) or while phased out on the battlefield (`o.isOnBattlefield = false`),
living metal never animates `o`: `Game.types g o` returns `(g.baseCard o).types` whenever `o` is
not an LKI snapshot, not a Bestow Aura, and carries no Layer-4 `.characteristicDefining (.setTypes _)`
ability. -/
theorem types_notOnBattlefield_no_livingMetal (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hnotBf : o.isOnBattlefield = false)
    (hnotBestow : isBestowAura o = false)
    (hnoTypeCda : ∀ ab ∈ (g.baseCard o).staticAbilities,
      match ab with
      | .characteristicDefining (.setTypes tm) => tm.types.isEmpty && tm.removeTypes.isEmpty
      | _ => true) :
    g.types o = (g.baseCard o).types := by
  unfold types
  simp only [hlki, hnotBestow, hnotBf, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
  split
  · rename_i hcda
    exfalso
    have hany := (Bool.and_eq_true _ _ |>.mp hcda).2
    rw [← Array.any_toList, List.any_eq_true] at hany
    rcases hany with ⟨ab, hab, hmatch⟩
    have h := hnoTypeCda ab (Array.mem_toList_iff.mp hab)
    cases ab with
    | characteristicDefining cda =>
      cases cda with
      | setTypes tm =>
        simp only [Bool.and_eq_true] at h
        simp [h.1, h.2] at hmatch
      | _ => simp at hmatch
    | _ => simp at hmatch
  · rfl

/-- CR 702.161a / 113.6: Corollary for every non-battlefield `Zone` (`o.zone ≠ .battlefield`):
living metal does not add `.artifact` or `.creature` in any non-battlefield zone. -/
theorem types_nonBattlefield_zone_no_livingMetal (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hzone : o.zone ≠ .battlefield)
    (hnotBestow : isBestowAura o = false)
    (hnoTypeCda : ∀ ab ∈ (g.baseCard o).staticAbilities,
      match ab with
      | .characteristicDefining (.setTypes tm) => tm.types.isEmpty && tm.removeTypes.isEmpty
      | _ => true) :
    g.types o = (g.baseCard o).types := by
  have hnotBf : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    have hneq : (o.zone == .battlefield) = false := by
      cases hz : o.zone with
      | battlefield => exact absurd hz hzone
      | _ => rfl
    simp [hneq]
  exact types_notOnBattlefield_no_livingMetal g o hlki hnotBf hnotBestow hnoTypeCda

/-- CR 702.161a / 702.26b: Corollary for a phased-out battlefield permanent
(`o.status.phasedOut = true`): `o.isOnBattlefield = false`, so living metal does not animate it
while phased out. -/
theorem types_phasedOut_no_livingMetal (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hph : o.status.phasedOut = true)
    (hnotBestow : isBestowAura o = false)
    (hnoTypeCda : ∀ ab ∈ (g.baseCard o).staticAbilities,
      match ab with
      | .characteristicDefining (.setTypes tm) => tm.types.isEmpty && tm.removeTypes.isEmpty
      | _ => true) :
    g.types o = (g.baseCard o).types := by
  have hnotBf : o.isOnBattlefield = false := by
    unfold GameObject.isOnBattlefield
    simp [hph]
  exact types_notOnBattlefield_no_livingMetal g o hlki hnotBf hnotBestow hnoTypeCda

/-- CR 702.161a / 113.6: In `evalLayer4NonBattlefield`, replacing `o.printed.keywords` with any
keyword array that agrees on `.changeling` (in particular adding or removing `Keyword.livingMetal`)
leaves the entire `Layer4Result` unchanged when `g.layerSummary.hasCopy = false` and
`g.layerSummary.hasText = false`. -/
theorem evalLayer4NonBattlefield_livingMetal_independent (g : Game) (o : GameObject)
    (kws' : Array KeywordAbility)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoText : g.layerSummary.hasText = false)
    (hchEq : KeywordAbility.hasSimple kws' .changeling =
      KeywordAbility.hasSimple o.printed.keywords .changeling) :
    let o' : GameObject := { o with printed := { o.printed with keywords := kws' } }
    g.evalLayer4NonBattlefield o' = g.evalLayer4NonBattlefield o := by
  intro o'
  have hmask : isFaceDownMasked o' = isFaceDownMasked o := rfl
  have hbestow : isBestowAura o' = isBestowAura o := rfl
  have hl3' : g.evalLayer3 o' = #[] := by
    unfold evalLayer3
    simp [hnoText]
  have hl3 : g.evalLayer3 o = #[] := by
    unfold evalLayer3
    simp [hnoText]
  unfold evalLayer4NonBattlefield
  have hbc : g.baseCard o' =
      if isFaceDownMasked o then
        { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
      else { o.printed with keywords := kws' } := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hmask, hnoCopy, o']
  have hbc0 : g.baseCard o =
      if isFaceDownMasked o then
        { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
      else o.printed := by
    unfold baseCard copiableValues unmaskedCopiableValues
    simp [hnoCopy]
  rw [hmask, hbestow, hl3', hl3, hbc, hbc0]
  cases isFaceDownMasked o with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, CardDef.hasSimpleKeyword, hchEq]


private theorem evalLayer4Full_some_layerSummary (g : Game) (o : GameObject) :
    g.evalLayer4Full o (some g.layerSummary) = g.evalLayer4Full o := rfl

private theorem evalLayer4Branch_types_of_empty
    {α : Type} (pend : Array α) (hpend : pend = #[])
    (t1 : Array CardType) (s1 : Array CardSubtype) (u1 : Array Supertype)
    (elseBranch : Layer4Result) :
    (if pend.isEmpty then { types := t1, subtypes := s1, supertypes := u1 }
     else elseBranch).types = t1 := by
  rw [hpend]
  rfl

/-- CR 708.2a / 702.161a: On a face-down battlefield permanent (`o.status.faceDown = true`) with
no face-up Layer-4 static abilities on the battlefield or in command and no active Layer-4 type
effects, living metal is completely masked: `(g.evalLayer4Full o).types = #[.creature]`,
`g.types o = #[.creature]`, and `g.isArtifact o = false` even on its controller's turn. -/
theorem evalLayer4Full_battlefield_faceDown_livingMetal_masked (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = true)
    (hnotBestow : isBestowAura o = false)
    (hnoType : g.layerSummary.hasType = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        ((if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[] ∧
         (src.id != o.id || !(if g.layerSummary.hasCopy then g.baseCard src else src.printed).hasSimpleKeyword
           (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    (g.evalLayer4Full o).types = #[.creature] ∧
    g.types o = #[.creature] ∧
    g.isArtifact o = false := by
  have hmask : isFaceDownMasked o = true := by
    unfold isFaceDownMasked
    unfold GameObject.isOnBattlefield at hbf
    simp only [Bool.and_eq_true] at hbf
    simp [hfd, hbf.1]
  have hbc : g.baseCard o =
      { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) } := by
    unfold baseCard copiableValues
    simp [hmask]
  have hl4 : (g.evalLayer4Full o).types = #[.creature] := by
    unfold evalLayer4Full evalLayer4Finish evalLayer4Prepare
    simp only [hlki, hbf, Bool.false_eq_true, Bool.not_true, ↓reduceIte, Option.getD_none,
      hfd, Bool.or_true, hbc, hnotBestow, hnoType,
      Array.isEmpty_empty, Bool.true_or, Bool.false_and]
    rw [evalLayer4Branch_types_of_empty]
    · rfl
    · dsimp only [Id.run, bind, pure]
      rw [forIn_array_noop_lm g.battlefield #[]]
      · dsimp only [Id.run, bind, pure]
        rw [forIn_array_noop_lm (g.zoneObjects .command) #[]]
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
              (if g.layerSummary.hasCopy = true then g.baseCard src else src.printed).hasSimpleKeyword
                (.mechanic .livingMetal)) = false := by
            cases hid : (src.id == o.id) with
            | false => rfl
            | true =>
              have hne : (src.id != o.id) = false := by simp [bne, hid]
              rw [hne, Bool.false_or] at hnoLm
              cases hlm : (if g.layerSummary.hasCopy = true then g.baseCard src else src.printed).hasSimpleKeyword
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
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have htypes : g.types o = #[.creature] := by
    unfold types
    simp only [hlki, hnotBestow, hbf, Bool.false_eq_true, Bool.not_true, ↓reduceIte, hnoType,
      Bool.false_and]
    split
    · simp only [hfd, Bool.true_or, Bool.or_true, ↓reduceIte, hbc]
    · rw [evalLayer4Full_some_layerSummary]
      exact hl4
  refine ⟨hl4, htypes, ?_⟩
  unfold isArtifact hasType
  rw [htypes, Array.contains_eq_any_beq, ← Array.any_toList]
  decide

/-! ### 8. CR 702.161a / 613.1a,d / 614.12 / 805.4a / 810.2 — Battlefield Layer-4 Turn-Dependent Semantics -/

/-- CR 805.4a / 810.2 / 702.161a: A living active player is on the active team. -/
theorem isOnActiveTeam_of_active (g : Game) (p : PlayerId)
    (hlive : g.stillInGame p = true) (hact : g.activePlayer = p) :
    g.isOnActiveTeam p = true := by
  have hp : p.idx < g.players.size := stillInGame_hasPlayer hlive
  unfold isOnActiveTeam
  simp [hp, hlive, hact]

/-- CR 805.4a / 810.2 / 702.161a: In Two-Headed Giant / team games, a living teammate of the
active player is also on the active team (shared team turn). -/
theorem isOnActiveTeam_of_teammate (g : Game) (p : PlayerId)
    (hlive : g.stillInGame p = true) (htm : g.areTeammates g.activePlayer p = true) :
    g.isOnActiveTeam p = true := by
  have hp : p.idx < g.players.size := stillInGame_hasPlayer hlive
  unfold isOnActiveTeam
  simp [hp, hlive, htm]

/-- CR 702.161a / 805.4a / 810.2: During an opponent's turn (neither the active player nor a
teammate of the active player), `Game.isOnActiveTeam` is `false`. -/
theorem isOnActiveTeam_false_of_opponent (g : Game) (p : PlayerId)
    (hne : g.activePlayer ≠ p) (hnotTm : g.areTeammates g.activePlayer p = false) :
    g.isOnActiveTeam p = false := by
  have hbeq : (g.activePlayer == p) = false := by
    cases h : (g.activePlayer == p) with
    | false => rfl
    | true => exact absurd (beq_iff_eq.mp h) hne
  unfold isOnActiveTeam
  simp [hbeq, hnotTm]

private theorem evalLayer4Loop_singleton
    (scopeMatchesL4 : (Array CardType × Array CardSubtype × Array Supertype) → L4Scope → Bool)
    (e : Layer4Entry) (cur : Array CardType × Array CardSubtype × Array Supertype)
    (stripped : Bool) :
    evalLayer4Loop scopeMatchesL4 1 #[e] cur stripped =
      if scopeMatchesL4 cur e.scope then
        let next := e.mod.apply cur.1 cur.2.1 cur.2.2
        (next, stepLayer4Stripped e.mod next stripped)
      else (cur, stripped) := by
  unfold evalLayer4Loop
  dsimp only
  cases hm : scopeMatchesL4 cur e.scope with
  | false =>
    have hf : (#[e].filter (fun x => scopeMatchesL4 cur x.scope)) = #[] := by
      simp [hm]
    rw [hf]
    simp only [Array.size_empty, Nat.lt_irrefl, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hf : (#[e].filter (fun x => scopeMatchesL4 cur x.scope)) = #[e] := by
      simp [hm]
    rw [hf]
    have hpos : 0 < #[e].size := by simp
    simp only [hpos, ↓reduceDIte, ↓reduceIte]
    have hfind : (#[e].find? (fun a => !#[e].any (fun b =>
        a.idx != b.idx &&
          scopeMatchesL4 cur a.scope !=
            scopeMatchesL4 (b.mod.apply cur.1 cur.2.1 cur.2.2) a.scope))) = some e := by
      rw [← Array.find?_toList]
      simp
    rw [hfind]
    rfl

private theorem hasActiveBasicLandSetEffect_false_of_no_statics (g : Game)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.hasActiveBasicLandSetEffect (some g.layerSummary) = false := by
  unfold hasActiveBasicLandSetEffect
  simp only [Option.getD_some, hnoBasic, Bool.false_and, Bool.false_or]
  have h1 : g.battlefield.any (fun src =>
      !src.status.faceDown &&
        let bc := if g.layerSummary.hasCopy then g.baseCard src else src.printed
        !bc.staticAbilities.isEmpty && bc.staticAbilities.any (staticIsBasicLandSet 3)) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro src hsrc
    rcases hbfNoStat src (Array.mem_toList_iff.mp hsrc) with hfd | hst
    · simp [hfd]
    · simp [hst]
  have h2 : (g.zoneObjects .command).any (fun src =>
      !src.printed.staticAbilities.isEmpty &&
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).types.isEmpty &&
        src.printed.staticAbilities.any (staticIsBasicLandSet 3)) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro src hsrc
    have hst := hcmdNoStat src (Array.mem_toList_iff.mp hsrc)
    simp [hst]
  simp [h1, h2]

private theorem list_forIn_seen_earlyReturn {α : Type} (xs : List α)
    (isO srcMatches : α → Bool) (seen0 : Bool) :
    let body (src : α) (st : Option Bool × Bool) : Id (ForInStep (Option Bool × Bool)) :=
      if isO src = true then
        if srcMatches src = true then .done (some true, true)
        else .yield (none, true)
      else
        if srcMatches src = true then .done (some true, st.2)
        else .yield (none, st.2)
    let res := (forIn xs (none, seen0) body : Id (Option Bool × Bool)).run
    (res.1 = some true ↔ ∃ x ∈ xs, srcMatches x = true) ∧
    (res.1 = none → res.2 = (seen0 || xs.any isO)) ∧
    (res.1 = some true ∨ res.1 = none) := by
  induction xs generalizing seen0 with
  | nil =>
    dsimp only [Id.run, List.forIn_nil, pure]
    simp
  | cons a rest ih =>
    dsimp only
    simp only [List.forIn_cons]
    cases ho : isO a <;> cases hm : srcMatches a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Id.run, bind, pure]
      have h := ih seen0
      dsimp only [Id.run] at h
      refine ⟨?_, ?_, h.2.2⟩
      · rw [h.1]
        constructor
        · rintro ⟨x, hx, hmx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hmx⟩
        · rintro ⟨x, hx, hmx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [hm] at hmx
          · exact ⟨x, hx', hmx⟩
      · intro hnone
        simpa [ho] using h.2.1 hnone
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Id.run, bind, pure]
      exact ⟨⟨fun _ => ⟨a, List.mem_cons_self, hm⟩, fun _ => rfl⟩,
        (fun h => nomatch h), Or.inl rfl⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      dsimp only [Id.run, bind, pure]
      have h := ih true
      dsimp only [Id.run] at h
      refine ⟨?_, ?_, h.2.2⟩
      · rw [h.1]
        constructor
        · rintro ⟨x, hx, hmx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hmx⟩
        · rintro ⟨x, hx, hmx⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · simp [hm] at hmx
          · exact ⟨x, hx', hmx⟩
      · intro hnone
        have hseen := h.2.1 hnone
        simpa [ho] using hseen
    · simp only [↓reduceIte]
      dsimp only [Id.run, bind, pure]
      exact ⟨⟨fun _ => ⟨a, List.mem_cons_self, hm⟩, fun _ => rfl⟩,
        (fun h => nomatch h), Or.inl rfl⟩

private theorem forIn_match_true {α β : Type} (xs : Array α) (ys : Array β)
    (isO srcMatches : α → Bool) (selfMatches : Bool) (cmdMatches : β → Bool)
    (hself : selfMatches = true)
    (hmem : (∃ x ∈ xs, srcMatches x = true) ∨ (∀ x ∈ xs, isO x = false)) :
    (Id.run do
      let mut seenO := false
      for src in xs do
        if isO src then seenO := true
        if srcMatches src then return true
      if !seenO && selfMatches then return true
      for src in ys do
        if cmdMatches src then return true
      return false) = true := by
  have hloop := list_forIn_seen_earlyReturn xs.toList isO srcMatches false
  dsimp only [Id.run, bind, pure] at hloop ⊢
  rw [← Array.forIn_toList]
  rcases hmem with ⟨x, hx, hmx⟩ | hnotO
  · have hsome := hloop.1.mpr ⟨x, Array.mem_toList_iff.mpr hx, hmx⟩
    rw [hsome]
  · rcases hloop.2.2 with hsome | hnone
    · rw [hsome]
    · have hseen := hloop.2.1 hnone
      have hany : xs.toList.any isO = false := by
        rw [List.any_eq_false]
        intro x hx
        simp [hnotO x (Array.mem_toList_iff.mp hx)]
      rw [hnone, hseen, hany, hself]
      rfl

private theorem forIn_match_false {α β : Type} (xs : Array α) (ys : Array β)
    (isO srcMatches : α → Bool) (selfMatches : Bool) (cmdMatches : β → Bool)
    (hbf : ∀ x ∈ xs, srcMatches x = false)
    (hself : selfMatches = false)
    (hcmd : ∀ y ∈ ys, cmdMatches y = false) :
    (Id.run do
      let mut seenO := false
      for src in xs do
        if isO src then seenO := true
        if srcMatches src then return true
      if !seenO && selfMatches then return true
      for src in ys do
        if cmdMatches src then return true
      return false) = false := by
  have hloop := list_forIn_seen_earlyReturn xs.toList isO srcMatches false
  dsimp only [Id.run, bind, pure] at hloop ⊢
  rw [← Array.forIn_toList]
  rcases hloop.2.2 with hsome | hnone
  · rcases hloop.1.mp hsome with ⟨x, hx, hmx⟩
    rw [hbf x (Array.mem_toList_iff.mp hx)] at hmx
    exact Bool.noConfusion hmx
  · rw [hnone, hself]
    dsimp only
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    rw [forIn_array_noop_lm ys (none, ())]
    · rfl
    · intro y hy
      simp only [hcmd y hy, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem hasAnyL4StaticMatching_livingMetal_true (g : Game) (o : GameObject)
    (modPred : ContinuousModification → Bool)
    (hmod : modPred (.modifyTypes KeywordAbility.livingMetalTypeMod) = true)
    (hfd : o.status.faceDown = false)
    (hlm : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasSimpleKeyword
      (.mechanic .livingMetal) = true)
    (ho : o ∈ g.battlefield ∨ ∀ src ∈ g.battlefield, src.id ≠ o.id) :
    g.hasAnyL4StaticMatching o modPred g.layerSummary.hasCopy = true := by
  unfold hasAnyL4StaticMatching
  apply forIn_match_true
  · simp only [hfd, Bool.not_false, beq_self_eq_true, hlm, hmod, Bool.true_and, Bool.true_or]
  · rcases ho with hmem | hnotMem
    · left
      refine ⟨o, hmem, ?_⟩
      simp only [hfd, Bool.not_false, beq_self_eq_true, hlm, hmod, Bool.true_and, Bool.true_or]
    · right
      intro src hsrc
      have hne := hnotMem src hsrc
      cases h : (src.id == o.id) with
      | false => rfl
      | true => exact absurd (beq_iff_eq.mp h) hne

/-- CR 702.161a / 613.1d: For any face-up non-LKI battlefield permanent carrying Living metal
(either on `g.battlefield` or as a CR 614.12 synthetic entering permanent absent from
`g.battlefield`), `Game.types g o` routes directly to `(g.evalLayer4Full o).types`. -/
theorem types_eq_evalLayer4Full_of_livingMetal (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hlm : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasSimpleKeyword
      (.mechanic .livingMetal) = true)
    (ho : o ∈ g.battlefield ∨ ∀ src ∈ g.battlefield, src.id ≠ o.id) :
    g.types o = (g.evalLayer4Full o).types := by
  have hl4 := evalLayer4Full_some_layerSummary g o
  unfold types
  simp only [hlki, hnotBestow, hbf, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  split
  · rw [hl4]
  · rw [hasAnyL4StaticMatching_livingMetal_true g o _ (by simp [ContinuousModification.flatten, KeywordAbility.livingMetalTypeMod]) hfd hlm ho]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hl4]

private theorem evalObjPredL4_sameAs_this (g : Game) (o : GameObject) (ctrl : PlayerId)
    (cur : Array CardType × Array CardSubtype × Array Supertype) :
    evalObjPredL4 g o ctrl o cur (.sameAs .this) = true := by
  unfold evalObjPredL4
  simp

private theorem evalCondL4_isYourTurn (g : Game) (o : GameObject) (ctrl : PlayerId)
    (cur : Array CardType × Array CardSubtype × Array Supertype) :
    evalCondL4 g o ctrl o cur .isYourTurn = g.isOnActiveTeam ctrl := by
  unfold evalCondL4 evalCondL4Atom
  rfl

private theorem evalLayer4Branch_singleton
    (pend : Array (L4TsSource × Layer4Entry)) (entry : Layer4Entry)
    (hpend : pend = #[(L4TsSource.base, entry)])
    (thenBranch : Layer4Result)
    (qsortBranch : Array Layer4Entry)
    (scopeMatchesL4 : (Array CardType × Array CardSubtype × Array Supertype) → L4Scope → Bool)
    (initTuple : Array CardType × Array CardSubtype × Array Supertype) :
    (if pend.isEmpty = true then thenBranch
     else
      { types :=
          (evalLayer4Loop scopeMatchesL4
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch).size
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch)
            initTuple false).1.1
        subtypes :=
          if ((evalLayer4Loop scopeMatchesL4
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch).size
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch)
            initTuple false).1.1.contains .creature ||
            (evalLayer4Loop scopeMatchesL4
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch).size
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch)
            initTuple false).1.1.contains .kindred) = true then
            (evalLayer4Loop scopeMatchesL4
              (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch).size
              (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch)
              initTuple false).1.2.1
          else
            (evalLayer4Loop scopeMatchesL4
              (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch).size
              (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch)
              initTuple false).1.2.1.filter CardSubtype.isNoncreature
        supertypes :=
          (evalLayer4Loop scopeMatchesL4
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch).size
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch)
            initTuple false).1.2.2
        strippedRulesTextByBasicLandSet :=
          (evalLayer4Loop scopeMatchesL4
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch).size
            (if (!decide (pend.size ≥ 2)) = true then pend.map Prod.snd else qsortBranch)
            initTuple false).2 }) =
      let (cur, stripped) :=
        if scopeMatchesL4 initTuple entry.scope then
          let next := entry.mod.apply initTuple.1 initTuple.2.1 initTuple.2.2
          (next, stepLayer4Stripped entry.mod next false)
        else (initTuple, false)
      { types := cur.1
        subtypes :=
          if cur.1.contains .creature || cur.1.contains .kindred then cur.2.1
          else cur.2.1.filter CardSubtype.isNoncreature
        supertypes := cur.2.2
        strippedRulesTextByBasicLandSet := stripped } := by
  rw [hpend]
  have hemp : (#[(L4TsSource.base, entry)].isEmpty) = false := rfl
  have hsz : (#[(L4TsSource.base, entry)].size) = 1 := rfl
  have hge : (!decide (1 ≥ 2)) = true := by decide
  have hmap : (#[(L4TsSource.base, entry)].map Prod.snd) = #[entry] := by simp
  have hsz1 : (#[entry].size) = 1 := rfl
  simp only [hemp, Bool.false_eq_true, ↓reduceIte, hsz, hge, hmap, hsz1, evalLayer4Loop_singleton]

/-- CR 702.161a / 613.1a,d / 614.12 / 805.4a / 810.2: Layer-4 `types`, `supertypes`, and
`strippedRulesTextByBasicLandSet` evaluation of a face-up battlefield permanent `o` carrying
Living metal (either on `g.battlefield` with distinct IDs or as a CR 614.12 synthetic entering
permanent absent from `g.battlefield`) when no external Layer-4 type-changing effects apply
(subtypes remain governed by `effectiveSubs` inside `evalLayer4Full`; pure subtype retention on
`livingMetalTypeMod.apply` is proved separately in `livingMetalTypeMod_apply_preserves_subtypes`).

- During its controller's (or shared team's) turn (`g.isOnActiveTeam ctrl = true`):
  `evalLayer4Full` applies `KeywordAbility.livingMetalTypeMod` to `initTypes` (adding `.artifact`
  and `.creature` in addition to existing types), preserves `supertypes = bc.supertypes`, and
  leaves `strippedRulesTextByBasicLandSet = false`.
- During any opponent's turn (`g.isOnActiveTeam ctrl = false`):
  `evalLayer4Full` does not apply Living metal, returning `types = initTypes`,
  `supertypes = bc.supertypes`, and `strippedRulesTextByBasicLandSet = false`. -/
theorem evalLayer4Full_battlefield_livingMetal_core (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hlm : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasSimpleKeyword
      (.mechanic .livingMetal) = true)
    (hnoOwnStat : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (ho : (o ∈ g.battlefield ∧ DistinctObjectIds g.battlefield) ∨
          (∀ src ∈ g.battlefield, src.id ≠ o.id)) :
    let bc := if g.layerSummary.hasCopy then g.baseCard o else o.printed
    let ctrl := (g.controllerOf o).getD o.owner
    let initTypes :=
      if bc.hasProtectionFromChosenCardType then bc.types
      else match o.status.chosenCardType with
        | some t => if bc.types.contains t then bc.types else bc.types.push t
        | none => bc.types
    let res := g.evalLayer4Full o
    (g.isOnActiveTeam ctrl = true →
      res.types = (KeywordAbility.livingMetalTypeMod.apply initTypes res.subtypes bc.supertypes).1 ∧
      res.supertypes = bc.supertypes ∧
      res.strippedRulesTextByBasicLandSet = false) ∧
    (g.isOnActiveTeam ctrl = false →
      res.types = initTypes ∧
      res.supertypes = bc.supertypes ∧
      res.strippedRulesTextByBasicLandSet = false) := by
  let bc := if g.layerSummary.hasCopy then g.baseCard o else o.printed
  let ctrl := (g.controllerOf o).getD o.owner
  let initTypes :=
    if bc.hasProtectionFromChosenCardType then bc.types
    else match o.status.chosenCardType with
      | some t => if bc.types.contains t then bc.types else bc.types.push t
      | none => bc.types
  let lmEntry : Layer4Entry := {
    idx := 0
    ts := (0, 0)
    scope := .staticScope o ctrl (some .isYourTurn) StaticAbility.scopeSelf
    mod := KeywordAbility.livingMetalTypeMod
  }
  have hnoBasicAct : g.hasActiveBasicLandSetEffect (some g.layerSummary) = false :=
    hasActiveBasicLandSetEffect_false_of_no_statics g hnoBasic hbfNoStat hcmdNoStat
  have hresEq :
      g.evalLayer4Full o =
        let oTcs := if g.layerSummary.hasText then g.evalLayer3 o else #[]
        let textSubs := if oTcs.isEmpty then bc.subtypes else bc.subtypes.map (TextChange.applySubtype oTcs)
        let initSubs :=
          if bc.hasSimpleKeyword .changeling && (initTypes.contains .creature || initTypes.contains .kindred) then
            CardSubtype.allCreatureSubtypes.foldl (fun a x => if a.contains x then a else a.push x) textSubs
          else textSubs
        let (cur, stripped) :=
          if g.isOnActiveTeam ctrl then
            let next := KeywordAbility.livingMetalTypeMod.apply initTypes initSubs bc.supertypes
            (next, stepLayer4Stripped KeywordAbility.livingMetalTypeMod next false)
          else ((initTypes, initSubs, bc.supertypes), false)
        { types := cur.1
          subtypes :=
            if cur.1.contains .creature || cur.1.contains .kindred then cur.2.1
            else cur.2.1.filter CardSubtype.isNoncreature
          supertypes := cur.2.2
          strippedRulesTextByBasicLandSet := stripped } := by
    unfold evalLayer4Full evalLayer4Finish evalLayer4Prepare
    simp only [hlki, hbf, hfd, hnotBestow, Bool.false_eq_true, Bool.not_true, Bool.or_false,
      ↓reduceIte, Option.getD_none, hnoType, hnoBasic, hnoBasicAct, Bool.or_self,
      hnoOwnStat, Array.isEmpty_empty, Array.any_empty, Bool.true_or, Bool.or_true, Bool.false_or,
      Bool.not_false, Bool.true_and, Array.foldl_empty]
    rw [evalLayer4Branch_singleton _ lmEntry]
    · dsimp only [lmEntry]
      have hzp : (#[ZoneKind.battlefield].isEmpty ||
          #[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by
        rw [Array.contains_eq_any_beq, ← Array.any_toList]; decide
      simp only [StaticAbility.scopeSelf, ZoneSetSpec.battlefield, hzp, evalObjPredL4_sameAs_this,
        evalCondL4_isYourTurn, Option.all_some, Bool.true_and]
      rfl
    · dsimp only [Id.run, bind, pure]
      rcases ho with ⟨hmem, hdist⟩ | hnotMem
      · rcases list_split_unique_id g.battlefield o hmem hdist with ⟨l1, l2, hsplit, hl1, hl2⟩
        have hanyTrue : g.battlefield.any (·.id == o.id) = true := by
          rw [← Array.any_toList, List.any_eq_true]
          exact ⟨o, Array.mem_toList_iff.mpr hmem, beq_self_eq_true o.id⟩
        simp only [hanyTrue, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [forIn_array_noop_lm (g.zoneObjects .command)]
        · rw [← Array.forIn_toList, hsplit]
          rw [list_forIn_single_step_lm l1 l2 o #[] _ #[(L4TsSource.base, lmEntry)]]
          · rfl
          · intro x hx b
            rcases hl1 x hx with ⟨hxMem, hxNe⟩
            have hbeq : (x.id == o.id) = false := by
              cases h : (x.id == o.id) with
              | false => rfl
              | true => exact absurd (beq_iff_eq.mp h) hxNe
            rcases hbfNoStat x hxMem with hxfd | hxst
            · simp only [hxfd, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rfl
            · simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hxst,
                Array.isEmpty_empty, Bool.not_true, Bool.and_true]
              cases x.status.faceDown <;> rfl
          · simp only [hfd, Bool.not_false, Bool.and_true, ↓reduceIte, beq_self_eq_true,
              hlm, hnoOwnStat, Array.isEmpty_empty, Bool.not_true,
              Bool.false_eq_true]
            rfl
          · intro x hx
            rcases hl2 x hx with ⟨hxMem, hxNe⟩
            have hbeq : (x.id == o.id) = false := by
              cases h : (x.id == o.id) with
              | false => rfl
              | true => exact absurd (beq_iff_eq.mp h) hxNe
            rcases hbfNoStat x hxMem with hxfd | hxst
            · simp only [hxfd, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              rfl
            · simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hxst,
                Array.isEmpty_empty, Bool.not_true, Bool.and_true]
              cases x.status.faceDown <;> rfl
        · intro src hsrc
          have hst := hcmdNoStat src hsrc
          simp only [hst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
          rfl
      · have hanyFalse : g.battlefield.any (·.id == o.id) = false := by
          rw [← Array.any_toList, List.any_eq_false]
          intro src hsrc
          have hne := hnotMem src (Array.mem_toList_iff.mp hsrc)
          cases h : (src.id == o.id) with
          | false => simp
          | true => exact absurd (beq_iff_eq.mp h) hne
        simp only [hanyFalse, Bool.not_false, Bool.and_true, ↓reduceIte]
        rw [forIn_array_noop_lm (g.zoneObjects .command)]
        · rw [forIn_array_noop_lm g.battlefield #[]]
          · simp only [beq_self_eq_true, Bool.true_and, hlm, ↓reduceIte]
            rfl
          · intro src hsrc
            have hne := hnotMem src hsrc
            have hbeq : (src.id == o.id) = false := by
              cases h : (src.id == o.id) with
              | false => rfl
              | true => exact absurd (beq_iff_eq.mp h) hne
            rcases hbfNoStat src hsrc with hsfd | hsst
            · simp only [hsfd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              rfl
            · simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsst,
                Array.isEmpty_empty, Bool.not_true]
              cases src.status.faceDown <;> rfl
        · intro src hsrc
          have hst := hcmdNoStat src hsrc
          simp only [hst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte]
          rfl
  rw [hresEq]
  dsimp only [bc, ctrl, initTypes]
  constructor
  · intro hyour
    rw [hyour]
    simp only [↓reduceIte, livingMetalTypeMod_apply_preserves_supertypes,
      stepLayer4Stripped_livingMetalTypeMod_false]
    rw [livingMetalTypeMod_apply_types_eq, livingMetalTypeMod_apply_types_eq]
    exact ⟨rfl, trivial, trivial⟩
  · intro hopp
    rw [hopp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, trivial⟩

/-- CR 702.161a / 613.1a,d / 614.12 / 805.4a / 810.2: During its controller's (or shared team's)
turn, a face-up battlefield permanent with Living metal (either on `g.battlefield` or during
CR 614.12 ETB lookahead) is an artifact creature in addition to all of its existing base card
types, and `Game.snapshot` captures both `.artifact` and `.creature`. -/
theorem livingMetal_yourTurn_isArtifactCreature (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hlm : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasSimpleKeyword
      (.mechanic .livingMetal) = true)
    (hnoOwnStat : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (ho : (o ∈ g.battlefield ∧ DistinctObjectIds g.battlefield) ∨
          (∀ src ∈ g.battlefield, src.id ≠ o.id))
    (hyour : g.isOnActiveTeam ((g.controllerOf o).getD o.owner) = true) :
    g.isArtifact o = true ∧
    g.isCreature o = true ∧
    (∀ t ∈ (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types, g.hasType o t = true) ∧
    (g.snapshot o).types.contains .artifact = true ∧
    (g.snapshot o).types.contains .creature = true := by
  have hoSimple : o ∈ g.battlefield ∨ ∀ src ∈ g.battlefield, src.id ≠ o.id :=
    ho.imp (fun h => h.1) id
  have htypesEq := types_eq_evalLayer4Full_of_livingMetal g o hlki hbf hfd hnotBestow hlm hoSimple
  have hcore := (evalLayer4Full_battlefield_livingMetal_core g o hlki hbf hfd hnotBestow hlm
    hnoOwnStat hnoType hnoBasic hbfNoStat hcmdNoStat ho).1 hyour
  have hartMem : CardType.artifact ∈ (g.evalLayer4Full o).types := by
    rw [hcore.1]
    exact livingMetalTypeMod_apply_mem_artifact _ _ _
  have hcreMem : CardType.creature ∈ (g.evalLayer4Full o).types := by
    rw [hcore.1]
    exact livingMetalTypeMod_apply_mem_creature _ _ _
  have hart : g.isArtifact o = true := by
    unfold isArtifact hasType
    rw [htypesEq]
    exact Array.contains_iff_mem.mpr hartMem
  have hcre : g.isCreature o = true := by
    unfold isCreature hasType
    rw [htypesEq]
    exact Array.contains_iff_mem.mpr hcreMem
  refine ⟨hart, hcre, ?_, ?_, ?_⟩
  · intro t ht
    unfold hasType
    rw [htypesEq, hcore.1]
    apply Array.contains_iff_mem.mpr
    apply livingMetalTypeMod_apply_preserves_type
    generalize (if g.layerSummary.hasCopy = true then g.baseCard o else o.printed) = bc at ht ⊢
    split
    · exact ht
    · cases o.status.chosenCardType with
      | none => exact ht
      | some ct =>
        dsimp only
        split
        · exact ht
        · exact Array.mem_push.mpr (Or.inl ht)
  · rw [snapshot_types_eq_evalLayer4Full]
    exact Array.contains_iff_mem.mpr hartMem
  · rw [snapshot_types_eq_evalLayer4Full]
    exact Array.contains_iff_mem.mpr hcreMem

/-- CR 702.161a / 205.1b: Exact card-type biconditional during the controller's (or shared team's)
turn when `o.status.chosenCardType = none`: `g.hasType o t = true` iff `t` is one of `o`'s base
types or `t = .artifact` or `t = .creature`. -/
theorem livingMetal_yourTurn_hasType_iff (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hlm : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasSimpleKeyword
      (.mechanic .livingMetal) = true)
    (hnoOwnStat : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (ho : (o ∈ g.battlefield ∧ DistinctObjectIds g.battlefield) ∨
          (∀ src ∈ g.battlefield, src.id ≠ o.id))
    (hyour : g.isOnActiveTeam ((g.controllerOf o).getD o.owner) = true)
    (t : CardType) :
    g.hasType o t = true ↔
      t ∈ (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types ∨
        t = .artifact ∨ t = .creature := by
  have hoSimple : o ∈ g.battlefield ∨ ∀ src ∈ g.battlefield, src.id ≠ o.id :=
    ho.imp (fun h => h.1) id
  have htypesEq := types_eq_evalLayer4Full_of_livingMetal g o hlki hbf hfd hnotBestow hlm hoSimple
  have hcore := (evalLayer4Full_battlefield_livingMetal_core g o hlki hbf hfd hnotBestow hlm
    hnoOwnStat hnoType hnoBasic hbfNoStat hcmdNoStat ho).1 hyour
  have hinitEq :
      (if (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasProtectionFromChosenCardType then
        (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types
       else match o.status.chosenCardType with
         | some ct =>
           if (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types.contains ct then
             (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types
           else (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types.push ct
         | none => (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types) =
      (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types := by
    simp [hnoChosen]
  unfold hasType
  rw [htypesEq, hcore.1, hinitEq, Array.contains_iff_mem, livingMetalTypeMod_apply_mem_iff]

/-- CR 702.161a / 613.1d / 805.4a / 810.2: During an opponent's turn
(`g.isOnActiveTeam ctrl = false`) when `o.status.chosenCardType = none`, Living metal does not
animate `o`: `Game.types g o` and `(g.snapshot o).types` equal its base card types. -/
theorem livingMetal_opponentTurn_types (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hlm : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasSimpleKeyword
      (.mechanic .livingMetal) = true)
    (hnoOwnStat : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (ho : (o ∈ g.battlefield ∧ DistinctObjectIds g.battlefield) ∨
          (∀ src ∈ g.battlefield, src.id ≠ o.id))
    (hopp : g.isOnActiveTeam ((g.controllerOf o).getD o.owner) = false) :
    g.types o = (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types ∧
    (g.snapshot o).types = (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types := by
  have hoSimple : o ∈ g.battlefield ∨ ∀ src ∈ g.battlefield, src.id ≠ o.id :=
    ho.imp (fun h => h.1) id
  have htypesEq := types_eq_evalLayer4Full_of_livingMetal g o hlki hbf hfd hnotBestow hlm hoSimple
  have hcore := (evalLayer4Full_battlefield_livingMetal_core g o hlki hbf hfd hnotBestow hlm
    hnoOwnStat hnoType hnoBasic hbfNoStat hcmdNoStat ho).2 hopp
  have hinitEq :
      (if (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasProtectionFromChosenCardType then
        (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types
       else match o.status.chosenCardType with
         | some ct =>
           if (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types.contains ct then
             (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types
           else (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types.push ct
         | none => (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types) =
      (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types := by
    simp [hnoChosen]
  have hres : (g.evalLayer4Full o).types =
      (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types := by
    rw [hcore.1, hinitEq]
  exact ⟨htypesEq.trans hres, hres⟩

/-- CR 702.161a: On an opponent's turn, a Vehicle (`types = #[.artifact]`) with Living metal and no
other animation effects remains an artifact and is not a creature. -/
theorem livingMetal_vehicle_opponentTurn_notCreature (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hveh : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).types = #[.artifact])
    (hlm : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).hasSimpleKeyword
      (.mechanic .livingMetal) = true)
    (hnoOwnStat : (if g.layerSummary.hasCopy then g.baseCard o else o.printed).staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (if g.layerSummary.hasCopy then g.baseCard src else src.printed).staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (ho : (o ∈ g.battlefield ∧ DistinctObjectIds g.battlefield) ∨
          (∀ src ∈ g.battlefield, src.id ≠ o.id))
    (hopp : g.isOnActiveTeam ((g.controllerOf o).getD o.owner) = false) :
    g.isArtifact o = true ∧ g.isCreature o = false := by
  have hts := (livingMetal_opponentTurn_types g o hlki hbf hfd hnotBestow hnoChosen hlm hnoOwnStat
    hnoType hnoBasic hbfNoStat hcmdNoStat ho hopp).1
  unfold isArtifact isCreature hasType
  rw [hts, hveh, Array.contains_eq_any_beq, Array.contains_eq_any_beq, ← Array.any_toList,
    ← Array.any_toList]
  exact ⟨by decide, by decide⟩

/-- CR 702.161a: Explicit CR 702.161a static-wording equivalence in Layer 4: for a face-up
entering permanent `o` (absent from `g.battlefield`) with `Keyword.livingMetal` and no printed
static abilities, replacing `Keyword.livingMetal` with
`(KeywordAbility.expand Keyword.livingMetal).staticAbilities`
(`"During your turn, this permanent is an artifact creature in addition to its other types."`)
produces the exact same `Game.evalLayer4Full` result on both controller's and opponent's turns. -/
theorem evalLayer4Full_livingMetal_eq_expandedStatic (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoControl : g.layerSummary.hasControl = false)
    (hnoText : g.layerSummary.hasText = false)
    (hlm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = true)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hnoType : g.layerSummary.hasType = false)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨ src.printed.staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (hnotInBf : ∀ src ∈ g.battlefield, src.id ≠ o.id) :
    let oExp : GameObject :=
      { o with printed := { o.printed with
          keywords := o.printed.keywords.filter (· != Keyword.livingMetal)
          staticAbilities := (KeywordAbility.expand Keyword.livingMetal).staticAbilities } }
    g.evalLayer4Full o = g.evalLayer4Full oExp := by
  intro oExp
  have hnoBasicAct : g.hasActiveBasicLandSetEffect (some g.layerSummary) = false := by
    apply hasActiveBasicLandSetEffect_false_of_no_statics g hnoBasic _ hcmdNoStat
    intro src hsrc
    simp only [hnoCopy, Bool.false_eq_true, ↓reduceIte]
    exact hbfNoStat src hsrc
  have hanyFalse : g.battlefield.any (·.id == o.id) = false := by
    rw [← Array.any_toList, List.any_eq_false]
    intro src hsrc
    have hne := hnotInBf src (Array.mem_toList_iff.mp hsrc)
    cases h : (src.id == o.id) with
    | false => simp
    | true => exact absurd (beq_iff_eq.mp h) hne
  have hnoLmExp : oExp.printed.hasSimpleKeyword (.mechanic .livingMetal) = false := by
    change KeywordAbility.hasLivingMetal (o.printed.keywords.filter (· != Keyword.livingMetal)) = false
    apply Bool.eq_false_iff.mpr
    intro hmem
    rw [KeywordAbility.hasLivingMetal_iff_mem, Array.mem_filter] at hmem
    have hne := hmem.2
    have hself : (Keyword.livingMetal == Keyword.livingMetal) = true := rfl
    simp [bne, hself] at hne
  have hchExp : oExp.printed.hasSimpleKeyword .changeling = o.printed.hasSimpleKeyword .changeling := by
    apply Bool.eq_iff_iff.mpr
    change (o.printed.keywords.filter (· != Keyword.livingMetal)).contains Keyword.changeling = true ↔
      o.printed.keywords.contains Keyword.changeling = true
    rw [Array.contains_eq_any_beq, Array.contains_eq_any_beq, ← Array.any_toList, ← Array.any_toList,
      Array.toList_filter, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨x, hx, hbeq⟩
      exact ⟨x, (List.mem_filter.mp hx).1, hbeq⟩
    · rintro ⟨x, hx, hbeq⟩
      refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hbeq⟩
      cases x with
      | simple sk =>
        cases sk with
        | changeling => rfl
        | _ => exact Bool.noConfusion hbeq
      | _ => exact Bool.noConfusion hbeq
  have hprotExp : oExp.printed.hasProtectionFromChosenCardType =
      o.printed.hasProtectionFromChosenCardType := by
    unfold CardDef.hasProtectionFromChosenCardType
    have hkw : (oExp.printed.keywords.contains (.protection .chosenCardType)) =
        (o.printed.keywords.contains (.protection .chosenCardType)) := by
      apply Bool.eq_iff_iff.mpr
      change (o.printed.keywords.filter (· != Keyword.livingMetal)).contains (.protection .chosenCardType) = true ↔
        o.printed.keywords.contains (.protection .chosenCardType) = true
      rw [Array.contains_eq_any_beq, Array.contains_eq_any_beq, ← Array.any_toList, ← Array.any_toList,
        Array.toList_filter, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨x, hx, hbeq⟩
        exact ⟨x, (List.mem_filter.mp hx).1, hbeq⟩
      · rintro ⟨x, hx, hbeq⟩
        refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hbeq⟩
        cases x with
        | protection q => rfl
        | _ => exact Bool.noConfusion hbeq
    rw [hkw]
    have hstExpEq : oExp.printed.staticAbilities =
        #[StaticAbility.continuous (some .isYourTurn) StaticAbility.scopeSelf
          (.modifyTypes KeywordAbility.livingMetalTypeMod)] := by
      change (KeywordAbility.expand Keyword.livingMetal).staticAbilities = _
      rw [KeywordAbility.expand_livingMetal]
    rw [hnoOwnStat, hstExpEq, Array.any_empty, ← Array.any_toList, List.toList_toArray]
    simp [StaticAbility.anyRule, StaticAbility.anyRuleWithScope, ContinuousModification.flatten]
  have hctrlExp : g.controllerOf oExp = g.controllerOf o := by
    unfold controllerOf effectiveController? effectiveControllerWithApplied
    simp only [hlki, hnoControl, Bool.false_eq_true, Bool.not_false, Bool.or_true, ↓reduceIte,
      initialControllerOf, oExp]
  let ctrl := (g.controllerOf o).getD o.owner
  let lmEntry : Layer4Entry := {
    idx := 0
    ts := (0, 0)
    scope := .staticScope o ctrl (some .isYourTurn) StaticAbility.scopeSelf
    mod := KeywordAbility.livingMetalTypeMod
  }
  let lmEntryExp : Layer4Entry := {
    idx := 0
    ts := (0, 0)
    scope := .staticScope oExp ctrl (some .isYourTurn) StaticAbility.scopeSelf
    mod := KeywordAbility.livingMetalTypeMod
  }
  have hlhs :
      g.evalLayer4Full o =
        let initTypes :=
          if o.printed.hasProtectionFromChosenCardType then o.printed.types
          else match o.status.chosenCardType with
            | some t => if o.printed.types.contains t then o.printed.types else o.printed.types.push t
            | none => o.printed.types
        let initSubs :=
          if o.printed.hasSimpleKeyword .changeling && (initTypes.contains .creature || initTypes.contains .kindred) then
            CardSubtype.allCreatureSubtypes.foldl (fun a x => if a.contains x then a else a.push x) o.printed.subtypes
          else o.printed.subtypes
        let (cur, stripped) :=
          if g.isOnActiveTeam ctrl then
            let next := KeywordAbility.livingMetalTypeMod.apply initTypes initSubs o.printed.supertypes
            (next, stepLayer4Stripped KeywordAbility.livingMetalTypeMod next false)
          else ((initTypes, initSubs, o.printed.supertypes), false)
        { types := cur.1
          subtypes :=
            if cur.1.contains .creature || cur.1.contains .kindred then cur.2.1
            else cur.2.1.filter CardSubtype.isNoncreature
          supertypes := cur.2.2
          strippedRulesTextByBasicLandSet := stripped } := by
    unfold evalLayer4Full evalLayer4Finish evalLayer4Prepare
    simp only [hlki, hbf, hfd, hnotBestow, hnoCopy, hnoText, Bool.false_eq_true, Bool.not_true,
      Bool.or_false, ↓reduceIte, Option.getD_none, hnoType, hnoBasic, hnoBasicAct, Bool.or_self,
      hnoOwnStat, Array.isEmpty_empty, Array.any_empty, Bool.true_or, Bool.or_true, Bool.false_or,
      Bool.not_false, Bool.true_and, Array.foldl_empty]
    rw [evalLayer4Branch_singleton _ lmEntry]
    · dsimp only [lmEntry]
      have hzp : (#[ZoneKind.battlefield].isEmpty ||
          #[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by
        rw [Array.contains_eq_any_beq, ← Array.any_toList]; decide
      simp only [StaticAbility.scopeSelf, ZoneSetSpec.battlefield, hzp, evalObjPredL4_sameAs_this,
        evalCondL4_isYourTurn, Option.all_some, Bool.true_and]
      rfl
    · dsimp only [Id.run, bind, pure]
      simp only [hanyFalse, Bool.not_false, Bool.and_true, ↓reduceIte]
      rw [forIn_array_noop_lm (g.zoneObjects .command)]
      · rw [forIn_array_noop_lm g.battlefield #[]]
        · simp only [beq_self_eq_true, Bool.true_and, hlm, ↓reduceIte]
          rfl
        · intro src hsrc
          have hne := hnotInBf src hsrc
          have hbeq : (src.id == o.id) = false := by
            cases h : (src.id == o.id) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp h) hne
          rcases hbfNoStat src hsrc with hsfd | hsst
          · simp only [hsfd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
          · simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsst,
              Array.isEmpty_empty, Bool.not_true]
            cases src.status.faceDown <;> rfl
      · intro src hsrc
        have hst := hcmdNoStat src hsrc
        simp only [hst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        rfl
  have hrhs :
      g.evalLayer4Full oExp =
        let initTypes :=
          if o.printed.hasProtectionFromChosenCardType then o.printed.types
          else match o.status.chosenCardType with
            | some t => if o.printed.types.contains t then o.printed.types else o.printed.types.push t
            | none => o.printed.types
        let initSubs :=
          if o.printed.hasSimpleKeyword .changeling && (initTypes.contains .creature || initTypes.contains .kindred) then
            CardSubtype.allCreatureSubtypes.foldl (fun a x => if a.contains x then a else a.push x) o.printed.subtypes
          else o.printed.subtypes
        let (cur, stripped) :=
          if g.isOnActiveTeam ctrl then
            let next := KeywordAbility.livingMetalTypeMod.apply initTypes initSubs o.printed.supertypes
            (next, stepLayer4Stripped KeywordAbility.livingMetalTypeMod next false)
          else ((initTypes, initSubs, o.printed.supertypes), false)
        { types := cur.1
          subtypes :=
            if cur.1.contains .creature || cur.1.contains .kindred then cur.2.1
            else cur.2.1.filter CardSubtype.isNoncreature
          supertypes := cur.2.2
          strippedRulesTextByBasicLandSet := stripped } := by
    have hlkiExp : oExp.isLkiSnapshot = false := hlki
    have hbfExp : oExp.isOnBattlefield = true := hbf
    have hfdExp : oExp.status.faceDown = false := hfd
    have hnotBestowExp : isBestowAura oExp = false := hnotBestow
    have hstExpEq : oExp.printed.staticAbilities =
        #[StaticAbility.continuous (some .isYourTurn) StaticAbility.scopeSelf
          (.modifyTypes KeywordAbility.livingMetalTypeMod)] := by
      change (KeywordAbility.expand Keyword.livingMetal).staticAbilities = _
      rw [KeywordAbility.expand_livingMetal]
    have hnotEmpty1 : (#[StaticAbility.continuous (some .isYourTurn) StaticAbility.scopeSelf
        (.modifyTypes KeywordAbility.livingMetalTypeMod)].isEmpty) = false := rfl
    have hscSelf : StaticAbility.isScopeSelf StaticAbility.scopeSelf = true := rfl
    have htypesExp : oExp.printed.types = o.printed.types := rfl
    have hsubsExp : oExp.printed.subtypes = o.printed.subtypes := rfl
    have hsupsExp : oExp.printed.supertypes = o.printed.supertypes := rfl
    have hchosenExp : oExp.status.chosenCardType = o.status.chosenCardType := rfl
    unfold evalLayer4Full evalLayer4Finish evalLayer4Prepare
    simp only [hlkiExp, hbfExp, hfdExp, hnotBestowExp, hnoCopy, hnoText, Bool.false_eq_true,
      Bool.not_true, Bool.or_false, ↓reduceIte, Option.getD_none, hnoType, hnoBasic, hnoBasicAct,
      Bool.or_self, hprotExp, hchExp, htypesExp, hsubsExp, hsupsExp, hchosenExp,
      Array.isEmpty_empty, Bool.not_false, Bool.true_and, Bool.true_or, hstExpEq, hnotEmpty1]
    simp only [← Array.any_toList, ← Array.foldl_toList, List.any_cons,
      List.any_nil, List.foldl_cons, List.foldl_nil, Bool.or_false]
    rw [evalLayer4Branch_singleton _ lmEntryExp]
    · dsimp only [lmEntryExp]
      have hzp : (#[ZoneKind.battlefield].isEmpty ||
          #[ZoneKind.battlefield].contains ZoneKind.battlefield) = true := by
        rw [Array.contains_eq_any_beq, ← Array.any_toList]; decide
      simp only [StaticAbility.scopeSelf, ZoneSetSpec.battlefield, hzp, evalObjPredL4_sameAs_this,
        evalCondL4_isYourTurn, Option.all_some, Bool.true_and, Array.foldl_toList]
      rfl
    · dsimp only [Id.run, bind, pure]
      have hanyFalseExp : g.battlefield.toList.any (·.id == oExp.id) = false := by
        rw [Array.any_toList]; exact hanyFalse
      simp only [hanyFalseExp, Bool.not_false, Bool.and_true, ↓reduceIte]
      rw [forIn_array_noop_lm (g.zoneObjects .command)]
      · rw [forIn_array_noop_lm g.battlefield #[]]
        · simp only [hnoLmExp, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Bool.or_true, Array.isEmpty_empty, beq_self_eq_true, Bool.true_and,
            modAnyLeaf, hctrlExp]
          simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, hscSelf, ↓reduceIte,
            ContinuousModification.flatten]
          rfl
        · intro src hsrc
          have hne : src.id ≠ oExp.id := hnotInBf src hsrc
          have hbeq : (src.id == oExp.id) = false := by
            cases h : (src.id == oExp.id) with
            | false => rfl
            | true => exact absurd (beq_iff_eq.mp h) hne
          rcases hbfNoStat src hsrc with hsfd | hsst
          · simp only [hsfd, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rfl
          · simp only [hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsst,
              Array.isEmpty_empty, Bool.not_true]
            cases src.status.faceDown <;> rfl
      · intro src hsrc
        have hst := hcmdNoStat src hsrc
        simp only [hst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
        rfl
  rw [hlhs, hrhs]

/-! ### 9. CR 613.1d / 613.1f / 613.6 — Layer 4 vs. Layer 6 Separation -/

private def layerSummaryStepLm (ls : LayerSummary) (entry : EffectId × ContinuousEffect) :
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
  | _ => ls

private theorem list_forIn_yield_eq_foldl_lm {α β : Type} (xs : List α) (init : β)
    (step : β → α → β) :
    (forIn xs init (fun x b => (pure (ForInStep.yield (step b x)) : Id (ForInStep β))) : Id β) =
      pure (xs.foldl step init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (step init x)

private theorem forIn_array_eq_foldl_lm {α β : Type} (xs : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (step : β → α → β)
    (hf : ∀ x b, f x b = pure (.yield (step b x))) :
    (forIn xs init f : Id β).run = xs.toList.foldl step init := by
  have hfn : f = fun x b => pure (.yield (step b x)) := by
    funext x b
    exact hf x b
  rw [hfn, ← Array.forIn_toList, list_forIn_yield_eq_foldl_lm]
  rfl

private theorem layerSummary_eq_foldl_lm (g : Game) :
    g.layerSummary = g.activeEffects.toList.foldl layerSummaryStepLm {} := by
  unfold layerSummary
  cases he : g.activeEffects.isEmpty with
  | true =>
    have hsz : g.activeEffects.size = 0 := Array.isEmpty_iff_size_eq_zero.mp he
    have hempty : g.activeEffects = #[] := Array.eq_empty_of_size_eq_zero hsz
    simp [hempty]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply forIn_array_eq_foldl_lm
    intro ⟨_, s⟩ ls
    cases s with
    | layered sc eff d =>
      cases eff with
      | ptCda c => cases c <;> rfl
      | _ => rfl
    | permission p ps d =>
      cases ps <;> rfl
    | gameRule gr d =>
      cases gr with
      | cantHaveKeywords _ _ kws =>
        cases hk : kws.isEmpty <;> simp [layerSummaryStepLm, hk]
      | _ => rfl
    | _ => rfl

private theorem layerSummary_push_layer6_no_statics (g : Game) (eid : EffectId)
    (sc : ObjectScope) (add : AbilitySet) (rem : AbilityRemoval) (d : EffectDuration)
    (hnoStat : add.staticAbilities = #[]) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities add rem) d) }
    g'.layerSummary.hasCopy = g.layerSummary.hasCopy ∧
    g'.layerSummary.hasControl = g.layerSummary.hasControl ∧
    g'.layerSummary.hasText = g.layerSummary.hasText ∧
    g'.layerSummary.hasType = g.layerSummary.hasType ∧
    g'.layerSummary.hasBasicLandSet = g.layerSummary.hasBasicLandSet := by
  dsimp only
  rw [layerSummary_eq_foldl_lm, layerSummary_eq_foldl_lm]
  simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold layerSummaryStepLm
  simp only [hnoStat, Array.any_empty, Bool.or_false, and_self]

/-- CR 613.1d / 613.1f / 613.6 / 702.161a: Appending any Layer-6 ability-removal continuous effect
(`AbilityRemoval.all` such as *Dress Down* / *Humility*, or
`AbilityRemoval.loseKeywords #[Keyword.livingMetal]`) to `g.activeEffects` preserves
`isArtifact = true`, `isCreature = true`, and every base type on a face-up battlefield permanent
with Living metal during its controller's (or shared team's) turn. Combined with
`applyLayer6Removal_all_hasLivingMetal` and `applyLayer6Removal_loseLivingMetal_hasLivingMetal`,
removing Living metal in Layer 6 still leaves the permanent an artifact creature because Living
metal already applied in Layer 4. -/
theorem livingMetal_survives_layer6_removal (g : Game) (o : GameObject)
    (eid : EffectId) (sc : ObjectScope) (rem : AbilityRemoval) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoControl : g.layerSummary.hasControl = false)
    (hnoType : g.layerSummary.hasType = false)
    (hnoBasic : g.layerSummary.hasBasicLandSet = false)
    (hlm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = true)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨ src.printed.staticAbilities = #[])
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[])
    (ho : (o ∈ g.battlefield ∧ DistinctObjectIds g.battlefield) ∨
          (∀ src ∈ g.battlefield, src.id ≠ o.id))
    (hyour : g.isOnActiveTeam ((g.controllerOf o).getD o.owner) = true) :
    let g' : Game :=
      { g with activeEffects := g.activeEffects.push (eid, .layered sc (.abilities {} rem) d) }
    g'.isArtifact o = true ∧
    g'.isCreature o = true ∧
    (∀ t ∈ o.printed.types, g'.hasType o t = true) := by
  intro g'
  have hls := layerSummary_push_layer6_no_statics g eid sc {} rem d rfl
  have hcopy' : g'.layerSummary.hasCopy = false := hls.1.trans hnoCopy
  have hctrl' : g'.layerSummary.hasControl = false := hls.2.1.trans hnoControl
  have htype' : g'.layerSummary.hasType = false := hls.2.2.2.1.trans hnoType
  have hbasic' : g'.layerSummary.hasBasicLandSet = false := hls.2.2.2.2.trans hnoBasic
  have hctrlEq : g'.controllerOf o = g.controllerOf o := by
    unfold controllerOf effectiveController? effectiveControllerWithApplied
    simp only [hlki, hnoControl, hctrl', Bool.false_eq_true, Bool.not_false, Bool.or_true,
      ↓reduceIte, initialControllerOf, playerOf, g']
    rfl
  have hyour' : g'.isOnActiveTeam ((g'.controllerOf o).getD o.owner) = true := by
    rw [hctrlEq]
    exact hyour
  have hres := livingMetal_yourTurn_isArtifactCreature g' o hlki hbf hfd hnotBestow
    (by simp only [hcopy', Bool.false_eq_true, ↓reduceIte]; exact hlm)
    (by simp only [hcopy', Bool.false_eq_true, ↓reduceIte]; exact hnoOwnStat)
    htype' hbasic'
    (by intro src hsrc; simp only [hcopy', Bool.false_eq_true, ↓reduceIte]; exact hbfNoStat src hsrc)
    hcmdNoStat ho hyour'
  refine ⟨hres.1, hres.2.1, ?_⟩
  intro t ht
  exact hres.2.2.1 t (by simp only [hcopy', Bool.false_eq_true, ↓reduceIte]; exact ht)

private theorem hasAnyL4StaticMatching_false_of_no_statics
    (g : Game) (o : GameObject) (modPred : ContinuousModification → Bool)
    (hfd : o.status.faceDown = false)
    (hnoLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (src.printed.staticAbilities = #[] ∧
         (src.id != o.id || !src.printed.hasSimpleKeyword (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    g.hasAnyL4StaticMatching o modPred false = false := by
  unfold hasAnyL4StaticMatching
  apply forIn_match_false
  · intro src hsrc
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hbfNoStat src hsrc with hsfd | ⟨hsst, hnoLmSrc⟩
    · simp [hsfd]
    · have hlmF : (src.id == o.id && src.printed.hasSimpleKeyword (.mechanic .livingMetal)) = false := by
        cases hid : (src.id == o.id) with
        | false => rfl
        | true =>
          have hne : (src.id != o.id) = false := by simp [bne, hid]
          rw [hne, Bool.false_or] at hnoLmSrc
          cases hlm : src.printed.hasSimpleKeyword (.mechanic .livingMetal) with
          | false => rfl
          | true => simp [hlm] at hnoLmSrc
      simp only [hsst, Array.isEmpty_empty, Bool.not_true, Bool.false_and, Bool.or_false]
      rw [hlmF]
      simp
  · simp only [Bool.false_eq_true, ↓reduceIte, hfd, hnoLm, hnoOwnStat, Array.isEmpty_empty,
      Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false]
  · intro src hsrc
    have hst := hcmdNoStat src hsrc
    simp [hst]

/-- CR 613.1d / 613.1f / 613.6 / 702.161a: Conversely, appending a pure Layer-6 keyword-granting
continuous effect (`add = { keywords := #[Keyword.livingMetal] }`, no static abilities) to
`g.activeEffects` does not retroactively animate a permanent without Layer-1 Living metal in
Layer 4: `g'.types o = o.printed.types` (even during its controller's turn). -/
theorem layer6_livingMetal_grant_does_not_animate (g : Game) (o : GameObject)
    (eid : EffectId) (sc : ObjectScope) (d : EffectDuration)
    (hlki : o.isLkiSnapshot = false)
    (hbf : o.isOnBattlefield = true)
    (hfd : o.status.faceDown = false)
    (hnotBestow : isBestowAura o = false)
    (hnoChosen : o.status.chosenCardType = none)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoType : g.layerSummary.hasType = false)
    (hnoLm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (hnoOwnStat : o.printed.staticAbilities = #[])
    (hbfNoStat : ∀ src ∈ g.battlefield,
      src.status.faceDown = true ∨
        (src.printed.staticAbilities = #[] ∧
         (src.id != o.id || !src.printed.hasSimpleKeyword (.mechanic .livingMetal)) = true))
    (hcmdNoStat : ∀ src ∈ g.zoneObjects .command, src.printed.staticAbilities = #[]) :
    let g' : Game :=
      { g with activeEffects :=
          g.activeEffects.push (eid, .layered sc (.abilities { keywords := #[Keyword.livingMetal] } .none) d) }
    g'.types o = o.printed.types := by
  intro g'
  have hls := layerSummary_push_layer6_no_statics g eid sc { keywords := #[Keyword.livingMetal] } .none d rfl
  have hcopy' : g'.layerSummary.hasCopy = false := hls.1.trans hnoCopy
  have htype' : g'.layerSummary.hasType = false := hls.2.2.2.1.trans hnoType
  unfold types
  simp only [hlki, hnotBestow, hbf, htype', hcopy', Bool.false_eq_true, Bool.not_true,
    Bool.false_and, ↓reduceIte]
  rw [hasAnyL4StaticMatching_false_of_no_statics g' o _ hfd hnoLm hnoOwnStat hbfNoStat hcmdNoStat]
  simp only [Bool.not_false, ↓reduceIte, hfd, Bool.or_false, Bool.false_eq_true, hnoChosen]
  split <;> rfl

end Game
end Mtg.Engine
