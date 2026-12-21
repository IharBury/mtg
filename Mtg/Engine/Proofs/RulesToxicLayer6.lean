import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.164 Toxic AST, Total Toxic Value, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesToxicLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.164 (Toxic)** (subrules **CR 702.164a–b** on the 6 November 2026 Comprehensive
Rules, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and `Mtg.Engine.CardPrint`):

- **CR 702.164a / CR 702.1d** (static ability AST, `ParamKeywordTag.toxic` canonical Oracle name
  `"toxic"` and parsing across lowercase/title/uppercase forms, `KeywordTag` matching and `hasTag`
  equivalence with `KeywordAbility.hasToxic` across all `n : Nat` including `toxic 0`, empty
  `KeywordAbility.expand`, zero expanded triggers, `CardDef.toxic` equality with `toxicTotal`,
  Layer-3 text-change invariance across `KeywordAbility.toxic`, `toxicValues`, `toxicTotal`,
  `toxicCount`, and `hasToxic`, and pure `AstTransform.mapKeywordAbility` invariance)
- **CR 702.164b** (cumulative total toxic value: `isCumulative = true`, exact sum identity
  `toxicTotal ks = (toxicValues ks).toList.sum`, additive preservation across `KeywordAbility.add`,
  `merge`, and `mergeAll` for both distinct and duplicate `N` values—including the CR 702.164b
  `toxic 2 + toxic 1 = 3` example and duplicate `toxic n + toxic n = n + n`)
- **CR 122.1b** (absence of toxic keyword counters: `CounterKind.grantedKeyword?_ne_toxic`,
  `keywordCounterAbilities_toxicValues_empty`, and `keywordCounterAbilities_no_toxic`)
- **CR 101.2 / 113.6 / 113.7a / 305.7 / 608.2h / 613.1a,c,f / 702.164a–b / 708.2a**
  (CR 113.6 / 702.164a battlefield-only default in `keywordFunctionsInZone`—consulted by
  `extractNonBattlefieldSelfL6` for off-battlefield `Max speed —` self-grants under CR 702.178b /
  113.6c—zero `expandedKeywordTriggers`, `resolveProtectionKeywords`, `baseKeywordsWithCounters`,
  LKI snapshots, `EventObject.toCardDef`, `lkiEventObjectAsGameObject`, `EvalExpr.viewHasKeywordWith`
  live & LKI consistency, `mkLayer6InitState` face-down masking and face-up preservation,
  `applyLayer6Removal` / `applyLayer6Entry` cumulative addition / `finalizeLayer6State`,
  `evalLayer6Fast` vs. `evalLayer6` agreement, and `Game.snapshot` `.toxic` field consistency).

Re-exported by `Mtg.Engine.Proofs.RulesToxic`, which adds CR 702.164a canonical Oracle rendering
(`KeywordAbility.toOracleStr`), CR 702.164c / 120.3g / 108.4a / 120.8 / 122.1f / 122.6 / 510.2 /
609.1 / 614.1a / 615.1 combat player damage poison-counter assignment
(`Game.dealCombatStepToPlayerDealt`, `Game.dealCombatStepToPlayerPrevented`,
`Game.dealCombatStepToPlayerOrPw`, `Game.modifyPlayerCountersToPut`), strict exclusions for
noncombat damage (`Game.dealDamageToPlayer`) and non-player combat damage
(`Game.dealCombatStepToCreature`, `Game.applyMarkedDamage` per CR 120.3e, planeswalkers per
CR 120.3c / 506.2, battles per CR 120.3h / 310.6 / 506.2, and permanent redirection per CR 614.9),
simultaneous combat life-loss + poison-counter state reducers, multi-hit accumulation, and
CR 104.3d / 704.5c / 704.6b / 810.8a,d / 810.10 solo/FFA and Two-Headed Giant poison-loss SBAs.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Toxic n` keyword ability (CR 702.164a). -/
def toxic (n : Nat) : KeywordAbility := .toxic n

end Keyword

namespace KeywordAbility

/-- True when `ks` contains any `Toxic N` keyword ability (CR 702.164a / 702.1d). -/
def hasToxic (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .toxic _ => true | _ => false

/-- Individual toxic values `n` for each `.toxic n` instance in `ks`, preserving order and
multiplicity (CR 702.164a–b). -/
def toxicValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .toxic n => some n | _ => none

/-- Total number of `Toxic N` instances in `ks` (CR 702.164b). -/
def toxicCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .toxic _ => acc + 1 | _ => acc) 0

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Toxic N` keyword ability in Layer 6 (CR 702.164a / 702.1d). -/
def hasToxic (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasToxic (g.currentKeywords o)

/-- Current total toxic value of `o` in Layer 6 (CR 702.164b). -/
def toxicTotal (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.toxicTotal (g.currentKeywords o)

/-- Individual toxic values currently on `o` in Layer 6, preserving order and multiplicity
(CR 702.164a–b). -/
def toxicValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.toxicValues (g.currentKeywords o)

/-- Number of `Toxic N` instances currently on `o` in Layer 6 (CR 702.164b). -/
def toxicCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.toxicCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `KeywordAbility.toxic` -/

private def isToxicKw : KeywordAbility → Bool
  | .toxic _ => true
  | _ => false

private def toxicVal? : KeywordAbility → Option Nat
  | .toxic n => some n
  | _ => none

private theorem hasToxic_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasToxic ks = ks.toList.any isToxicKw := by
  unfold KeywordAbility.hasToxic
  rw [← Array.any_toList]
  rfl

private theorem toxicValues_eq_toList_filterMap (ks : Array KeywordAbility) :
    (KeywordAbility.toxicValues ks).toList = ks.toList.filterMap toxicVal? := by
  unfold KeywordAbility.toxicValues
  rw [Array.toList_filterMap]
  rfl

private theorem list_toxicTotal_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .toxic n => acc + n | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap toxicVal?).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | toxic n =>
      rw [ih (init + n)]
      simp [toxicVal?]
      omega
    | _ =>
      rw [ih init]
      rfl

private theorem list_toxicCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .toxic _ => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap toxicVal?).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | toxic n =>
      rw [ih (init + 1)]
      simp [toxicVal?]
      omega
    | _ =>
      rw [ih init]
      rfl

private theorem toxicTotal_eq_filterMap_sum (ks : Array KeywordAbility) :
    KeywordAbility.toxicTotal ks = (ks.toList.filterMap toxicVal?).sum := by
  unfold KeywordAbility.toxicTotal
  rw [← Array.foldl_toList, list_toxicTotal_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem toxicCount_eq_filterMap_length (ks : Array KeywordAbility) :
    KeywordAbility.toxicCount ks = (ks.toList.filterMap toxicVal?).length := by
  unfold KeywordAbility.toxicCount
  rw [← Array.foldl_toList, list_toxicCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem toxicValues_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.toxicValues (ks.push k) =
      match k with
      | .toxic n => (KeywordAbility.toxicValues ks).push n
      | _ => KeywordAbility.toxicValues ks := by
  apply Array.ext'
  rw [toxicValues_eq_toList_filterMap, Array.toList_push, List.filterMap_append]
  cases k with
  | toxic n =>
    simp [toxicVal?, toxicValues_eq_toList_filterMap]
  | _ =>
    simp [toxicVal?, toxicValues_eq_toList_filterMap]

private theorem toxicTotal_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.toxicTotal (ks.push k) =
      KeywordAbility.toxicTotal ks + match k with | .toxic n => n | _ => 0 := by
  unfold KeywordAbility.toxicTotal
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  cases k <;> simp

private theorem toxicCount_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.toxicCount (ks.push k) =
      KeywordAbility.toxicCount ks + match k with | .toxic _ => 1 | _ => 0 := by
  unfold KeywordAbility.toxicCount
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  cases k <;> simp

private theorem array_filter_toxicTotal_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.toxicTotal (ks.filter p) ≤ KeywordAbility.toxicTotal ks := by
  rw [toxicTotal_eq_filterMap_sum, toxicTotal_eq_filterMap_sum, Array.toList_filter]
  induction ks.toList with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k <;> cases h : toxicVal? k <;> simp [h] <;> omega

private theorem array_filter_toxicCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.toxicCount (ks.filter p) ≤ KeywordAbility.toxicCount ks := by
  rw [toxicCount_eq_filterMap_length, toxicCount_eq_filterMap_length, Array.toList_filter]
  induction ks.toList with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k <;> cases h : toxicVal? k <;> simp [h] <;> omega

private theorem filter_toxicValues_of_keeps_toxic (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool)
    (hkeep : ∀ n, p (.toxic n) = true) :
    KeywordAbility.toxicValues (ks.filter p) = KeywordAbility.toxicValues ks := by
  apply Array.ext'
  rw [toxicValues_eq_toList_filterMap, toxicValues_eq_toList_filterMap, Array.toList_filter]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases k with
    | toxic n =>
      simp [hkeep n, toxicVal?, ih]
    | _ =>
      split <;> exact ih

private theorem filter_toxicValues_of_drops_toxic (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool)
    (hdrop : ∀ n, p (.toxic n) = false) :
    KeywordAbility.toxicValues (ks.filter p) = #[] := by
  apply Array.ext'
  rw [toxicValues_eq_toList_filterMap, Array.toList_filter]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases k with
    | toxic n =>
      simp only [hdrop n, Bool.false_eq_true, ↓reduceIte]
      exact ih
    | _ =>
      split
      · change List.filterMap toxicVal? (List.filter p rest) = #[].toList
        exact ih
      · exact ih

private theorem keyword_beq_toxic_iff (a : KeywordAbility) (n : Nat) :
    (a == KeywordAbility.toxic n) = true ↔ a = .toxic n := by
  cases a with
  | toxic m =>
    change (m == n) = true ↔ KeywordAbility.toxic m = .toxic n
    rw [beq_iff_eq]
    exact ⟨fun h => congrArg KeywordAbility.toxic h, fun h => KeywordAbility.toxic.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem toxic_beq_keyword_iff (n : Nat) (b : KeywordAbility) :
    (KeywordAbility.toxic n == b) = true ↔ b = .toxic n := by
  cases b with
  | toxic m =>
    change (n == m) = true ↔ KeywordAbility.toxic m = .toxic n
    rw [beq_iff_eq]
    exact ⟨fun h => congrArg KeywordAbility.toxic h.symm,
      fun h => (KeywordAbility.toxic.inj h).symm⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-! ### 1. CR 702.164a / CR 702.1d — Static Ability AST, Tag Metadata, Tag Matching, Expansion & Layer 3 -/

namespace ParamKeywordTag

/-- CR 702.164a: Canonical Oracle text name of `ParamKeywordTag.toxic`. -/
theorem toxic_oracleName : ParamKeywordTag.toxic.oracleName = "toxic" := rfl

/-- CR 702.164a: `ParamKeywordTag.ofOracle?` parses `"toxic"` to `some .toxic`. -/
theorem toxic_ofOracle? : ParamKeywordTag.ofOracle? "toxic" = some .toxic := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "toxic".trimAscii.copy = "toxic" :=
    trimAscii_copy_eq_self_of_no_ws "toxic" (by decide)
  have hlow : "toxic".map Char.toLower = "toxic" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.164a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Toxic"` to
`some .toxic`. -/
theorem toxic_ofOracle?_title : ParamKeywordTag.ofOracle? "Toxic" = some .toxic := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Toxic".trimAscii.copy = "Toxic" :=
    trimAscii_copy_eq_self_of_no_ws "Toxic" (by decide)
  have hlow : "Toxic".map Char.toLower = "toxic" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.164a: `ParamKeywordTag.ofOracle?` parses uppercase `"TOXIC"` to `some .toxic`. -/
theorem toxic_ofOracle?_upper : ParamKeywordTag.ofOracle? "TOXIC" = some .toxic := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "TOXIC".trimAscii.copy = "TOXIC" :=
    trimAscii_copy_eq_self_of_no_ws "TOXIC" (by decide)
  have hlow : "TOXIC".map Char.toLower = "toxic" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.164a: Layer-3 text-changing effects leave `KeywordAbility.toxic n`
invariant (it names no color word, basic land type, or creature type). -/
theorem applyTextChanges_toxic (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.toxic n) = KeywordAbility.toxic n := by
  change (if tcs.isEmpty then KeywordAbility.toxic n else KeywordAbility.toxic n) = _
  split <;> rfl

private theorem toxicVal?_applyTextChanges (tcs : Array TextChange) (kw : KeywordAbility) :
    toxicVal? (HasTextChange.applyTextChanges tcs kw) = toxicVal? kw := by
  by_cases hemp : tcs.isEmpty = true
  · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    cases kw <;> rfl
  · cases kw with
    | toxic n =>
      rw [applyTextChanges_toxic]
    | _ =>
      change toxicVal? (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

end HasTextChange

namespace AstTransform

/-- CR 702.164a: Pure AST traversal (`AstTransform.mapKeywordAbility`) leaves
`KeywordAbility.toxic n` invariant for every `tr : AstTransform`. -/
theorem mapKeywordAbility_toxic (tr : AstTransform) (n : Nat) :
    tr.mapKeywordAbility (.toxic n) = .toxic n := rfl

end AstTransform

namespace CardDef

/-- CR 702.164b: `CardDef.toxic` equals `KeywordAbility.toxicTotal c.keywords`. -/
theorem toxic_eq_toxicTotal (c : CardDef) :
    c.toxic = KeywordAbility.toxicTotal c.keywords := rfl

end CardDef

namespace KeywordAbility

/-- CR 702.164a: `KeywordAbility.toxic n` never matches any simple keyword tag. -/
theorem matchesTag_toxic_simple (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.toxic n).matchesTag (.simple sk) = false := rfl

/-- CR 702.164a / 702.1d: `KeywordAbility.toxic n` matches `.param pt` if and only if
`pt = .toxic` (for all `n : Nat`, including `toxic 0`). -/
theorem matchesTag_toxic_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.toxic n).matchesTag (.param pt) = true ↔ pt = .toxic := by
  cases pt with
  | toxic => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.164a / 702.1d: A keyword `kw` matches `.param .toxic` if and only if
`kw = .toxic n` for some `n : Nat`. -/
theorem matchesTag_eq_param_toxic_iff (kw : KeywordAbility) :
    kw.matchesTag (.param .toxic) = true ↔ ∃ n, kw = .toxic n := by
  cases kw with
  | toxic n => exact ⟨fun _ => ⟨n, rfl⟩, fun _ => rfl⟩
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

/-- CR 702.164a / 702.1d: `KeywordAbility.hasTag ks (.param .toxic)` agrees with
`KeywordAbility.hasToxic ks`. -/
theorem hasTag_toxic_eq_hasToxic (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param .toxic) = KeywordAbility.hasToxic ks := by
  unfold KeywordAbility.hasTag
  rw [← Array.any_toList, hasToxic_eq_any_list]
  have hfn : (fun k : KeywordAbility => k.matchesTag (.param .toxic)) = isToxicKw := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [matchesTag_eq_param_toxic_iff]
    cases k with
    | toxic n => exact ⟨fun _ => rfl, fun _ => ⟨n, rfl⟩⟩
    | _ => exact ⟨fun ⟨_, h⟩ => KeywordAbility.noConfusion h, fun h => Bool.noConfusion h⟩
  rw [hfn]

/-- CR 702.164a: Toxic is a pure static ability—`KeywordAbility.expand (.toxic n)` emits zero
triggered abilities, zero static abilities, zero activated abilities, zero special actions, zero
additional/alternative costs, and zero spell instructions. -/
theorem expand_toxic_empty (n : Nat) :
    KeywordAbility.expand (.toxic n) = {} := rfl

/-- CR 702.164a–b: Expanding any array of Toxic instances `ns.map KeywordAbility.toxic` produces
the empty `ExpandedKeyword` `{}`. -/
theorem expandAll_toxic_map_empty (ns : Array Nat) :
    KeywordAbility.expandAll (ns.map KeywordAbility.toxic) = {} := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [← Array.foldl_toList, Array.toList_map, Array.toList_map]
  suffices ∀ (xs : List Nat),
      ((xs.map KeywordAbility.toxic).map KeywordAbility.expand).foldl ExpandedKeyword.merge {} = {} by
    exact this ns.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons n rest ih =>
    simp only [List.map_cons, List.foldl_cons, expand_toxic_empty]
    have hmerge : ExpandedKeyword.merge {} {} = {} := rfl
    rw [hmerge]
    exact ih

/-- CR 612.2 / 613.1c / 702.164a–b: Layer-3 text changes preserve `KeywordAbility.toxicValues`
identically across arbitrary keyword arrays. -/
theorem toxicValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.toxicValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.toxicValues ks := by
  by_cases hemp : tcs.isEmpty = true
  · have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    have h1 : HasTextChange.applyTextChanges #[] ks = ks := rfl
    rw [h1]
  · have hmap : HasTextChange.applyTextChanges tcs ks =
        ks.map (HasTextChange.applyTextChanges tcs) := by
      change (if tcs.isEmpty || ks.isEmpty then ks
        else ks.map (HasTextChange.applyTextChanges tcs)) = _
      by_cases hks : ks.isEmpty = true
      · have hkeq : ks = #[] := Array.isEmpty_iff.mp hks
        subst hkeq
        simp
      · simp [hemp, hks]
    rw [hmap]
    apply Array.ext'
    rw [toxicValues_eq_toList_filterMap, toxicValues_eq_toList_filterMap, Array.toList_map,
      List.filterMap_map]
    have hcomp : (toxicVal? ∘ HasTextChange.applyTextChanges tcs) = toxicVal? :=
      funext (HasTextChange.toxicVal?_applyTextChanges tcs)
    rw [hcomp]

/-- CR 612.2 / 613.1c / 702.164b: Layer-3 text changes preserve `KeywordAbility.toxicTotal`. -/
theorem toxicTotal_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.toxicTotal (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.toxicTotal ks := by
  rw [toxicTotal_eq_filterMap_sum, toxicTotal_eq_filterMap_sum,
    ← toxicValues_eq_toList_filterMap, ← toxicValues_eq_toList_filterMap,
    toxicValues_applyTextChanges]

/-- CR 612.2 / 613.1c / 702.164b: Layer-3 text changes preserve `KeywordAbility.toxicCount`. -/
theorem toxicCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.toxicCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.toxicCount ks := by
  rw [toxicCount_eq_filterMap_length, toxicCount_eq_filterMap_length,
    ← toxicValues_eq_toList_filterMap, ← toxicValues_eq_toList_filterMap,
    toxicValues_applyTextChanges]

/-! ### 2. CR 702.164b — Total Toxic Value & Cumulative Multiplicity -/

/-- CR 702.164b: Toxic is cumulative (`isCumulative = true`), so multiple instances—including
identical values—are preserved and summed rather than deduplicated. -/
theorem toxic_isCumulative (n : Nat) :
    (KeywordAbility.toxic n).isCumulative = true := rfl

/-- CR 702.164b: `KeywordAbility.toxicTotal ks` equals the exact sum of all `N` values across
every `.toxic N` instance in `ks`. -/
theorem toxicTotal_eq_toxicValues_sum (ks : Array KeywordAbility) :
    KeywordAbility.toxicTotal ks = (KeywordAbility.toxicValues ks).toList.sum := by
  rw [toxicTotal_eq_filterMap_sum, toxicValues_eq_toList_filterMap]

/-- CR 702.164b: `KeywordAbility.toxicCount ks` equals `(KeywordAbility.toxicValues ks).size`. -/
theorem toxicCount_eq_toxicValues_size (ks : Array KeywordAbility) :
    KeywordAbility.toxicCount ks = (KeywordAbility.toxicValues ks).size := by
  rw [toxicCount_eq_filterMap_length, ← toxicValues_eq_toList_filterMap, Array.length_toList]

/-- CR 702.164a: `KeywordAbility.hasToxic ks = true` iff `ks` contains `.toxic n` for some `n`. -/
theorem hasToxic_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasToxic ks = true ↔ ∃ n, KeywordAbility.toxic n ∈ ks := by
  rw [hasToxic_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, htox⟩
    cases k with
    | toxic n => exact ⟨n, Array.mem_toList_iff.mp hk⟩
    | _ => exact Bool.noConfusion htox
  · rintro ⟨n, hmem⟩
    exact ⟨.toxic n, Array.mem_toList_iff.mpr hmem, rfl⟩

/-- CR 702.164a–b: `KeywordAbility.toxicCount ks > 0` iff `KeywordAbility.hasToxic ks = true`. -/
theorem toxicCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.toxicCount ks ↔ KeywordAbility.hasToxic ks = true := by
  rw [toxicCount_eq_filterMap_length, hasToxic_iff_exists_mem]
  constructor
  · intro hpos
    cases hfm : ks.toList.filterMap toxicVal? with
    | nil => rw [hfm] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    | cons n rest =>
      have hmem : n ∈ ks.toList.filterMap toxicVal? := by rw [hfm]; simp
      rcases List.mem_filterMap.mp hmem with ⟨k, hk, hkv⟩
      cases k with
      | toxic m =>
        injection hkv with hmn
        subst hmn
        exact ⟨m, Array.mem_toList_iff.mp hk⟩
      | _ => exact nomatch hkv
  · rintro ⟨n, hmem⟩
    have hmem' : n ∈ ks.toList.filterMap toxicVal? :=
      List.mem_filterMap.mpr ⟨.toxic n, Array.mem_toList_iff.mpr hmem, rfl⟩
    exact List.length_pos_of_mem hmem'

/-- CR 612.2 / 613.1c / 702.164a: Layer-3 text changes preserve `KeywordAbility.hasToxic`. -/
theorem hasToxic_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasToxic (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasToxic ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← toxicCount_pos_iff, ← toxicCount_pos_iff, toxicCount_applyTextChanges]

private theorem list_le_sum_of_mem_tox {n : Nat} {xs : List Nat} (h : n ∈ xs) :
    n ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    simp only [List.sum_cons]
    cases List.mem_cons.mp h with
    | inl heq => subst heq; omega
    | inr hrest => have := ih hrest; omega

private theorem list_exists_pos_of_sum_pos_tox {xs : List Nat} (h : 0 < xs.sum) :
    ∃ n ∈ xs, 0 < n := by
  induction xs with
  | nil => simp at h
  | cons a rest ih =>
    simp only [List.sum_cons] at h
    by_cases ha : 0 < a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have hrest : 0 < rest.sum := by omega
      rcases ih hrest with ⟨b, hb, hbpos⟩
      exact ⟨b, List.mem_cons_of_mem a hb, hbpos⟩

/-- CR 702.164b: `KeywordAbility.toxicTotal ks > 0` iff `ks` contains `.toxic n` with `n > 0`. -/
theorem toxicTotal_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.toxicTotal ks ↔ ∃ n, 0 < n ∧ KeywordAbility.toxic n ∈ ks := by
  rw [toxicTotal_eq_filterMap_sum]
  constructor
  · intro hpos
    rcases list_exists_pos_of_sum_pos_tox hpos with ⟨n, hn, hnpos⟩
    rcases List.mem_filterMap.mp hn with ⟨k, hk, hkv⟩
    cases k with
    | toxic m =>
      injection hkv with hmn
      subst hmn
      exact ⟨m, hnpos, Array.mem_toList_iff.mp hk⟩
    | _ => exact nomatch hkv
  · rintro ⟨n, hnpos, hmem⟩
    have hn : n ∈ ks.toList.filterMap toxicVal? :=
      List.mem_filterMap.mpr ⟨.toxic n, Array.mem_toList_iff.mpr hmem, rfl⟩
    have hle : n ≤ (ks.toList.filterMap toxicVal?).sum := list_le_sum_of_mem_tox hn
    omega

/-- CR 702.164a–b: Any positive total toxic value implies `hasToxic = true`. -/
theorem hasToxic_of_toxicTotal_pos (ks : Array KeywordAbility)
    (hpos : 0 < KeywordAbility.toxicTotal ks) :
    KeywordAbility.hasToxic ks = true := by
  rcases (toxicTotal_pos_iff ks).mp hpos with ⟨n, _, hmem⟩
  exact (hasToxic_iff_exists_mem ks).mpr ⟨n, hmem⟩

/-- CR 702.164b: A singleton `#[.toxic n]` has total toxic value `n`. -/
theorem toxicTotal_singleton (n : Nat) :
    KeywordAbility.toxicTotal #[.toxic n] = n := by
  simp [KeywordAbility.toxicTotal]

/-- CR 702.164b: A creature with only `toxic 0` has total toxic value `0` while still having
`hasToxic = true` (CR 702.1d / 702.164a). -/
theorem toxic_zero_hasToxic_and_total_zero :
    KeywordAbility.hasToxic #[.toxic 0] = true ∧
    KeywordAbility.toxicTotal #[.toxic 0] = 0 :=
  ⟨(hasToxic_iff_exists_mem #[.toxic 0]).mpr ⟨0, by simp⟩, by simp [KeywordAbility.toxicTotal]⟩

/-- CR 702.164b: `KeywordAbility.add ks (.toxic n)` always appends `.toxic n` without
deduplicating, even when `.toxic n` is already in `ks`. -/
theorem add_toxic_eq_push (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.toxic n) = ks.push (.toxic n) := rfl

/-- CR 702.164b: Adding `.toxic n` appends `n` to `toxicValues` and increases `toxicTotal` by
exact `n` and `toxicCount` by `1`. -/
theorem toxic_add_toxic (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.toxicValues (KeywordAbility.add ks (.toxic n)) =
      (KeywordAbility.toxicValues ks).push n ∧
    KeywordAbility.toxicTotal (KeywordAbility.add ks (.toxic n)) =
      KeywordAbility.toxicTotal ks + n ∧
    KeywordAbility.toxicCount (KeywordAbility.add ks (.toxic n)) =
      KeywordAbility.toxicCount ks + 1 ∧
    KeywordAbility.hasToxic (KeywordAbility.add ks (.toxic n)) = true := by
  rw [add_toxic_eq_push, toxicValues_push, toxicTotal_push, toxicCount_push]
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact (toxicCount_pos_iff _).mp (by rw [toxicCount_push]; dsimp only; omega)

/-- CR 702.164b: Adding any non-toxic keyword `k` leaves `toxicValues`, `toxicTotal`,
`toxicCount`, and `hasToxic` unchanged. -/
theorem toxic_add_other (ks : Array KeywordAbility) (k : KeywordAbility)
    (hne : ∀ n, k ≠ .toxic n) :
    KeywordAbility.toxicValues (KeywordAbility.add ks k) = KeywordAbility.toxicValues ks ∧
    KeywordAbility.toxicTotal (KeywordAbility.add ks k) = KeywordAbility.toxicTotal ks ∧
    KeywordAbility.toxicCount (KeywordAbility.add ks k) = KeywordAbility.toxicCount ks ∧
    KeywordAbility.hasToxic (KeywordAbility.add ks k) = KeywordAbility.hasToxic ks := by
  have hval : KeywordAbility.toxicValues (KeywordAbility.add ks k) =
      KeywordAbility.toxicValues ks := by
    unfold KeywordAbility.add
    split
    · rw [toxicValues_push]
      cases k with
      | toxic n => exact absurd rfl (hne n)
      | _ => rfl
    · rfl
  have htot : KeywordAbility.toxicTotal (KeywordAbility.add ks k) =
      KeywordAbility.toxicTotal ks := by
    rw [toxicTotal_eq_toxicValues_sum, toxicTotal_eq_toxicValues_sum, hval]
  have hcnt : KeywordAbility.toxicCount (KeywordAbility.add ks k) =
      KeywordAbility.toxicCount ks := by
    rw [toxicCount_eq_toxicValues_size, toxicCount_eq_toxicValues_size, hval]
  have hhas : KeywordAbility.hasToxic (KeywordAbility.add ks k) =
      KeywordAbility.hasToxic ks := by
    apply Bool.eq_iff_iff.mpr
    rw [← toxicCount_pos_iff, ← toxicCount_pos_iff, hcnt]
  exact ⟨hval, htot, hcnt, hhas⟩

/-- CR 702.164b: `KeywordAbility.merge ks extra` concatenates `toxicValues` additively. -/
theorem toxicValues_merge (ks extra : Array KeywordAbility) :
    KeywordAbility.toxicValues (KeywordAbility.merge ks extra) =
      KeywordAbility.toxicValues ks ++ KeywordAbility.toxicValues extra := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.toxicValues (xs.foldl KeywordAbility.add acc) =
        KeywordAbility.toxicValues acc ++ (xs.filterMap toxicVal?).toArray by
    have h := this extra.toList ks
    rw [← toxicValues_eq_toList_filterMap, Array.toArray_toList] at h
    exact h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    cases k with
    | toxic n =>
      rw [(toxic_add_toxic acc n).1]
      apply Array.ext'
      simp [toxicVal?]
    | _ =>
      rw [(toxic_add_other acc _ (fun _ h => KeywordAbility.noConfusion h)).1]
      rfl

/-- CR 702.164b: `KeywordAbility.merge ks extra` sums total toxic values additively:
`toxicTotal (merge ks extra) = toxicTotal ks + toxicTotal extra`. -/
theorem toxicTotal_merge (ks extra : Array KeywordAbility) :
    KeywordAbility.toxicTotal (KeywordAbility.merge ks extra) =
      KeywordAbility.toxicTotal ks + KeywordAbility.toxicTotal extra := by
  rw [toxicTotal_eq_toxicValues_sum, toxicTotal_eq_toxicValues_sum, toxicTotal_eq_toxicValues_sum,
    toxicValues_merge, Array.toList_append, List.sum_append]

/-- CR 702.164b: `KeywordAbility.merge ks extra` sums toxic instance counts additively. -/
theorem toxicCount_merge (ks extra : Array KeywordAbility) :
    KeywordAbility.toxicCount (KeywordAbility.merge ks extra) =
      KeywordAbility.toxicCount ks + KeywordAbility.toxicCount extra := by
  rw [toxicCount_eq_toxicValues_size, toxicCount_eq_toxicValues_size,
    toxicCount_eq_toxicValues_size, toxicValues_merge, Array.size_append]

/-- CR 702.164a–b: `KeywordAbility.merge ks extra` has toxic iff either side has toxic. -/
theorem merge_hasToxic_iff (ks extra : Array KeywordAbility) :
    KeywordAbility.hasToxic (KeywordAbility.merge ks extra) = true ↔
      KeywordAbility.hasToxic ks = true ∨ KeywordAbility.hasToxic extra = true := by
  rw [← toxicCount_pos_iff, ← toxicCount_pos_iff, ← toxicCount_pos_iff, toxicCount_merge]
  omega

/-- CR 702.164b: `KeywordAbility.mergeAll kss` sums `toxicTotal` across every source array in `kss`. -/
theorem toxicTotal_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.toxicTotal (KeywordAbility.mergeAll kss) =
      (kss.toList.map KeywordAbility.toxicTotal).sum := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.toxicTotal (xs.foldl KeywordAbility.merge acc) =
        KeywordAbility.toxicTotal acc + (xs.map KeywordAbility.toxicTotal).sum by
    have h := this kss.toList #[]
    have hemp : KeywordAbility.toxicTotal #[] = 0 := rfl
    rw [hemp, Nat.zero_add] at h
    exact h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, toxicTotal_merge]
    omega

/-- CR 702.164b official example: If a creature with `toxic 2` gains `toxic 1` due to another
effect, its total toxic value is `3`. -/
theorem toxicTotal_example_2_plus_1 :
    KeywordAbility.toxicTotal (KeywordAbility.merge #[.toxic 2] #[.toxic 1]) = 3 := by
  rw [toxicTotal_merge, toxicTotal_singleton, toxicTotal_singleton]

/-- CR 702.164b: Two identical `toxic n` instances on the same creature sum to `n + n`
(non-redundant). -/
theorem toxicTotal_duplicate_same_n (n : Nat) :
    KeywordAbility.toxicTotal (KeywordAbility.add #[.toxic n] (.toxic n)) = n + n := by
  rw [(toxic_add_toxic #[.toxic n] n).2.1, toxicTotal_singleton]

/-- CR 702.164b: `toxicTotal` over `ns.map KeywordAbility.toxic` equals `ns.toList.sum`. -/
theorem toxicTotal_map_toxic (ns : Array Nat) :
    KeywordAbility.toxicTotal (ns.map KeywordAbility.toxic) = ns.toList.sum := by
  rw [toxicTotal_eq_filterMap_sum, Array.toList_map, List.filterMap_map]
  have hcomp : (toxicVal? ∘ KeywordAbility.toxic) = some := rfl
  rw [hcomp, List.filterMap_some]

/-- Filtering out every keyword matching `.param .toxic` yields `toxicValues = #[]`,
`toxicTotal = 0`, `toxicCount = 0`, and `hasToxic = false`. -/
theorem toxic_filter_not_param_toxic (ks : Array KeywordAbility) :
    let ks' := ks.filter (fun k => !k.matchesTag (.param .toxic))
    KeywordAbility.toxicValues ks' = #[] ∧
    KeywordAbility.toxicTotal ks' = 0 ∧
    KeywordAbility.toxicCount ks' = 0 ∧
    KeywordAbility.hasToxic ks' = false := by
  intro ks'
  have hvals : KeywordAbility.toxicValues ks' = #[] :=
    filter_toxicValues_of_drops_toxic ks _ (fun _ => rfl)
  have htot : KeywordAbility.toxicTotal ks' = 0 := by
    rw [toxicTotal_eq_toxicValues_sum, hvals]; rfl
  have hcnt : KeywordAbility.toxicCount ks' = 0 := by
    rw [toxicCount_eq_toxicValues_size, hvals]; rfl
  refine ⟨hvals, htot, hcnt, ?_⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (toxicCount_pos_iff ks').mpr h
  omega

end KeywordAbility

/-! ### 3. CR 122.1b — Absence of Toxic Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No `CounterKind` keyword counter grants Toxic. -/
theorem grantedKeyword?_ne_toxic (c : CounterKind) (n : Nat) :
    c.grantedKeyword? ≠ some (.toxic n) := by
  cases c <;> simp [CounterKind.grantedKeyword?]

end CounterKind

namespace Game

private theorem toxicValues_replicate_nonToxic (cnt : Nat) (kw : KeywordAbility)
    (hne : ∀ n, kw ≠ .toxic n) :
    KeywordAbility.toxicValues (Array.replicate cnt kw) = #[] := by
  apply Array.ext'
  rw [toxicValues_eq_toList_filterMap, Array.toList_replicate]
  induction cnt with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.filterMap_cons]
    cases kw with
    | toxic n => exact absurd rfl (hne n)
    | _ => exact ih

/-- CR 122.1b: Keyword counters on an object never contribute any Toxic keyword ability. -/
theorem keywordCounterAbilities_toxicValues_empty (o : GameObject) :
    KeywordAbility.toxicValues (keywordCounterAbilities o) = #[] := by
  unfold keywordCounterAbilities
  split
  · rfl
  · rw [← Array.foldl_toList]
    have hnoTox : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ n, p.2 ≠ KeywordAbility.toxic n := by
      intro p hp n heq
      have hfm : p ∈ CounterKind.all.filterMap (fun k => k.grantedKeyword?.map (k, ·)) := by
        simpa [CounterKind.keywordCounters] using hp
      rcases List.mem_filterMap.mp hfm with ⟨k, _, hkv⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hkv
      | some kw =>
        simp [hgk] at hkv
        have h2 : kw = p.2 := congrArg Prod.snd hkv
        exact CounterKind.grantedKeyword?_ne_toxic k n (hgk.trans (congrArg some (h2.trans heq)))
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ n, p.2 ≠ KeywordAbility.toxic n) →
        KeywordAbility.toxicValues acc = #[] →
        KeywordAbility.toxicValues
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoTox rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.toxicValues_merge, hacc, Array.empty_append]
        have hkw : ∀ n, kw ≠ .toxic n := hall (k, kw) List.mem_cons_self
        split
        · exact toxicValues_replicate_nonToxic _ kw hkw
        · exact toxicValues_replicate_nonToxic 1 kw hkw
      · exact hacc

/-- CR 122.1b: `keywordCounterAbilities o` always has `hasToxic = false`, `toxicTotal = 0`, and
`toxicCount = 0`. -/
theorem keywordCounterAbilities_no_toxic (o : GameObject) :
    KeywordAbility.hasToxic (keywordCounterAbilities o) = false ∧
    KeywordAbility.toxicTotal (keywordCounterAbilities o) = 0 ∧
    KeywordAbility.toxicCount (keywordCounterAbilities o) = 0 := by
  have hempty := keywordCounterAbilities_toxicValues_empty o
  have htot : KeywordAbility.toxicTotal (keywordCounterAbilities o) = 0 := by
    rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, hempty]; rfl
  have hcnt : KeywordAbility.toxicCount (keywordCounterAbilities o) = 0 := by
    rw [KeywordAbility.toxicCount_eq_toxicValues_size, hempty]; rfl
  refine ⟨?_, htot, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.toxicCount_pos_iff _).mpr h
  omega

/-! ### 4. CR 101.2 / 113.6 / 113.7a / 305.7 / 608.2h / 613.1a,c,f / 702.164a–b / 708.2a — Zone Scope, LKI, Layer 6 & Snapshot Consistency -/

/-- CR 113.6 / 702.164a: Toxic follows the CR 113.6 battlefield-only default—`keywordFunctionsInZone`
returns `true` for `.toxic n` if and only if `zk = .battlefield` (consulted by
`extractNonBattlefieldSelfL6` for off-battlefield `Max speed —` self-grants under CR 702.178b /
113.6c). -/
theorem keywordFunctionsInZone_toxic (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.toxic n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.164a: `expandedKeywordTriggers` emits zero triggered abilities for any number of
identical `.toxic n` instances. -/
theorem expandedKeywordTriggers_toxic_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.toxic n)) = #[] :=
  expandedKeywordTriggers_replicate_empty (.toxic n) rfl k

/-- CR 702.164a–b: `expandedKeywordTriggers` emits zero triggered abilities for any array of
Toxic instances `ns.map KeywordAbility.toxic`. -/
theorem expandedKeywordTriggers_toxic_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map KeywordAbility.toxic) = #[] := by
  unfold expandedKeywordTriggers
  rw [← Array.foldl_toList, Array.toList_map]
  suffices ∀ (xs : List Nat),
      (xs.map KeywordAbility.toxic).foldl (fun acc k =>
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
        | _ => acc) (#[] : Array TriggeredAbility) = #[] by
    exact this ns.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons n rest ih => exact ih

/-- `resolveProtectionKeywords` preserves the exact `toxicValues` of `ks` (only resolving
source-bound `.protection` and `.hexproof` variants). -/
theorem resolveProtectionKeywords_toxicValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.toxicValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.toxicValues ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.toxicValues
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
        KeywordAbility.toxicValues acc ++ (xs.filterMap toxicVal?).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.toxicValues #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← toxicValues_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.toxicValues
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.toxicValues a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [toxicValues_push]
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [toxicValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [toxicValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [toxicValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [toxicValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [toxicValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [toxicValues_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [toxicValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [toxicValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [toxicValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [toxicValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [toxicValues_push]; rfl)
    · cases k with
      | toxic n =>
        rw [toxicValues_push]
        apply Array.ext'
        simp [toxicVal?]
      | _ =>
        rw [toxicValues_push]
        rfl

/-- `resolveProtectionKeywords` preserves `KeywordAbility.toxicTotal`, `toxicCount`, and
`hasToxic`. -/
theorem resolveProtectionKeywords_toxic_summary (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.toxicTotal (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.toxicTotal ks ∧
    KeywordAbility.toxicCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.toxicCount ks ∧
    KeywordAbility.hasToxic (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasToxic ks := by
  have hv := resolveProtectionKeywords_toxicValues src ks dropUnchosen cmdId?
  have htot : KeywordAbility.toxicTotal (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.toxicTotal ks := by
    rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, KeywordAbility.toxicTotal_eq_toxicValues_sum, hv]
  have hcnt : KeywordAbility.toxicCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.toxicCount ks := by
    rw [KeywordAbility.toxicCount_eq_toxicValues_size, KeywordAbility.toxicCount_eq_toxicValues_size, hv]
  refine ⟨htot, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.toxicCount_pos_iff, ← KeywordAbility.toxicCount_pos_iff, hcnt]

/-- CR 113.7a / 702.164a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`toxicValues` and `toxicTotal` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_toxic (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.toxicValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicValues o.printed.keywords ∧
    KeywordAbility.toxicTotal (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicTotal o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact ⟨resolveProtectionKeywords_toxicValues o o.printed.keywords false,
    (resolveProtectionKeywords_toxic_summary o o.printed.keywords false).1⟩

/-- CR 708.2a / 122.1b / 702.164a–b: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Toxic (`toxicValues = #[]`, `toxicTotal = 0`, `toxicCount = 0`, `hasToxic = false`). -/
theorem baseKeywordsWithCounters_faceDown_no_toxic (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.toxicValues (g.baseKeywordsWithCounters o) = #[] ∧
    KeywordAbility.toxicTotal (g.baseKeywordsWithCounters o) = 0 ∧
    KeywordAbility.toxicCount (g.baseKeywordsWithCounters o) = 0 ∧
    KeywordAbility.hasToxic (g.baseKeywordsWithCounters o) = false := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  have hno := keywordCounterAbilities_no_toxic o
  exact ⟨keywordCounterAbilities_toxicValues_empty o, hno.2.1, hno.2.2, hno.1⟩

/-- CR 613.1a,c / 122.1b / 702.164a–b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `toxicValues`, `toxicTotal`, `toxicCount`, and `hasToxic` of
`(g.baseCard o).keywords` regardless of Layer-3 text changes or keyword counters. -/
theorem baseKeywordsWithCounters_faceUp_toxic (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.toxicValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicValues (g.baseCard o).keywords ∧
    KeywordAbility.toxicTotal (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicTotal (g.baseCard o).keywords ∧
    KeywordAbility.toxicCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicCount (g.baseCard o).keywords ∧
    KeywordAbility.hasToxic (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasToxic (g.baseCard o).keywords := by
  have hvals : KeywordAbility.toxicValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicValues (g.baseCard o).keywords := by
    unfold baseKeywordsWithCounters
    simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
    rw [KeywordAbility.toxicValues_merge, resolveProtectionKeywords_toxicValues,
      keywordCounterAbilities_toxicValues_empty, Array.append_empty]
    split
    · rfl
    · exact KeywordAbility.toxicValues_applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords
  have htot : KeywordAbility.toxicTotal (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicTotal (g.baseCard o).keywords := by
    rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, KeywordAbility.toxicTotal_eq_toxicValues_sum,
      hvals]
  have hcnt : KeywordAbility.toxicCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.toxicCount (g.baseCard o).keywords := by
    rw [KeywordAbility.toxicCount_eq_toxicValues_size, KeywordAbility.toxicCount_eq_toxicValues_size,
      hvals]
  refine ⟨hvals, htot, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.toxicCount_pos_iff, ← KeywordAbility.toxicCount_pos_iff, hcnt]

/-- CR 113.7a / 702.164a–b: On an LKI snapshot, `Game.toxicValues` evaluates directly to
`KeywordAbility.toxicValues o.printed.keywords`. -/
theorem toxicValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.toxicValues o = KeywordAbility.toxicValues o.printed.keywords := by
  unfold toxicValues currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_toxicValues o o.printed.keywords false

/-- CR 113.7a / 702.164a–b: On an LKI snapshot, `Game.toxicTotal`, `Game.toxicCount`, and
`Game.hasToxic` evaluate directly to `o.printed.keywords`. -/
theorem toxic_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.toxicTotal o = KeywordAbility.toxicTotal o.printed.keywords ∧
    g.toxicCount o = KeywordAbility.toxicCount o.printed.keywords ∧
    g.hasToxic o = KeywordAbility.hasToxic o.printed.keywords := by
  have hv := toxicValues_lkiSnapshot g o hlki
  have htot : g.toxicTotal o = KeywordAbility.toxicTotal o.printed.keywords := by
    unfold toxicTotal
    rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, KeywordAbility.toxicTotal_eq_toxicValues_sum]
    exact congrArg (fun a => a.toList.sum) hv
  have hcnt : g.toxicCount o = KeywordAbility.toxicCount o.printed.keywords := by
    unfold toxicCount
    rw [KeywordAbility.toxicCount_eq_toxicValues_size, KeywordAbility.toxicCount_eq_toxicValues_size]
    exact congrArg Array.size hv
  refine ⟨htot, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasToxic
  rw [← KeywordAbility.toxicCount_pos_iff, ← KeywordAbility.toxicCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 113.7a / 608.2h / 702.164b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` yields `KeywordAbility.toxicTotal eo.keywords` whenever
`eo.toxic = KeywordAbility.toxicTotal eo.keywords` (as for every `Game.snapshot`), and
synthesizes `eo.toxic` when `eo.keywords` carries zero total toxic value and `eo.toxic > 0`. -/
theorem toxicTotal_lkiEventObjectAsGameObject (g : Game) (eo : EventObject)
    (prepared : Option Bool := none) :
    g.toxicTotal (lkiEventObjectAsGameObject eo prepared) =
      if eo.toxic > 0 && KeywordAbility.toxicTotal eo.keywords == 0 then eo.toxic
      else KeywordAbility.toxicTotal eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  rw [(toxic_lkiSnapshot g _ hlki).1]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hch : ∀ ks, KeywordAbility.toxicTotal (KeywordAbility.merge ks #[Keyword.changeling]) =
      KeywordAbility.toxicTotal ks := fun ks => by
    rw [KeywordAbility.toxicTotal_merge]
    rfl
  split
  · rw [hch]
    by_cases hc : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = true
    · simp only [hc, ↓reduceIte, toxicTotal_push, hch]
      have hz : KeywordAbility.toxicTotal eo.keywords = 0 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2
      rw [hz, Nat.zero_add]
    · have hcf : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, hch]
  · by_cases hc : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = true
    · simp only [hc, ↓reduceIte, toxicTotal_push]
      have hz : KeywordAbility.toxicTotal eo.keywords = 0 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2
      rw [hz, Nat.zero_add]
    · have hcf : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]

/-- CR 113.7a / 702.164a–b: When an `EventObject` `eo` has consistent `eo.toxic = toxicTotal eo.keywords`,
`lkiEventObjectAsGameObject eo` preserves `toxicTotal`, `toxicValues`, `toxicCount`, and `hasToxic`
identically. -/
theorem toxic_lkiEventObjectAsGameObject_of_consistent (g : Game) (eo : EventObject)
    (hcons : eo.toxic = KeywordAbility.toxicTotal eo.keywords)
    (prepared : Option Bool := none) :
    g.toxicValues (lkiEventObjectAsGameObject eo prepared) = KeywordAbility.toxicValues eo.keywords ∧
    g.toxicTotal (lkiEventObjectAsGameObject eo prepared) = KeywordAbility.toxicTotal eo.keywords ∧
    g.toxicCount (lkiEventObjectAsGameObject eo prepared) = KeywordAbility.toxicCount eo.keywords ∧
    g.hasToxic (lkiEventObjectAsGameObject eo prepared) = KeywordAbility.hasToxic eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo prepared).isLkiSnapshot = true := rfl
  have hcond : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = false := by
    rw [hcons]
    cases KeywordAbility.toxicTotal eo.keywords with
    | zero => rfl
    | succ m => simp
  have hvals : g.toxicValues (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.toxicValues eo.keywords := by
    rw [toxicValues_lkiSnapshot g _ hlki]
    unfold lkiEventObjectAsGameObject
    dsimp only
    have hch : KeywordAbility.toxicValues (KeywordAbility.merge eo.keywords #[Keyword.changeling]) =
        KeywordAbility.toxicValues eo.keywords := by
      rw [KeywordAbility.toxicValues_merge]
      exact Array.append_empty
    have hchTot : KeywordAbility.toxicTotal (KeywordAbility.merge eo.keywords #[Keyword.changeling]) =
        KeywordAbility.toxicTotal eo.keywords := by
      rw [KeywordAbility.toxicTotal_merge]; rfl
    split
    · rw [hchTot, hcond]
      exact hch
    · rw [hcond]
      rfl
  have htot : g.toxicTotal (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.toxicTotal eo.keywords := by
    unfold toxicTotal
    rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, KeywordAbility.toxicTotal_eq_toxicValues_sum]
    exact congrArg (fun a => a.toList.sum) hvals
  have hcnt : g.toxicCount (lkiEventObjectAsGameObject eo prepared) =
      KeywordAbility.toxicCount eo.keywords := by
    unfold toxicCount
    rw [KeywordAbility.toxicCount_eq_toxicValues_size, KeywordAbility.toxicCount_eq_toxicValues_size]
    exact congrArg Array.size hvals
  refine ⟨hvals, htot, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasToxic
  rw [← KeywordAbility.toxicCount_pos_iff, ← KeywordAbility.toxicCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed Toxic (`toxicValues = #[]`,
`toxicTotal = 0`, `toxicCount = 0`, `hasToxic = false`). -/
theorem mkLayer6InitState_masked_no_toxic (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.toxicValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.toxicTotal
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    KeywordAbility.toxicCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    KeywordAbility.hasToxic
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
  unfold mkLayer6InitState
  simp only [↓reduceIte]
  split <;> simp [KeywordAbility.toxicValues, KeywordAbility.toxicTotal,
    KeywordAbility.toxicCount, KeywordAbility.hasToxic]

/-- CR 613.1a,c,f / 702.164a–b: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `toxicValues`, `toxicTotal`, `toxicCount`, and `hasToxic` of `bc.keywords`
whenever tracking keywords, regardless of Layer-3 text changes `oTcs`. -/
theorem mkLayer6InitState_faceUp_toxic (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.toxicValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.toxicValues bc.keywords ∧
    KeywordAbility.toxicTotal
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.toxicTotal bc.keywords ∧
    KeywordAbility.toxicCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.toxicCount bc.keywords ∧
    KeywordAbility.hasToxic
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasToxic bc.keywords := by
  have hvals : KeywordAbility.toxicValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.toxicValues bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_toxicValues]
    split
    · rfl
    · exact KeywordAbility.toxicValues_applyTextChanges oTcs bc.keywords
  have htot : KeywordAbility.toxicTotal
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.toxicTotal bc.keywords := by
    rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, KeywordAbility.toxicTotal_eq_toxicValues_sum,
      hvals]
  have hcnt : KeywordAbility.toxicCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.toxicCount bc.keywords := by
    rw [KeywordAbility.toxicCount_eq_toxicValues_size, KeywordAbility.toxicCount_eq_toxicValues_size,
      hvals]
  refine ⟨hvals, htot, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.toxicCount_pos_iff, ← KeywordAbility.toxicCount_pos_iff, hcnt]

/-- CR 613.1f / 702.164a–b: `"loses all abilities"` (`AbilityRemoval.all`) strips all Toxic
instances (`toxicValues = #[]`, `toxicTotal = 0`, `toxicCount = 0`, `hasToxic = false`). -/
theorem applyLayer6Removal_all_no_toxic (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.toxicValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.toxicTotal (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    KeywordAbility.toxicCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    KeywordAbility.hasToxic (applyLayer6Removal trackKw isOnBf .all st).kw = false := by
  simp [applyLayer6Removal, KeywordAbility.toxicValues, KeywordAbility.toxicTotal,
    KeywordAbility.toxicCount, KeywordAbility.hasToxic]

/-- CR 613.1f / 702.164a–b: `"loses indestructible"` leaves Toxic completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_toxic (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.toxicValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.toxicValues st.kw ∧
    KeywordAbility.toxicTotal
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.toxicTotal st.kw := by
  have hv : KeywordAbility.toxicValues
      (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.toxicValues st.kw := by
    unfold applyLayer6Removal
    dsimp only
    split
    · exact filter_toxicValues_of_keeps_toxic st.kw _ (fun _ => rfl)
    · rfl
  refine ⟨hv, ?_⟩
  rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, KeywordAbility.toxicTotal_eq_toxicValues_sum, hv]

/-- CR 613.1f / 702.164a–b: `"loses [keywords]"` leaves Toxic completely untouched whenever `ks`
contains no Toxic keyword (e.g., losing flying, infect, or indestructible). -/
theorem applyLayer6Removal_loseKeywords_preserves_toxic (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasToxic ks = false) :
    KeywordAbility.toxicValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.toxicValues st.kw ∧
    KeywordAbility.toxicTotal
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.toxicTotal st.kw := by
  have hv : KeywordAbility.toxicValues
      (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.toxicValues st.kw := by
    unfold applyLayer6Removal
    dsimp only
    split
    · apply filter_toxicValues_of_keeps_toxic
      intro n
      have hnotTox : ∀ r ∈ ks, ∀ m, r ≠ KeywordAbility.toxic m := by
        intro r hr m heq
        subst heq
        have hhas : KeywordAbility.hasToxic ks = true :=
          (KeywordAbility.hasToxic_iff_exists_mem ks).mpr ⟨m, hr⟩
        rw [hhas] at hno
        exact Bool.noConfusion hno
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro h
      rw [← Array.any_toList, List.any_eq_true] at h
      rcases h with ⟨r, hr, hmatch⟩
      have hrMem : r ∈ ks := Array.mem_toList_iff.mp hr
      cases r with
      | toxic m =>
        exact hnotTox (.toxic m) hrMem m rfl
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | protection pq =>
        cases pq <;> exact Bool.noConfusion hmatch
      | _ =>
        exact Bool.noConfusion hmatch
    · rfl
  refine ⟨hv, ?_⟩
  rw [KeywordAbility.toxicTotal_eq_toxicValues_sum, KeywordAbility.toxicTotal_eq_toxicValues_sum, hv]

/-- CR 613.1f / 702.164a–b: `"loses [keywords]"` with `.toxic n ∈ ks` and `trackKw = true`
removes every `.toxic n` instance from `st.kw`. -/
theorem applyLayer6Removal_loseKeywords_removes_toxic_n (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) (n : Nat)
    (hmem : KeywordAbility.toxic n ∈ ks) :
    KeywordAbility.toxic n ∉ (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw := by
  unfold applyLayer6Removal
  dsimp only
  simp only [↓reduceIte]
  intro h
  rw [Array.mem_filter] at h
  rcases h with ⟨_, hkeep⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff] at hkeep
  apply hkeep
  rw [← Array.any_toList, List.any_eq_true]
  exact ⟨.toxic n, Array.mem_toList_iff.mpr hmem, (toxic_beq_keyword_iff n (.toxic n)).mpr rfl⟩

/-- CR 613.1f / 702.164b: Layer-6 ability removals never increase `toxicTotal` or `toxicCount`. -/
theorem applyLayer6Removal_toxic_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.toxicTotal (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.toxicTotal st.kw ∧
    KeywordAbility.toxicCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.toxicCount st.kw := by
  cases rem with
  | none => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | all => simp [applyLayer6Removal, KeywordAbility.toxicTotal, KeywordAbility.toxicCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact ⟨array_filter_toxicTotal_le st.kw _, array_filter_toxicCount_le st.kw _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact ⟨array_filter_toxicTotal_le st.kw _, array_filter_toxicCount_le st.kw _⟩
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- CR 613.1f / 702.164a: Any Layer-6 entry whose `addKw` contains Toxic grants Toxic to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasToxic_of_addToxic (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasToxic e.addKw = true) :
    KeywordAbility.hasToxic (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasToxic_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.164b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` appends `e.addKw`'s `toxicValues` cumulatively onto `cur.kw` and sums their
`toxicTotal` and `toxicCount` additively (e.g., granting `toxic 1` to a creature with `toxic 2`
yields total toxic value `3`). -/
theorem applyLayer6Entry_toxic_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.toxicValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.toxicValues cur.kw ++ KeywordAbility.toxicValues e.addKw ∧
    KeywordAbility.toxicTotal (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.toxicTotal cur.kw + KeywordAbility.toxicTotal e.addKw ∧
    KeywordAbility.toxicCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.toxicCount cur.kw + KeywordAbility.toxicCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.toxicValues_merge cur.kw e.addKw,
      KeywordAbility.toxicTotal_merge cur.kw e.addKw,
      KeywordAbility.toxicCount_merge cur.kw e.addKw⟩

/-- CR 101.2 / 613.1f / 702.164b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases `toxicTotal` or `toxicCount`. -/
theorem finalizeLayer6State_toxic_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.toxicTotal
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.toxicTotal st.kw ∧
    KeywordAbility.toxicCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.toxicCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.toxicTotal st'.kw ≤ KeywordAbility.toxicTotal st.kw ∧
      KeywordAbility.toxicCount st'.kw ≤ KeywordAbility.toxicCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · exact applyLayer6Removal_toxic_le true true _ st
    · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 613.1f / 702.164a–b: `evalLayer6Fast` and `evalLayer6` agree on `toxicValues`,
`toxicTotal`, `toxicCount`, and `hasToxic`. -/
theorem evalLayer6Fast_toxic_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.toxicValues (g.evalLayer6Fast o).kw =
      KeywordAbility.toxicValues (g.evalLayer6 o).kw ∧
    KeywordAbility.toxicTotal (g.evalLayer6Fast o).kw =
      KeywordAbility.toxicTotal (g.evalLayer6 o).kw ∧
    KeywordAbility.toxicCount (g.evalLayer6Fast o).kw =
      KeywordAbility.toxicCount (g.evalLayer6 o).kw ∧
    KeywordAbility.hasToxic (g.evalLayer6Fast o).kw =
      KeywordAbility.hasToxic (g.evalLayer6 o).kw := by
  have hkw := g.evalLayer6Fast_kw o
  exact ⟨congrArg KeywordAbility.toxicValues hkw,
    congrArg KeywordAbility.toxicTotal hkw,
    congrArg KeywordAbility.toxicCount hkw,
    congrArg KeywordAbility.hasToxic hkw⟩

/-- CR 613.1f / 702.164b: `(g.snapshot o).toxic` equals the exact Layer-6
`KeywordAbility.toxicTotal (g.evalLayer6Fast o).kw`. -/
theorem snapshot_toxic_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    (g.snapshot o).toxic = KeywordAbility.toxicTotal (g.evalLayer6Fast o).kw := rfl

/-- CR 613.1f / 702.164b: `(g.snapshot o).toxic` agrees with full Layer-6 evaluation
`g.evalLayer6 o`. -/
theorem snapshot_toxic_eq_evalLayer6 (g : Game) (o : GameObject) :
    (g.snapshot o).toxic = KeywordAbility.toxicTotal (g.evalLayer6 o).kw :=
  (evalLayer6Fast_toxic_eq_evalLayer6 g o).2.1

/-- CR 613.1f / 702.164b: `(g.snapshot o).toxic` equals
`KeywordAbility.toxicTotal (g.snapshot o).keywords`. -/
theorem snapshot_toxic_eq_snapshot_keywords_toxicTotal (g : Game) (o : GameObject) :
    (g.snapshot o).toxic = KeywordAbility.toxicTotal (g.snapshot o).keywords := rfl

/-- CR 613.1f / 702.164a–b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on `toxicValues`, `toxicTotal`, `toxicCount`, and `hasToxic`. -/
theorem snapshot_toxic_keywords_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.toxicValues (g.snapshot o).keywords =
      KeywordAbility.toxicValues (g.evalLayer6 o).kw ∧
    KeywordAbility.toxicTotal (g.snapshot o).keywords =
      KeywordAbility.toxicTotal (g.evalLayer6 o).kw ∧
    KeywordAbility.toxicCount (g.snapshot o).keywords =
      KeywordAbility.toxicCount (g.evalLayer6 o).kw ∧
    KeywordAbility.hasToxic (g.snapshot o).keywords =
      KeywordAbility.hasToxic (g.evalLayer6 o).kw :=
  evalLayer6Fast_toxic_eq_evalLayer6 g o

/-- CR 113.7a / 608.2h / 613.1f / 702.164a–b: Round-tripping any object `o` through `Game.snapshot` and
`lkiEventObjectAsGameObject` yields the exact Layer-6 `toxicValues`, `toxicTotal`, `toxicCount`,
and `hasToxic` from `g.evalLayer6 o`. -/
theorem toxic_lkiEventObjectAsGameObject_snapshot (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    g.toxicValues (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.toxicValues (g.evalLayer6 o).kw ∧
    g.toxicTotal (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.toxicTotal (g.evalLayer6 o).kw ∧
    g.toxicCount (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.toxicCount (g.evalLayer6 o).kw ∧
    g.hasToxic (lkiEventObjectAsGameObject (g.snapshot o) prepared) =
      KeywordAbility.hasToxic (g.evalLayer6 o).kw := by
  have hcons := toxic_lkiEventObjectAsGameObject_of_consistent g (g.snapshot o)
    (snapshot_toxic_eq_snapshot_keywords_toxicTotal g o) prepared
  have hsnap := snapshot_toxic_keywords_eq_evalLayer6 g o
  exact ⟨hcons.1.trans hsnap.1,
    hcons.2.1.trans hsnap.2.1,
    hcons.2.2.1.trans hsnap.2.2.1,
    hcons.2.2.2.trans hsnap.2.2.2⟩

end Game

namespace EventObject

/-- CR 113.7a / 608.2h / 702.164b: Synthesizing a `CardDef` from an `EventObject` with
`eo.printed = none` via `EventObject.toCardDef` yields `KeywordAbility.toxicTotal eo.keywords` when
`eo.toxic` is consistent with `eo.keywords`, and synthesizes `eo.toxic` when `eo.toxic > 0` and
`eo.keywords` carries zero total toxic value. -/
theorem toCardDef_toxic_of_printed_none (eo : EventObject)
    (hnone : eo.printed = none) :
    eo.toCardDef.toxic =
      if eo.toxic > 0 && KeywordAbility.toxicTotal eo.keywords == 0 then eo.toxic
      else KeywordAbility.toxicTotal eo.keywords := by
  unfold CardDef.toxic EventObject.toCardDef
  simp only [hnone]
  have hch : ∀ ks, KeywordAbility.toxicTotal (KeywordAbility.merge ks #[Keyword.changeling]) =
      KeywordAbility.toxicTotal ks := fun ks => by
    rw [KeywordAbility.toxicTotal_merge]; rfl
  split
  · rw [hch]
    by_cases hc : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = true
    · simp only [hc, ↓reduceIte, toxicTotal_push, hch]
      have hz : KeywordAbility.toxicTotal eo.keywords = 0 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2
      rw [hz, Nat.zero_add]
    · have hcf : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, hch]
  · by_cases hc : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = true
    · simp only [hc, ↓reduceIte, toxicTotal_push]
      have hz : KeywordAbility.toxicTotal eo.keywords = 0 :=
        beq_iff_eq.mp (Bool.and_eq_true_iff.mp hc).2
      rw [hz, Nat.zero_add]
    · have hcf : (decide (eo.toxic > 0) && KeywordAbility.toxicTotal eo.keywords == 0) = false :=
        Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]

end EventObject

namespace EvalExpr

/-- CR 702.164a / 702.1d: For any non-LKI live object `o`, `viewHasKeywordWith` with
`hasKwExtra? = none` evaluates `ObjectPred.hasKeyword (.param .toxic)` (e.g. Corrupted `"creatures
you control with toxic have lifelink"`) to `KeywordAbility.hasToxic` over `ops.kwOf?` (or
`st.baseKeywordsWithCounters o`). -/
theorem viewHasKeywordWith_live_toxic (ops : CharacteristicOps)
    (hnoExtra : ops.hasKwExtra? = none) (st : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) :
    viewHasKeywordWith ops st (.live o) (.param .toxic) =
      KeywordAbility.hasToxic (match ops.kwOf? with
        | some f => f st o
        | none => st.baseKeywordsWithCounters o) := by
  unfold viewHasKeywordWith
  simp only [hlki, Bool.false_eq_true, ↓reduceIte, KeywordAbility.hasTag_toxic_eq_hasToxic, hnoExtra]
  cases KeywordAbility.hasToxic (match ops.kwOf? with
    | some f => f st o
    | none => st.baseKeywordsWithCounters o) <;> rfl

/-- CR 702.164a / 702.1d / 113.7a: For any live LKI-snapshot `GameObject` (`o.isLkiSnapshot = true`),
`viewHasKeywordWith` evaluates `.param .toxic` identically to
`KeywordAbility.hasToxic o.printed.keywords`. -/
theorem viewHasKeywordWith_live_lki_toxic (ops : CharacteristicOps) (st : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    viewHasKeywordWith ops st (.live o) (.param .toxic) =
      KeywordAbility.hasToxic o.printed.keywords := by
  unfold viewHasKeywordWith Game.staticLkiHasKeyword
  simp only [hlki, ↓reduceIte, KeywordAbility.hasTag_toxic_eq_hasToxic]
  cases KeywordAbility.hasToxic o.printed.keywords <;> rfl

/-- CR 702.164a / 702.1d / 113.7a: For any LKI `EventObject` `eo`, `viewHasKeywordWith`
evaluates `.param .toxic` to `KeywordAbility.hasToxic eo.keywords || decide (eo.toxic > 0)`. -/
theorem viewHasKeywordWith_lki_toxic (ops : CharacteristicOps) (st : Game) (eo : EventObject) :
    viewHasKeywordWith ops st (.lki eo) (.param .toxic) =
      (KeywordAbility.hasToxic eo.keywords || decide (eo.toxic > 0)) := by
  unfold viewHasKeywordWith
  simp only [KeywordAbility.hasTag_toxic_eq_hasToxic]
  cases KeywordAbility.hasToxic eo.keywords <;> rfl

/-- CR 702.164a / 702.1d / 113.7a: On any real `Game.snapshot` LKI view, `viewHasKeywordWith`
evaluates `.param .toxic` identically to `KeywordAbility.hasToxic (st.evalLayer6 o).kw`. -/
theorem viewHasKeywordWith_lki_snapshot_toxic (ops : CharacteristicOps) (st : Game) (o : GameObject) :
    viewHasKeywordWith ops st (.lki (st.snapshot o)) (.param .toxic) =
      KeywordAbility.hasToxic (st.evalLayer6 o).kw := by
  rw [viewHasKeywordWith_lki_toxic, (Game.snapshot_toxic_keywords_eq_evalLayer6 st o).2.2.2,
    Game.snapshot_toxic_eq_evalLayer6]
  cases h : KeywordAbility.hasToxic (st.evalLayer6 o).kw with
  | true => rfl
  | false =>
    cases htot : KeywordAbility.toxicTotal (st.evalLayer6 o).kw with
    | zero => rfl
    | succ m =>
      have hpos : 0 < KeywordAbility.toxicTotal (st.evalLayer6 o).kw := by omega
      have htrue := KeywordAbility.hasToxic_of_toxicTotal_pos (st.evalLayer6 o).kw hpos
      rw [h] at htrue
      exact Bool.noConfusion htrue

end EvalExpr

end Mtg.Engine
