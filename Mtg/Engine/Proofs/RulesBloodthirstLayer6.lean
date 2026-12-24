import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Game.State.Changes
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6

/-!
# CR 702.54 Bloodthirst AST, Cumulativity, Layer-6, Opponent-Damage & Replacement-Commutation Proofs (`Mtg.Engine.Proofs.RulesBloodthirstLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.54 (Bloodthirst)** (subrules **CR 702.54a–c** on the 6 November 2026
Comprehensive Rules, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and
`Mtg.Engine.CardPrint`):

- **CR 702.54a–b / CR 113.6 / CR 113.6h / CR 400.7a–b / CR 612.2 / CR 613.1c / CR 614.12** (AST
  for both fixed `Bloodthirst N` via `CountedKeyword.bloodthirst` / `Keyword.bloodthirst n` and
  dynamic `Bloodthirst X` via `MechanicKeyword.bloodthirstX` / `Keyword.bloodthirstX`, canonical
  Oracle names `"bloodthirst"` and `"bloodthirst X"`, `CountedKeyword.ofOracle?`,
  `MechanicKeyword.ofName?`, `SimpleKeyword.ofName?`, `KeywordAbility.ofSimpleName?`, and
  `ParamKeywordTag.ofOracle?` across lowercase and title forms, `KeywordTag` matching and exact
  `hasTag` equivalence across BOTH variants (`hasTag ks (.param (.counted .bloodthirst)) =
  hasBloodthirst ks` and `hasTag ks (.simple (.mechanic .bloodthirstX)) = hasBloodthirstX ks`),
  `KeywordAbility.isStackTransferableEtbKeyword = true` for both variants per CR 400.7a–b, empty
  `KeywordAbility.expand` with zero triggered/activated/static/special-action/cost/spell expansions,
  and Layer-3 text-change invariance of `Keyword.bloodthirst n`, `Keyword.bloodthirstX`,
  `bloodthirstValues`, `bloodthirstXCount`, `hasBloodthirstX`, and `hasBloodthirst`)
- **CR 702.54c / CR 113.2c** (cumulative multiplicity across multiple `Bloodthirst N`,
  `Bloodthirst X`, and mixed instances: `isCumulative = true`, additive `KeywordAbility.add` /
  `merge` / `mergeAll` preservation for `bloodthirstValues`, `bloodthirstXCount`, and
  `hasBloodthirst`)
- **CR 122.1b** (absence of bloodthirst keyword counters:
  `CounterKind.grantedKeyword?_ne_bloodthirstN`, `CounterKind.grantedKeyword?_ne_bloodthirstX`,
  `keywordCounterAbilities_bloodthirstValues_empty`,
  `keywordCounterAbilities_bloodthirstXCount_zero`,
  `keywordCounterAbilities_hasBloodthirstX_false`, and
  `keywordCounterAbilities_hasBloodthirst_false`)
- **CR 101.2 / CR 113.2c / CR 113.6 / CR 113.6h / CR 113.7a / CR 305.7 / CR 613.1a,c,f /
  CR 614.12 / CR 702.54a–c / CR 702.178b / CR 708.2a** (CR 113.6 default battlefield zone scope
  in `keywordFunctionsInZone`—consulted by off-battlefield `Max speed` self-grants under
  CR 702.178b while ETB lookahead evaluates at entry per CR 113.6h / 614.12—zero expanded keyword
  triggers, `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots &
  `lkiEventObjectAsGameObject`, `mkLayer6InitState` face-down/stripped masking and face-up
  multiplicity preservation, `applyLayer6Removal` across `.all`, `.loseIndestructible`, and
  selective `.loseKeywords`, `applyLayer6Entry` cumulative addition, `finalizeLayer6State`
  CR 101.2 `cantHaveKeywords` bounds, `evalLayer6Fast` vs. `evalLayer6` agreement, and
  `Game.snapshot` consistency)
- **CR 702.54a–b / CR 102.2 / CR 102.3 / CR 119.2–3,8 / CR 120.3 / CR 120.8 / CR 702.90b /
  CR 800.4i / CR 810.9** (complete general `GameEvent.damageDealtToPlayersThisTurn` and
  `Game.opponentDamageDealtThisTurn` characterizations: empty/range-bound zero, exact single-event
  and append/push recurrences over arbitrary event logs and packet arrays, inclusion of combat and
  noncombat player damage including Infect damage, damage while life total can't change/can't lose
  life, opponent self-damage, and departed-opponent damage earlier in the turn, exclusion of
  self-damage, Two-Headed Giant teammate damage, permanent/planeswalker/battle damage, zero-amount
  packets, prevented damage, non-damage life loss, and prior-turn events, plus multi-opponent
  summation across FFA and Two-Headed Giant)
- **CR 616.1e / CR 616.1g / CR 122.1a / CR 704.5q** (CR 616.1e `.other` tiering of
  `.entersWithCountersSelf cur.id .plusOnePlusOne n` strictly after control 616.1b / copy 616.1c /
  back-face 616.1d, `classifyReplKind` and `replacementPairCommutes` commutation with enters-tapped,
  as-enters choices, Unleash, Amplify, extra-counter replacements, and other counter kinds,
  CR 616.1g additive/multiplicative counter-replacement commutation vs. non-commuting pause,
  `Status.withCounterBag` `+1/+1` counter materialization, and CR 704.5q pairwise `+1/+1` / `-1 / -1`
  counter annihilation).

Re-exported by `Mtg.Engine.Proofs.RulesBloodthirst`, which adds CR 702.54a–c / CR 903.4 canonical
Oracle rendering and empty Commander color identity, closed-form `bloodthirstCounterTotal`
arithmetic across fixed, dynamic, and mixed instances, `mkEtbStackKeywordBoard` CR 400.7a–b
stack-to-battlefield lookahead, exact `bloodthirstEtbReplacementSpec?` and
`collectEtbSelfCountersAndCopy` inclusion/absence contracts, `applyEtbCandidateTapAndCounters` and
`applyEtbCandidate` execution, CR 616.1g / CR 101.2 `replaceCountersPutChoice` counter-replacement
contracts (including *Solemnity*, *Hardened Scales*, and *Doubling Season*), Layer 7c–7d
`snapshotPT` / `power` / `toughness` boost and CR 704.5f `0/0` survival, and CR 514.2 cleanup
persistence.
-/

namespace Mtg.Engine

/-! ### Private `BEq` & Array Helpers for Bloodthirst -/

private theorem simpleKeyword_beq_bloodthirstX_iff (sk : SimpleKeyword) :
    (sk == SimpleKeyword.mechanic .bloodthirstX) = true ↔ sk = .mechanic .bloodthirstX :=
  simpleKeyword_beq_iff sk (.mechanic .bloodthirstX)

private theorem keyword_beq_bloodthirstX_iff (k : KeywordAbility) :
    (k == Keyword.bloodthirstX) = true ↔ k = Keyword.bloodthirstX :=
  keyword_beq_simple_iff k (.mechanic .bloodthirstX)

private theorem isBloodthirst_eq_or (k : KeywordAbility) :
    KeywordAbility.isBloodthirst k =
      ((match k with | .counted c _ => c == .bloodthirst | _ => false) ||
        (k == Keyword.bloodthirstX)) := by
  cases k with
  | counted c n => cases c <;> rfl
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest _ => rfl
    | _ => rfl
  | _ => rfl

private theorem list_any_isBloodthirst_eq_or (ks : List KeywordAbility) :
    ks.any KeywordAbility.isBloodthirst =
      (ks.any (fun k => match k with | .counted c _ => c == .bloodthirst | _ => false) ||
        ks.any (· == Keyword.bloodthirstX)) := by
  induction ks with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.any_cons, ih, isBloodthirst_eq_or k]
    cases (match k with | .counted c _ => c == CountedKeyword.bloodthirst | _ => false) <;>
      cases (k == Keyword.bloodthirstX) <;> simp

private theorem foldl_add_shift_bt {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

/-! ### 1. CR 702.54a–b — AST, Canonical Names, Parsing, Tag Matching, Expansion & Layer 3 -/

namespace CountedKeyword

/-- CR 702.54a: Canonical Oracle name of `CountedKeyword.bloodthirst`. -/
theorem bloodthirst_oracleName : CountedKeyword.bloodthirst.oracleName = "bloodthirst" := rfl

/-- CR 702.54a: `CountedKeyword.bloodthirst` belongs to `CountedKeyword.all`. -/
theorem bloodthirst_mem_all : CountedKeyword.bloodthirst ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .bloodthirst

/-- CR 702.54a: `CountedKeyword.ofOracle?` parses `"bloodthirst"` to `some .bloodthirst`. -/
theorem bloodthirst_ofOracle? : CountedKeyword.ofOracle? "bloodthirst" = some .bloodthirst := rfl

/-- CR 702.54c: Multiple instances of `Bloodthirst N` are cumulative (`isCumulative = true`). -/
theorem bloodthirst_isCumulative : CountedKeyword.bloodthirst.isCumulative = true := rfl

end CountedKeyword

namespace MechanicKeyword

/-- CR 702.54b: Canonical Oracle name of `MechanicKeyword.bloodthirstX`. -/
theorem bloodthirstX_oracleName : MechanicKeyword.bloodthirstX.oracleName = "bloodthirst X" := rfl

/-- CR 702.54b: `MechanicKeyword.bloodthirstX` belongs to `MechanicKeyword.all`. -/
theorem bloodthirstX_mem_all : MechanicKeyword.bloodthirstX ∈ MechanicKeyword.all :=
  MechanicKeyword.mem_all .bloodthirstX

/-- CR 702.54b: `MechanicKeyword.ofName?` parses lowercase `"bloodthirst x"` to `some .bloodthirstX`. -/
theorem bloodthirstX_ofName?_lower : MechanicKeyword.ofName? "bloodthirst x" = some .bloodthirstX := rfl

/-- CR 702.54b: `MechanicKeyword.ofName?` parses `"bloodthirst X"` to `some .bloodthirstX`. -/
theorem bloodthirstX_ofName?_upper : MechanicKeyword.ofName? "bloodthirst X" = some .bloodthirstX := rfl

/-- CR 702.54b–c: Multiple instances of `Bloodthirst X` are cumulative (`isCumulative = true`). -/
theorem bloodthirstX_isCumulative : MechanicKeyword.bloodthirstX.isCumulative = true := rfl

end MechanicKeyword

namespace SimpleKeyword

/-- CR 702.54b: Canonical Oracle name of `SimpleKeyword.mechanic .bloodthirstX`. -/
theorem bloodthirstX_oracleName :
    (SimpleKeyword.mechanic .bloodthirstX).oracleName = "bloodthirst X" := rfl

/-- CR 702.54b: `SimpleKeyword.mechanic .bloodthirstX` belongs to `SimpleKeyword.all`. -/
theorem bloodthirstX_mem_all : SimpleKeyword.mechanic .bloodthirstX ∈ SimpleKeyword.all :=
  SimpleKeyword.mem_all (.mechanic .bloodthirstX)

/-- CR 702.54b: `SimpleKeyword.ofName?` parses `"bloodthirst x"` to `some (.mechanic .bloodthirstX)`. -/
theorem bloodthirstX_ofName?_lower :
    SimpleKeyword.ofName? "bloodthirst x" = some (.mechanic .bloodthirstX) := by
  unfold SimpleKeyword.ofName?
  have htr : "bloodthirst x".trimAscii.copy = "bloodthirst x" :=
    trimAscii_copy_eq_self_of_ends_non_ws "bloodthirst x" (by decide) (by decide)
  have hlow : "bloodthirst x".map Char.toLower = "bloodthirst x" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.54b: `SimpleKeyword.ofName?` parses `"Bloodthirst X"` to `some (.mechanic .bloodthirstX)`. -/
theorem bloodthirstX_ofName?_title :
    SimpleKeyword.ofName? "Bloodthirst X" = some (.mechanic .bloodthirstX) := by
  unfold SimpleKeyword.ofName?
  have htr : "Bloodthirst X".trimAscii.copy = "Bloodthirst X" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Bloodthirst X" (by decide) (by decide)
  have hlow : "Bloodthirst X".map Char.toLower = "bloodthirst x" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.54b–c: `SimpleKeyword.mechanic .bloodthirstX` is cumulative. -/
theorem bloodthirstX_isCumulative :
    (SimpleKeyword.mechanic .bloodthirstX).isCumulative = true := rfl

end SimpleKeyword

namespace ParamKeywordTag

/-- CR 702.54a: Canonical Oracle name of `ParamKeywordTag.counted .bloodthirst`. -/
theorem counted_bloodthirst_oracleName :
    (ParamKeywordTag.counted .bloodthirst).oracleName = "bloodthirst" := rfl

/-- CR 702.54a: `ParamKeywordTag.ofOracle?` parses `"bloodthirst"`. -/
theorem counted_bloodthirst_ofOracle? :
    ParamKeywordTag.ofOracle? "bloodthirst" = some (.counted .bloodthirst) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "bloodthirst".trimAscii.copy = "bloodthirst" :=
    trimAscii_copy_eq_self_of_no_ws "bloodthirst" (by decide)
  have hlow : "bloodthirst".map Char.toLower = "bloodthirst" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.54a: `ParamKeywordTag.ofOracle?` parses capitalized `"Bloodthirst"`. -/
theorem counted_bloodthirst_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Bloodthirst" = some (.counted .bloodthirst) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Bloodthirst".trimAscii.copy = "Bloodthirst" :=
    trimAscii_copy_eq_self_of_no_ws "Bloodthirst" (by decide)
  have hlow : "Bloodthirst".map Char.toLower = "bloodthirst" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.54a: Layer-3 text changes leave `CountedKeyword.bloodthirst` unchanged. -/
theorem applyTextChanges_countedKeyword_bloodthirst (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.bloodthirst = CountedKeyword.bloodthirst := rfl

/-- CR 612.2 / 613.1c / 702.54a: Layer-3 text changes leave `Keyword.bloodthirst n` unchanged. -/
theorem applyTextChanges_bloodthirst (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (Keyword.bloodthirst n) = Keyword.bloodthirst n :=
  HasTextChange.applyTextChanges_counted .bloodthirst tcs n

/-- CR 612.2 / 613.1c / 702.54b: Layer-3 text changes leave `Keyword.bloodthirstX` unchanged. -/
theorem applyTextChanges_bloodthirstX (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs Keyword.bloodthirstX = Keyword.bloodthirstX :=
  HasTextChange.applyTextChanges_simple (.mechanic .bloodthirstX) tcs

end HasTextChange

namespace KeywordAbility

/-- CR 702.54b: `KeywordAbility.ofSimpleName?` parses `"bloodthirst x"` to `some Keyword.bloodthirstX`. -/
theorem ofSimpleName?_bloodthirstX_lower :
    KeywordAbility.ofSimpleName? "bloodthirst x" = some Keyword.bloodthirstX := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "bloodthirst x".trimAscii.copy = "bloodthirst x" :=
    trimAscii_copy_eq_self_of_ends_non_ws "bloodthirst x" (by decide) (by decide)
  have hlow : "bloodthirst x".map Char.toLower = "bloodthirst x" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.bloodthirstX_ofName?_lower]
  rfl

/-- CR 702.54b: `KeywordAbility.ofSimpleName?` parses `"Bloodthirst X"` to `some Keyword.bloodthirstX`. -/
theorem ofSimpleName?_bloodthirstX_title :
    KeywordAbility.ofSimpleName? "Bloodthirst X" = some Keyword.bloodthirstX := by
  unfold KeywordAbility.ofSimpleName?
  have htr : "Bloodthirst X".trimAscii.copy = "Bloodthirst X" :=
    trimAscii_copy_eq_self_of_ends_non_ws "Bloodthirst X" (by decide) (by decide)
  have hlow : "Bloodthirst X".map Char.toLower = "bloodthirst x" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  dsimp only
  rw [SimpleKeyword.bloodthirstX_ofName?_lower]
  rfl

/-- CR 702.54a: `isBloodthirst` holds on `Keyword.bloodthirst n`. -/
theorem isBloodthirst_bloodthirst (n : Nat) :
    KeywordAbility.isBloodthirst (Keyword.bloodthirst n) = true := rfl

/-- CR 702.54b: `isBloodthirst` holds on `Keyword.bloodthirstX`. -/
theorem isBloodthirst_bloodthirstX :
    KeywordAbility.isBloodthirst Keyword.bloodthirstX = true := rfl

/-- CR 702.54a–b: Exact characterization of `KeywordAbility.isBloodthirst`. -/
theorem isBloodthirst_iff (k : KeywordAbility) :
    KeywordAbility.isBloodthirst k = true ↔
      (∃ n, k = Keyword.bloodthirst n) ∨ k = Keyword.bloodthirstX := by
  rw [isBloodthirst_eq_or, Bool.or_eq_true, keyword_beq_bloodthirstX_iff]
  apply or_congr_left
  cases k with
  | counted ck n =>
    dsimp only
    rw [countedKeyword_beq_iff]
    exact ⟨fun h => ⟨n, by rw [h]; rfl⟩, fun ⟨_, h⟩ => by injection h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

/-- CR 400.7a–b / 702.54a: `Bloodthirst N` stack-spell grants transfer across stack-to-battlefield. -/
theorem isStackTransferableEtbKeyword_bloodthirst (n : Nat) :
    KeywordAbility.isStackTransferableEtbKeyword (Keyword.bloodthirst n) = true := rfl

/-- CR 400.7a–b / 702.54b: `Bloodthirst X` stack-spell grants transfer across stack-to-battlefield. -/
theorem isStackTransferableEtbKeyword_bloodthirstX :
    KeywordAbility.isStackTransferableEtbKeyword Keyword.bloodthirstX = true := rfl

/-- CR 702.54a: `bloodthirstValues` agrees definitionally with `countedValues .bloodthirst`. -/
theorem bloodthirstValues_eq_countedValues (ks : Array KeywordAbility) :
    KeywordAbility.bloodthirstValues ks = KeywordAbility.countedValues .bloodthirst ks := by
  unfold KeywordAbility.bloodthirstValues KeywordAbility.countedValues
  congr 1
  funext k
  cases k with
  | counted ck n =>
    cases ck <;> rfl
  | _ => rfl

/-- CR 702.54b: `bloodthirstXCount` equals `countSimple ks (.mechanic .bloodthirstX)`. -/
theorem bloodthirstXCount_eq_countSimple (ks : Array KeywordAbility) :
    KeywordAbility.bloodthirstXCount ks = KeywordAbility.countSimple ks (.mechanic .bloodthirstX) := rfl

/-- CR 702.54a–b: `hasBloodthirst ks` is true iff `ks` contains either some `Bloodthirst N` or
`Bloodthirst X`. -/
theorem hasBloodthirst_eq_or (ks : Array KeywordAbility) :
    KeywordAbility.hasBloodthirst ks =
      (KeywordAbility.hasCounted .bloodthirst ks || KeywordAbility.hasBloodthirstX ks) := by
  unfold KeywordAbility.hasBloodthirst KeywordAbility.hasCounted KeywordAbility.hasBloodthirstX
  rw [KeywordAbility.hasSimple_eq_any_list]
  rw [← Array.any_toList, ← Array.any_toList]
  exact list_any_isBloodthirst_eq_or ks.toList

/-- CR 702.54a–b: Membership characterization of `KeywordAbility.hasBloodthirst`. -/
theorem hasBloodthirst_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasBloodthirst ks = true ↔
      (∃ n, Keyword.bloodthirst n ∈ ks) ∨ Keyword.bloodthirstX ∈ ks := by
  rw [hasBloodthirst_eq_or, Bool.or_eq_true]
  unfold KeywordAbility.hasBloodthirstX
  rw [KeywordAbility.hasCounted_iff_exists_mem .bloodthirst ks,
    KeywordAbility.hasSimple_iff_mem (.mechanic .bloodthirstX) ks]
  rfl

/-- CR 702.54a: `Keyword.bloodthirst n` never matches any `.simple sk` keyword tag. -/
theorem matchesTag_bloodthirst_simple_false (n : Nat) (sk : SimpleKeyword) :
    (Keyword.bloodthirst n).matchesTag (.simple sk) = false :=
  KeywordAbility.matchesTag_counted_simple_false .bloodthirst n sk

/-- CR 702.54a: `Keyword.bloodthirst n` matches `.param pt` iff `pt = .counted .bloodthirst`. -/
theorem matchesTag_bloodthirst_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (Keyword.bloodthirst n).matchesTag (.param pt) = true ↔ pt = .counted .bloodthirst :=
  KeywordAbility.matchesTag_counted_param_iff .bloodthirst n pt

/-- CR 702.54b: `Keyword.bloodthirstX` matches `.simple sk` iff `sk = .mechanic .bloodthirstX`. -/
theorem matchesTag_bloodthirstX_simple_iff (sk : SimpleKeyword) :
    Keyword.bloodthirstX.matchesTag (.simple sk) = true ↔ sk = .mechanic .bloodthirstX :=
  KeywordAbility.matchesTag_simple_simple_iff (.mechanic .bloodthirstX) sk

/-- CR 702.54b: `Keyword.bloodthirstX` matches `.param pt` iff `pt = .counted .bloodthirst`. -/
theorem matchesTag_bloodthirstX_param_iff (pt : ParamKeywordTag) :
    Keyword.bloodthirstX.matchesTag (.param pt) = true ↔ pt = .counted .bloodthirst := by
  cases pt with
  | counted ck =>
    change (ParamKeywordTag.counted ck == ParamKeywordTag.counted .bloodthirst) = true ↔ _
    cases ck <;> decide
  | landwalk sub? =>
    change (ParamKeywordTag.landwalk sub? == ParamKeywordTag.counted .bloodthirst) = true ↔ _
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | playtest p =>
    change (ParamKeywordTag.playtest p == ParamKeywordTag.counted .bloodthirst) = true ↔ _
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.54a–b: A keyword ability matches generic `.param (.counted .bloodthirst)` iff it is
either `Bloodthirst N` or `Bloodthirst X` (`isBloodthirst = true`). -/
theorem matchesTag_eq_param_bloodthirst_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .bloodthirst)) = true ↔ kw.isBloodthirst = true := by
  have h : kw.matchesTag (.param (.counted .bloodthirst)) = kw.isBloodthirst := by
    cases kw with
    | counted ck n => cases ck <;> rfl
    | simple sk =>
      cases sk with
      | mechanic mk => cases mk <;> rfl
      | playtest _ => rfl
      | _ => rfl
    | _ => rfl
  rw [h]

/-- CR 702.54a–b: Generic tag lookup `hasTag ks (.param (.counted .bloodthirst))` coincides
identically with `hasBloodthirst ks` across both `Bloodthirst N` and `Bloodthirst X`. -/
theorem hasTag_param_bloodthirst_eq_hasBloodthirst (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .bloodthirst)) = KeywordAbility.hasBloodthirst ks := by
  unfold KeywordAbility.hasTag KeywordAbility.hasBloodthirst
  congr 1
  funext kw
  exact Bool.eq_iff_iff.mpr (matchesTag_eq_param_bloodthirst_iff kw)

/-- CR 702.54b: Specific tag lookup `hasTag ks (.simple (.mechanic .bloodthirstX))` coincides
identically with `hasBloodthirstX ks`. -/
theorem hasTag_simple_bloodthirstX_eq_hasBloodthirstX (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.simple (.mechanic .bloodthirstX)) = KeywordAbility.hasBloodthirstX ks :=
  KeywordAbility.hasTag_simple_eq_hasSimple (.mechanic .bloodthirstX) ks

/-- CR 702.54a: `KeywordAbility.expand (Keyword.bloodthirst n)` has every expansion component empty
(pure static ETB replacement ability). -/
theorem expand_bloodthirst_all_empty (n : Nat) :
    let e := KeywordAbility.expand (Keyword.bloodthirst n)
    e.staticAbilities = #[] ∧ e.triggeredAbilities = #[] ∧ e.activatedAbilities = #[] ∧
    e.specialActions = #[] ∧ e.additionalCosts = #[] ∧ e.alternativeCosts = #[] ∧
    e.spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.54b: `KeywordAbility.expand Keyword.bloodthirstX` has every expansion component empty
(pure static ETB replacement ability). -/
theorem expand_bloodthirstX_all_empty :
    let e := KeywordAbility.expand Keyword.bloodthirstX
    e.staticAbilities = #[] ∧ e.triggeredAbilities = #[] ∧ e.activatedAbilities = #[] ∧
    e.specialActions = #[] ∧ e.additionalCosts = #[] ∧ e.alternativeCosts = #[] ∧
    e.spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 612.2 / 613.1c / 702.54a: Layer-3 text changes preserve `bloodthirstValues`. -/
theorem bloodthirstValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.bloodthirstValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.bloodthirstValues ks := by
  rw [bloodthirstValues_eq_countedValues, bloodthirstValues_eq_countedValues]
  exact KeywordAbility.countedValues_applyTextChanges .bloodthirst tcs ks

/-- CR 612.2 / 613.1c / 702.54b: Layer-3 text changes preserve `bloodthirstXCount`. -/
theorem bloodthirstXCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.bloodthirstXCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.bloodthirstXCount ks :=
  KeywordAbility.countSimple_applyTextChanges (.mechanic .bloodthirstX) tcs ks

/-- CR 612.2 / 613.1c / 702.54b: Layer-3 text changes preserve `hasBloodthirstX`. -/
theorem hasBloodthirstX_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasBloodthirstX (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasBloodthirstX ks :=
  KeywordAbility.hasSimple_applyTextChanges (.mechanic .bloodthirstX) tcs ks

/-- CR 612.2 / 613.1c / 702.54a–b: Layer-3 text changes preserve `hasBloodthirst`. -/
theorem hasBloodthirst_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasBloodthirst (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasBloodthirst ks := by
  rw [hasBloodthirst_eq_or, hasBloodthirst_eq_or,
    KeywordAbility.hasCounted_applyTextChanges .bloodthirst tcs ks,
    hasBloodthirstX_applyTextChanges tcs ks]

/-! ### 2. CR 702.54c / CR 113.2c — Cumulative Multiplicity Across Fixed, Dynamic & Mixed Instances -/

/-- CR 702.54c / 113.2c: Adding `Bloodthirst n` always appends a new instance. -/
theorem add_bloodthirst (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (Keyword.bloodthirst n) = ks.push (Keyword.bloodthirst n) :=
  KeywordAbility.add_counted .bloodthirst rfl ks n

/-- CR 702.54b–c / 113.2c: Adding `Bloodthirst X` always appends a new instance. -/
theorem add_bloodthirstX (ks : Array KeywordAbility) :
    KeywordAbility.add ks Keyword.bloodthirstX = ks.push Keyword.bloodthirstX := by
  unfold KeywordAbility.add
  rfl

/-- CR 702.54c / 113.2c: `bloodthirstValues` after `add`. -/
theorem bloodthirstValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.bloodthirstValues (KeywordAbility.add ks k) =
      match k with
      | .counted .bloodthirst n => (KeywordAbility.bloodthirstValues ks).push n
      | _ => KeywordAbility.bloodthirstValues ks := by
  rw [bloodthirstValues_eq_countedValues, bloodthirstValues_eq_countedValues]
  rw [KeywordAbility.countedValues_add .bloodthirst rfl ks k]
  cases k with
  | counted ck n => cases ck <;> rfl
  | _ => rfl

/-- CR 702.54c / 113.2c: `bloodthirstValues` appends across `KeywordAbility.merge`. -/
theorem bloodthirstValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.bloodthirstValues (KeywordAbility.merge a b) =
      KeywordAbility.bloodthirstValues a ++ KeywordAbility.bloodthirstValues b := by
  rw [bloodthirstValues_eq_countedValues, bloodthirstValues_eq_countedValues,
    bloodthirstValues_eq_countedValues]
  exact KeywordAbility.countedValues_merge .bloodthirst rfl a b

/-- CR 702.54b–c / 113.2c: `bloodthirstXCount` after `add`. -/
theorem bloodthirstXCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.bloodthirstXCount (KeywordAbility.add ks k) =
      KeywordAbility.bloodthirstXCount ks + (if k == Keyword.bloodthirstX then 1 else 0) := by
  unfold KeywordAbility.add
  by_cases hbx : k = Keyword.bloodthirstX
  · subst hbx
    have hcum : Keyword.bloodthirstX.isCumulative = true := rfl
    simp only [hcum, Bool.true_or, ↓reduceIte]
    rw [bloodthirstXCount_eq_countSimple, bloodthirstXCount_eq_countSimple,
      KeywordAbility.countSimple_push]
    rfl
  · have hbeq : (k == Keyword.bloodthirstX) = false := by
      cases hc : (k == Keyword.bloodthirstX)
      · rfl
      · exact absurd ((keyword_beq_bloodthirstX_iff k).mp hc) hbx
    have hbeq' : (k == KeywordAbility.simple (.mechanic .bloodthirstX)) = false := hbeq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    split
    · rw [bloodthirstXCount_eq_countSimple, bloodthirstXCount_eq_countSimple,
        KeywordAbility.countSimple_push, hbeq']
      simp
    · rfl

/-- CR 702.54b–c / 113.2c: `bloodthirstXCount` adds across `KeywordAbility.merge`. -/
theorem bloodthirstXCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.bloodthirstXCount (KeywordAbility.merge a b) =
      KeywordAbility.bloodthirstXCount a + KeywordAbility.bloodthirstXCount b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  have hshift : ∀ (xs : List KeywordAbility) (init : Nat),
      xs.foldl (fun n x => if x == Keyword.bloodthirstX then n + 1 else n) init =
        init + xs.foldl (fun n x => if x == Keyword.bloodthirstX then n + 1 else n) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x r ihr =>
      intro init
      simp only [List.foldl_cons]
      cases (x == Keyword.bloodthirstX)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ihr init
      · simp only [↓reduceIte]
        rw [ihr (init + 1), ihr 1]
        omega
  have hgo : ∀ (l : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.bloodthirstXCount (l.foldl KeywordAbility.add acc) =
        KeywordAbility.bloodthirstXCount acc +
          l.foldl (fun n k => if k == Keyword.bloodthirstX then n + 1 else n) 0 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons k rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rw [ih (KeywordAbility.add acc k), bloodthirstXCount_add acc k]
      cases (k == Keyword.bloodthirstX)
      · simp
      · simp only [↓reduceIte, Nat.zero_add]
        rw [hshift rest 1]
        omega
  rw [hgo b.toList a]
  unfold KeywordAbility.bloodthirstXCount KeywordAbility.countSimple
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  rfl

/-- CR 702.54b–c / 113.2c: `bloodthirstXCount` sums across `KeywordAbility.mergeAll`. -/
theorem bloodthirstXCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.bloodthirstXCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.bloodthirstXCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hgo : ∀ (ls : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.bloodthirstXCount (ls.foldl KeywordAbility.merge acc) =
        KeywordAbility.bloodthirstXCount acc +
          ls.foldl (fun n ks => n + KeywordAbility.bloodthirstXCount ks) 0 := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons ks rest ih =>
      intro acc
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (KeywordAbility.merge acc ks), bloodthirstXCount_merge acc ks,
        foldl_add_shift_bt rest KeywordAbility.bloodthirstXCount (KeywordAbility.bloodthirstXCount ks),
        Nat.add_assoc]
  simpa [KeywordAbility.bloodthirstXCount, KeywordAbility.countSimple] using hgo kss.toList #[]

/-- CR 702.54c / 113.2c: `hasBloodthirst` across `KeywordAbility.add`. -/
theorem hasBloodthirst_add_iff (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.hasBloodthirst (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasBloodthirst ks = true ∨ k.isBloodthirst = true := by
  rw [hasBloodthirst_eq_or, hasBloodthirst_eq_or, Bool.or_eq_true, Bool.or_eq_true]
  have hX : KeywordAbility.hasBloodthirstX (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasBloodthirstX ks = true ∨ k = Keyword.bloodthirstX := by
    unfold KeywordAbility.hasBloodthirstX
    exact KeywordAbility.add_hasSimple_iff (.mechanic .bloodthirstX) ks k
  have hN : KeywordAbility.hasCounted .bloodthirst (KeywordAbility.add ks k) = true ↔
      KeywordAbility.hasCounted .bloodthirst ks = true ∨ ∃ n, k = Keyword.bloodthirst n := by
    rw [← KeywordAbility.countedCount_pos_iff, ← KeywordAbility.countedCount_pos_iff,
      KeywordAbility.countedCount_add .bloodthirst rfl ks k]
    cases k with
    | counted ck n =>
      have hval : KeywordAbility.countedVal? .bloodthirst (.counted ck n) =
          if ck == .bloodthirst then some n else none := by cases ck <;> rfl
      rw [hval]
      cases hck : (ck == .bloodthirst)
      · have hne : ck ≠ .bloodthirst := fun h => by rw [h] at hck; cases hck
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, h⟩ => absurd (by injection h) hne⟩
      · have heq : ck = .bloodthirst := (countedKeyword_beq_iff ck .bloodthirst).mp hck
        subst heq
        simp only [↓reduceIte, Nat.succ_pos, true_iff]
        exact Or.inr ⟨n, rfl⟩
    | _ =>
      change (0 < KeywordAbility.countedCount .bloodthirst ks + 0) ↔ _
      rw [Nat.add_zero]
      exact ⟨Or.inl, fun | Or.inl h => h | Or.inr ⟨_, h⟩ => nomatch h⟩
  rw [hN, hX, isBloodthirst_iff]
  constructor
  · rintro ((h1 | h2) | (h3 | h4))
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (Or.inr h3)
    · exact Or.inr (Or.inr h4)
  · rintro ((h1 | h3) | (h2 | h4))
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h3)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (Or.inr h4)

/-- CR 702.54c / 113.2c: `hasBloodthirst` across `KeywordAbility.merge`. -/
theorem hasBloodthirst_merge_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasBloodthirst (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasBloodthirst a = true ∨ KeywordAbility.hasBloodthirst b = true := by
  rw [hasBloodthirst_eq_or, hasBloodthirst_eq_or, hasBloodthirst_eq_or,
    Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    KeywordAbility.merge_hasCounted_iff .bloodthirst rfl a b]
  have hX : KeywordAbility.hasBloodthirstX (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasBloodthirstX a = true ∨ KeywordAbility.hasBloodthirstX b = true :=
    KeywordAbility.merge_hasSimple_iff (.mechanic .bloodthirstX) a b
  rw [hX]
  constructor
  · rintro ((h1 | h2) | (h3 | h4))
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (Or.inr h3)
    · exact Or.inr (Or.inr h4)
  · rintro ((h1 | h3) | (h2 | h4))
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h3)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (Or.inr h4)

/-- CR 702.54c / 113.2c: Merging mixed `Bloodthirst N` and `Bloodthirst X` retains both instances. -/
theorem merge_mixed_bloodthirst_preserves_multiplicity (n : Nat) :
    KeywordAbility.merge #[Keyword.bloodthirst n] #[Keyword.bloodthirstX] =
      #[Keyword.bloodthirst n, Keyword.bloodthirstX] := rfl

end KeywordAbility

/-! ### 3. CR 122.1b — Absence of Bloodthirst Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: No keyword counter grants `Bloodthirst N`. -/
theorem grantedKeyword?_ne_bloodthirstN (k : CounterKind) (n : Nat) :
    k.grantedKeyword? ≠ some (Keyword.bloodthirst n) :=
  CounterKind.grantedKeyword?_ne_counted k .bloodthirst n

/-- CR 122.1b: No keyword counter grants `Bloodthirst X`. -/
theorem grantedKeyword?_ne_bloodthirstX (k : CounterKind) :
    k.grantedKeyword? ≠ some Keyword.bloodthirstX :=
  CounterKind.grantedKeyword?_ne_of_not_counterGranted k Keyword.bloodthirstX rfl

end CounterKind

namespace Game

/-- CR 122.1b: Keyword counters never contribute any `Bloodthirst N` entries. -/
theorem keywordCounterAbilities_bloodthirstValues_empty (o : GameObject) :
    KeywordAbility.bloodthirstValues (keywordCounterAbilities o) = #[] := by
  rw [KeywordAbility.bloodthirstValues_eq_countedValues]
  exact keywordCounterAbilities_countedValues_empty .bloodthirst rfl o

/-- CR 122.1b: Keyword counters never contribute any `Bloodthirst X` entries. -/
theorem keywordCounterAbilities_bloodthirstXCount_zero (o : GameObject) :
    KeywordAbility.bloodthirstXCount (keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countSimple_zero (.mechanic .bloodthirstX)
    (fun k => CounterKind.grantedKeyword?_ne_bloodthirstX k) o

/-- CR 122.1b: Keyword counters never grant `Bloodthirst X`. -/
theorem keywordCounterAbilities_hasBloodthirstX_false (o : GameObject) :
    KeywordAbility.hasBloodthirstX (keywordCounterAbilities o) = false :=
  keywordCounterAbilities_hasSimple_false (.mechanic .bloodthirstX)
    (fun k => CounterKind.grantedKeyword?_ne_bloodthirstX k) o

/-- CR 122.1b: Keyword counters never grant any Bloodthirst ability (`Bloodthirst N` or
`Bloodthirst X`). -/
theorem keywordCounterAbilities_hasBloodthirst_false (o : GameObject) :
    KeywordAbility.hasBloodthirst (keywordCounterAbilities o) = false := by
  rw [KeywordAbility.hasBloodthirst_eq_or,
    keywordCounterAbilities_hasCounted_false .bloodthirst rfl o,
    keywordCounterAbilities_hasBloodthirstX_false o]
  rfl

/-! ### 4. CR 101.2 / 113.6 / 113.6h / 113.7a / 305.7 / 613.1a,c,f / 614.12 / 702.54a–c / 702.178b / 708.2a — Layer-6, Zone Scope, LKI, Face-Down & Snapshot -/

/-- CR 113.6 / 113.6h / 614.12 / 702.54a: `keywordFunctionsInZone` classifies `Bloodthirst N` as
battlefield-scoped (consulted by off-battlefield `Max speed` self-grants per CR 702.178b while
ETB replacement lookahead evaluates it as the permanent enters per CR 113.6h / 614.12). -/
theorem keywordFunctionsInZone_bloodthirst_iff (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (Keyword.bloodthirst n) = true ↔ zk = .battlefield := by
  cases zk <;> (simp [keywordFunctionsInZone, Keyword.bloodthirst]; rfl)

/-- CR 113.6 / 113.6h / 614.12 / 702.54b: `keywordFunctionsInZone` classifies `Bloodthirst X` as
battlefield-scoped (consulted by off-battlefield `Max speed` self-grants per CR 702.178b while
ETB replacement lookahead evaluates it as the permanent enters per CR 113.6h / 614.12). -/
theorem keywordFunctionsInZone_bloodthirstX_iff (zk : ZoneKind) :
    keywordFunctionsInZone zk Keyword.bloodthirstX = true ↔ zk = .battlefield := by
  cases zk <;> (simp [keywordFunctionsInZone, Keyword.bloodthirstX]; rfl)

/-- CR 702.54a: Pushing `Bloodthirst N` onto a keyword array adds zero expanded triggers. -/
theorem expandedKeywordTriggers_push_bloodthirst (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (Keyword.bloodthirst n)) = expandedKeywordTriggers ks := by
  rw [← Array.append_singleton, expandedKeywordTriggers_append_shared]
  have h0 : expandedKeywordTriggers #[Keyword.bloodthirst n] = #[] := rfl
  simp [h0]

/-- CR 702.54b: Pushing `Bloodthirst X` onto a keyword array adds zero expanded triggers. -/
theorem expandedKeywordTriggers_push_bloodthirstX (ks : Array KeywordAbility) :
    expandedKeywordTriggers (ks.push Keyword.bloodthirstX) = expandedKeywordTriggers ks := by
  rw [← Array.append_singleton, expandedKeywordTriggers_append_shared]
  have h0 : expandedKeywordTriggers #[Keyword.bloodthirstX] = #[] := rfl
  simp [h0]

/-- CR 702.54a–b / 613.1f: `resolveProtectionKeywords` preserves `bloodthirstValues`,
`bloodthirstXCount`, and `hasBloodthirst` identically. -/
theorem resolveProtectionKeywords_bloodthirst (src : GameObject) (kws : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.bloodthirstValues (resolveProtectionKeywords src kws dropUnchosen cmdId?) =
      KeywordAbility.bloodthirstValues kws ∧
    KeywordAbility.bloodthirstXCount (resolveProtectionKeywords src kws dropUnchosen cmdId?) =
      KeywordAbility.bloodthirstXCount kws ∧
    KeywordAbility.hasBloodthirst (resolveProtectionKeywords src kws dropUnchosen cmdId?) =
      KeywordAbility.hasBloodthirst kws := by
  have hv : KeywordAbility.bloodthirstValues (resolveProtectionKeywords src kws dropUnchosen cmdId?) =
      KeywordAbility.bloodthirstValues kws := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    exact resolveProtectionKeywords_countedValues .bloodthirst src kws dropUnchosen cmdId?
  have hx : KeywordAbility.bloodthirstXCount (resolveProtectionKeywords src kws dropUnchosen cmdId?) =
      KeywordAbility.bloodthirstXCount kws :=
    resolveProtectionKeywords_countSimple (.mechanic .bloodthirstX) src kws dropUnchosen cmdId?
  have hh : KeywordAbility.hasBloodthirst (resolveProtectionKeywords src kws dropUnchosen cmdId?) =
      KeywordAbility.hasBloodthirst kws := by
    rw [KeywordAbility.hasBloodthirst_eq_or, KeywordAbility.hasBloodthirst_eq_or,
      resolveProtectionKeywords_hasCounted .bloodthirst src kws dropUnchosen cmdId?]
    have hxs := resolveProtectionKeywords_hasSimple (.mechanic .bloodthirstX) src kws dropUnchosen cmdId?
    change (KeywordAbility.hasCounted .bloodthirst kws ||
      KeywordAbility.hasSimple (resolveProtectionKeywords src kws dropUnchosen cmdId?)
        (.mechanic .bloodthirstX)) =
      (KeywordAbility.hasCounted .bloodthirst kws ||
        KeywordAbility.hasSimple kws (.mechanic .bloodthirstX))
    rw [hxs]
  exact ⟨hv, hx, hh⟩

/-- CR 113.7a / 702.54a–c: On an LKI snapshot, `baseKeywordsWithCounters` preserves all printed
`Bloodthirst N` values, `Bloodthirst X` multiplicity, and `hasBloodthirst`. -/
theorem baseKeywordsWithCounters_lki_bloodthirst (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.bloodthirstValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.bloodthirstValues o.printed.keywords ∧
    KeywordAbility.bloodthirstXCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.bloodthirstXCount o.printed.keywords ∧
    KeywordAbility.hasBloodthirst (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBloodthirst o.printed.keywords := by
  unfold Game.baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_bloodthirst o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.54a–b: A face-down non-LKI permanent has zero base Bloodthirst
instances (`bloodthirstValues = #[]`, `bloodthirstXCount = 0`, `hasBloodthirst = false`). -/
theorem baseKeywordsWithCounters_faceDown_no_bloodthirst (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.bloodthirstValues (g.baseKeywordsWithCounters o) = #[] ∧
    KeywordAbility.bloodthirstXCount (g.baseKeywordsWithCounters o) = 0 ∧
    KeywordAbility.hasBloodthirst (g.baseKeywordsWithCounters o) = false := by
  have hv : KeywordAbility.bloodthirstValues (g.baseKeywordsWithCounters o) = #[] := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues]
    exact baseKeywordsWithCounters_faceDown_countedValues_empty .bloodthirst rfl g o hnotLki hfd
  have hnc := baseKeywordsWithCounters_faceDown_no_counted .bloodthirst rfl g o hnotLki hfd
  have hbx : KeywordAbility.hasBloodthirstX (g.baseKeywordsWithCounters o) = false :=
    baseKeywordsWithCounters_faceDown_hasSimple_false (.mechanic .bloodthirstX)
      (fun k => CounterKind.grantedKeyword?_ne_bloodthirstX k) g o hnotLki hfd
  have hx : KeywordAbility.bloodthirstXCount (g.baseKeywordsWithCounters o) = 0 :=
    KeywordAbility.countSimple_eq_zero_of_not_hasSimple (.mechanic .bloodthirstX) hbx
  have hh : KeywordAbility.hasBloodthirst (g.baseKeywordsWithCounters o) = false := by
    rw [KeywordAbility.hasBloodthirst_eq_or, hnc.1, hbx]
    rfl
  exact ⟨hv, hx, hh⟩

/-- CR 613.1a,c,f / 122.1b / 702.54a–c: On a face-up non-LKI object, `baseKeywordsWithCounters`
preserves the exact `Bloodthirst N` values, `Bloodthirst X` count, and `hasBloodthirst` from the
Layer-1 base card (`g.baseCard o`). -/
theorem baseKeywordsWithCounters_faceUp_bloodthirst (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false) (hfu : isFaceDownMasked o = false) :
    KeywordAbility.bloodthirstValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.bloodthirstValues (g.baseCard o).keywords ∧
    KeywordAbility.bloodthirstXCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.bloodthirstXCount (g.baseCard o).keywords ∧
    KeywordAbility.hasBloodthirst (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBloodthirst (g.baseCard o).keywords := by
  have hv : KeywordAbility.bloodthirstValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.bloodthirstValues (g.baseCard o).keywords := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    exact baseKeywordsWithCounters_faceUp_countedValues .bloodthirst rfl g o hnotLki hfu
  have hx : KeywordAbility.bloodthirstXCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.bloodthirstXCount (g.baseCard o).keywords := by
    unfold Game.baseKeywordsWithCounters
    simp only [hnotLki, hfu, Bool.false_eq_true, ↓reduceIte]
    rw [KeywordAbility.bloodthirstXCount_merge,
      (resolveProtectionKeywords_bloodthirst o _ false).2.1,
      keywordCounterAbilities_bloodthirstXCount_zero, Nat.add_zero]
    split
    · rfl
    · exact KeywordAbility.bloodthirstXCount_applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords
  have hnc := baseKeywordsWithCounters_faceUp_countedCount_and_has .bloodthirst rfl g o hnotLki hfu
  have hbx : KeywordAbility.hasBloodthirstX (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBloodthirstX (g.baseCard o).keywords :=
    baseKeywordsWithCounters_faceUp_hasSimple_noCounter (.mechanic .bloodthirstX)
      (fun k => CounterKind.grantedKeyword?_ne_bloodthirstX k) g o hnotLki hfu
  have hh : KeywordAbility.hasBloodthirst (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBloodthirst (g.baseCard o).keywords := by
    rw [KeywordAbility.hasBloodthirst_eq_or, KeywordAbility.hasBloodthirst_eq_or, hnc.2, hbx]
  exact ⟨hv, hx, hh⟩

/-- CR 113.7a / 702.54a–c: On an LKI snapshot, `currentKeywords` / `hasBloodthirst` /
`hasBloodthirstX` read the snapshot's printed keywords directly. -/
theorem bloodthirst_lkiSnapshot (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.bloodthirstValues (g.currentKeywords o) =
      KeywordAbility.bloodthirstValues o.printed.keywords ∧
    KeywordAbility.bloodthirstXCount (g.currentKeywords o) =
      KeywordAbility.bloodthirstXCount o.printed.keywords ∧
    g.hasBloodthirstX o = KeywordAbility.hasBloodthirstX o.printed.keywords ∧
    g.hasBloodthirst o = KeywordAbility.hasBloodthirst o.printed.keywords := by
  have hv : KeywordAbility.bloodthirstValues (g.currentKeywords o) =
      KeywordAbility.bloodthirstValues o.printed.keywords := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    exact countedValues_lkiSnapshot .bloodthirst g o hlki
  have hc := hasCounted_and_count_lkiSnapshot .bloodthirst g o hlki
  have hx : KeywordAbility.bloodthirstXCount (g.currentKeywords o) =
      KeywordAbility.bloodthirstXCount o.printed.keywords := by
    unfold Game.currentKeywords Game.evalLayer6Aux Game.evalLayer6Step Game.evalLayer6LkiSnapshot
    simp only [hlki, ↓reduceIte, reduceCtorEq]
    exact (resolveProtectionKeywords_bloodthirst o o.printed.keywords false).2.1
  have hbx : g.hasBloodthirstX o = KeywordAbility.hasBloodthirstX o.printed.keywords :=
    hasSimpleKeyword_lkiSnapshot (.mechanic .bloodthirstX) g o hlki
  have hh : g.hasBloodthirst o = KeywordAbility.hasBloodthirst o.printed.keywords := by
    unfold Game.hasBloodthirst
    rw [KeywordAbility.hasBloodthirst_eq_or, KeywordAbility.hasBloodthirst_eq_or]
    have hc1 : KeywordAbility.hasCounted .bloodthirst (g.currentKeywords o) =
        KeywordAbility.hasCounted .bloodthirst o.printed.keywords := hc.1
    have hbx1 : KeywordAbility.hasBloodthirstX (g.currentKeywords o) =
        KeywordAbility.hasBloodthirstX o.printed.keywords := hbx
    rw [hc1, hbx1]
  exact ⟨hv, hx, hbx, hh⟩

/-- CR 113.7a / 702.54a–c: Rehydrating an `EventObject` via `lkiEventObjectAsGameObject` preserves
its exact Bloodthirst keywords (`bloodthirstValues`, `bloodthirstXCount`, `hasBloodthirstX`,
`hasBloodthirst`). -/
theorem bloodthirst_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    let o := lkiEventObjectAsGameObject eo
    KeywordAbility.bloodthirstValues (g.currentKeywords o) =
      KeywordAbility.bloodthirstValues eo.keywords ∧
    KeywordAbility.bloodthirstXCount (g.currentKeywords o) =
      KeywordAbility.bloodthirstXCount eo.keywords ∧
    g.hasBloodthirstX o = KeywordAbility.hasBloodthirstX eo.keywords ∧
    g.hasBloodthirst o = KeywordAbility.hasBloodthirst eo.keywords := by
  have hv : KeywordAbility.bloodthirstValues (g.currentKeywords (lkiEventObjectAsGameObject eo)) =
      KeywordAbility.bloodthirstValues eo.keywords := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    exact countedValues_lkiEventObjectAsGameObject .bloodthirst rfl g eo
  have hc := hasCounted_and_count_lkiEventObjectAsGameObject .bloodthirst rfl g eo
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  have hsnap := bloodthirst_lkiSnapshot g (lkiEventObjectAsGameObject eo) hlki
  have hx : KeywordAbility.bloodthirstXCount (g.currentKeywords (lkiEventObjectAsGameObject eo)) =
      KeywordAbility.bloodthirstXCount eo.keywords := by
    rw [hsnap.2.1]
    unfold lkiEventObjectAsGameObject
    dsimp only
    have hpush : ∀ ks, KeywordAbility.bloodthirstXCount
        (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
         then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.bloodthirstXCount ks := fun ks => by
      split
      · rw [KeywordAbility.bloodthirstXCount_eq_countSimple,
          KeywordAbility.bloodthirstXCount_eq_countSimple, KeywordAbility.countSimple_push]
        rfl
      · rfl
    split
    · have hch : KeywordAbility.bloodthirstXCount #[Keyword.changeling] = 0 := rfl
      rw [hpush, KeywordAbility.bloodthirstXCount_merge, hch, Nat.add_zero]
    · exact hpush eo.keywords
  have hbx : g.hasBloodthirstX (lkiEventObjectAsGameObject eo) =
      KeywordAbility.hasBloodthirstX eo.keywords := by
    apply Bool.eq_iff_iff.mpr
    unfold Game.hasBloodthirstX Game.hasSimpleKeyword KeywordAbility.hasBloodthirstX
    rw [← KeywordAbility.countSimple_pos_iff, ← KeywordAbility.countSimple_pos_iff]
    rw [KeywordAbility.bloodthirstXCount_eq_countSimple,
      KeywordAbility.bloodthirstXCount_eq_countSimple] at hx
    rw [hx]
  have hh : g.hasBloodthirst (lkiEventObjectAsGameObject eo) =
      KeywordAbility.hasBloodthirst eo.keywords := by
    unfold Game.hasBloodthirst
    rw [KeywordAbility.hasBloodthirst_eq_or, KeywordAbility.hasBloodthirst_eq_or]
    have hc1 : KeywordAbility.hasCounted .bloodthirst
        (g.currentKeywords (lkiEventObjectAsGameObject eo)) =
        KeywordAbility.hasCounted .bloodthirst eo.keywords := hc.1
    have hbx1 : KeywordAbility.hasBloodthirstX
        (g.currentKeywords (lkiEventObjectAsGameObject eo)) =
        KeywordAbility.hasBloodthirstX eo.keywords := hbx
    rw [hc1, hbx1]
  exact ⟨hv, hx, hbx, hh⟩

/-- CR 305.7 / 708.2a / 702.54a–b: When `mkLayer6InitState` is masked (`isMaskedOrStripped = true`),
initial `kw` carries zero Bloodthirst instances. -/
theorem mkLayer6InitState_masked_no_bloodthirst (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    let st := mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
      true initBaseTs
    KeywordAbility.bloodthirstValues st.kw = #[] ∧
    KeywordAbility.bloodthirstXCount st.kw = 0 ∧
    KeywordAbility.hasBloodthirst st.kw = false := by
  have hc := mkLayer6InitState_masked_no_counted .bloodthirst mode trackKw o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs
  have hbx : KeywordAbility.hasBloodthirstX
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false :=
    mkLayer6InitState_masked_hasSimple (.mechanic .bloodthirstX) mode trackKw o bc oTcs
      intrinsicLandMana mappedOwnStatics initBaseTs
  have hx : KeywordAbility.bloodthirstXCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 :=
    KeywordAbility.countSimple_eq_zero_of_not_hasSimple (.mechanic .bloodthirstX) hbx
  have hv : KeywordAbility.bloodthirstValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues]
    exact hc.1
  have hh : KeywordAbility.hasBloodthirst
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false := by
    rw [KeywordAbility.hasBloodthirst_eq_or, hc.2.1, hbx]
    rfl
  exact ⟨hv, hx, hh⟩

/-- CR 613.1a,c,f / 702.54a–c: On an unmasked face-up object (`¬(mode = .statics ∧ trackKw = false)`),
`mkLayer6InitState` preserves exact `bloodthirstValues`, `bloodthirstXCount`, and `hasBloodthirst`
from `bc.keywords`. -/
theorem mkLayer6InitState_faceUp_bloodthirst (mode : Layer6Mode) (trackKw : Bool)
    (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    let st := mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
      false initBaseTs
    KeywordAbility.bloodthirstValues st.kw = KeywordAbility.bloodthirstValues bc.keywords ∧
    KeywordAbility.bloodthirstXCount st.kw = KeywordAbility.bloodthirstXCount bc.keywords ∧
    KeywordAbility.hasBloodthirst st.kw = KeywordAbility.hasBloodthirst bc.keywords := by
  have hc := mkLayer6InitState_faceUp_counted .bloodthirst mode trackKw hnotStat o bc oTcs
    intrinsicLandMana mappedOwnStatics initBaseTs
  have hbx : KeywordAbility.hasBloodthirstX
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasBloodthirstX bc.keywords :=
    mkLayer6InitState_faceUp_hasSimple (.mechanic .bloodthirstX) mode trackKw hnotStat o bc oTcs
      intrinsicLandMana mappedOwnStatics initBaseTs
  have hv : KeywordAbility.bloodthirstValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bloodthirstValues bc.keywords := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    exact hc.1
  have hx : KeywordAbility.bloodthirstXCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bloodthirstXCount bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [(resolveProtectionKeywords_bloodthirst o _ false).2.1]
    split
    · rfl
    · exact KeywordAbility.bloodthirstXCount_applyTextChanges oTcs bc.keywords
  have hh : KeywordAbility.hasBloodthirst
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasBloodthirst bc.keywords := by
    rw [KeywordAbility.hasBloodthirst_eq_or, KeywordAbility.hasBloodthirst_eq_or, hc.2.2, hbx]
  exact ⟨hv, hx, hh⟩

/-- CR 613.1f / 702.54a–b: `.all` Layer-6 ability removal strips all `Bloodthirst N` and
`Bloodthirst X` instances. -/
theorem applyLayer6Removal_all_no_bloodthirst (trackKw isOnBf : Bool) (st : Layer6State) :
    let st' := applyLayer6Removal trackKw isOnBf .all st
    KeywordAbility.bloodthirstValues st'.kw = #[] ∧
    KeywordAbility.bloodthirstXCount st'.kw = 0 ∧
    KeywordAbility.hasBloodthirst st'.kw = false := by
  simp [applyLayer6Removal, KeywordAbility.bloodthirstValues, KeywordAbility.bloodthirstXCount,
    KeywordAbility.countSimple, KeywordAbility.hasBloodthirst]

/-- CR 613.1f / 702.54a–c: `.loseIndestructible` preserves all `Bloodthirst N` and
`Bloodthirst X` instances. -/
theorem applyLayer6Removal_loseIndestructible_preserves_bloodthirst (trackKw isOnBf : Bool)
    (st : Layer6State) :
    let st' := applyLayer6Removal trackKw isOnBf .loseIndestructible st
    KeywordAbility.bloodthirstValues st'.kw = KeywordAbility.bloodthirstValues st.kw ∧
    KeywordAbility.bloodthirstXCount st'.kw = KeywordAbility.bloodthirstXCount st.kw ∧
    KeywordAbility.hasBloodthirst st'.kw = KeywordAbility.hasBloodthirst st.kw := by
  have hc := applyLayer6Removal_loseIndestructible_preserves_counted .bloodthirst trackKw isOnBf st
  have hv : KeywordAbility.bloodthirstValues (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.bloodthirstValues st.kw := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    exact hc
  have hhasC : KeywordAbility.hasCounted .bloodthirst
      (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasCounted .bloodthirst st.kw := by
    apply Bool.eq_iff_iff.mpr
    rw [← KeywordAbility.countedCount_pos_iff, ← KeywordAbility.countedCount_pos_iff,
      KeywordAbility.countedCount_eq_countedValues_size,
      KeywordAbility.countedCount_eq_countedValues_size, hc]
  have hbx : KeywordAbility.hasBloodthirstX (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasBloodthirstX st.kw :=
    applyLayer6Removal_loseIndestructible_hasSimple (.mechanic .bloodthirstX) (by decide)
      trackKw isOnBf st
  have hx : KeywordAbility.bloodthirstXCount (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.bloodthirstXCount st.kw := by
    unfold applyLayer6Removal
    dsimp only
    split
    · rw [KeywordAbility.bloodthirstXCount_eq_countSimple,
        KeywordAbility.bloodthirstXCount_eq_countSimple,
        KeywordAbility.array_filter_countSimple_eq]
      rfl
    · rfl
  have hh : KeywordAbility.hasBloodthirst (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.hasBloodthirst st.kw := by
    rw [KeywordAbility.hasBloodthirst_eq_or, KeywordAbility.hasBloodthirst_eq_or, hhasC, hbx]
  exact ⟨hv, hx, hh⟩

/-- CR 613.1f / 702.54a: `.loseKeywords #[Keyword.bloodthirst n]` removes all `Bloodthirst n`
instances while keeping other `Bloodthirst m` (`m ≠ n`) and all `Bloodthirst X` instances. -/
theorem applyLayer6Removal_loseKeywords_bloodthirstN (isOnBf : Bool) (n : Nat) (st : Layer6State) :
    let st' := applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.bloodthirst n]) st
    KeywordAbility.bloodthirstValues st'.kw =
      (KeywordAbility.bloodthirstValues st.kw).filter (· != n) ∧
    KeywordAbility.bloodthirstXCount st'.kw = KeywordAbility.bloodthirstXCount st.kw := by
  have hv : KeywordAbility.bloodthirstValues
      (applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.bloodthirst n]) st).kw =
      (KeywordAbility.bloodthirstValues st.kw).filter (· != n) := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    rw [applyLayer6Removal_loseKeywords_countedValues .bloodthirst isOnBf #[Keyword.bloodthirst n] st]
    congr 1
    funext m
    rw [Array.contains_eq_any_beq, ← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false, bne, Keyword.bloodthirst]
    have hbeq : (KeywordAbility.counted .bloodthirst m == KeywordAbility.counted .bloodthirst n) =
        (m == n) := by
      change ((CountedKeyword.bloodthirst == CountedKeyword.bloodthirst) && (m == n)) = (m == n)
      have hbb : (CountedKeyword.bloodthirst == CountedKeyword.bloodthirst) = true := rfl
      rw [hbb, Bool.true_and]
    rw [hbeq]
  have hx : KeywordAbility.bloodthirstXCount
      (applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.bloodthirst n]) st).kw =
      KeywordAbility.bloodthirstXCount st.kw := by
    unfold applyLayer6Removal
    simp only [↓reduceIte]
    rw [KeywordAbility.bloodthirstXCount_eq_countSimple,
      KeywordAbility.bloodthirstXCount_eq_countSimple,
      KeywordAbility.array_filter_countSimple_eq]
    rw [← Array.any_toList]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    change (if (!(Keyword.bloodthirst n == Keyword.bloodthirstX)) = true then
      KeywordAbility.countSimple st.kw (.mechanic .bloodthirstX) else 0) =
      KeywordAbility.countSimple st.kw (.mechanic .bloodthirstX)
    rfl
  exact ⟨hv, hx⟩

/-- CR 613.1f / 702.54b: `.loseKeywords #[Keyword.bloodthirstX]` strips all `Bloodthirst X`
instances while preserving all `Bloodthirst N` values. -/
theorem applyLayer6Removal_loseKeywords_bloodthirstX (isOnBf : Bool) (st : Layer6State) :
    let st' := applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.bloodthirstX]) st
    KeywordAbility.bloodthirstXCount st'.kw = 0 ∧
    KeywordAbility.hasBloodthirstX st'.kw = false ∧
    KeywordAbility.bloodthirstValues st'.kw = KeywordAbility.bloodthirstValues st.kw := by
  have hbx : KeywordAbility.hasBloodthirstX
      (applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.bloodthirstX]) st).kw = false :=
    applyLayer6Removal_loseSimple_hasSimple (.mechanic .bloodthirstX) isOnBf
      #[Keyword.bloodthirstX] st (by simp [Keyword.bloodthirstX])
  have hx : KeywordAbility.bloodthirstXCount
      (applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.bloodthirstX]) st).kw = 0 :=
    KeywordAbility.countSimple_eq_zero_of_not_hasSimple (.mechanic .bloodthirstX) hbx
  have hv : KeywordAbility.bloodthirstValues
      (applyLayer6Removal true isOnBf (.loseKeywords #[Keyword.bloodthirstX]) st).kw =
      KeywordAbility.bloodthirstValues st.kw := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues]
    exact applyLayer6Removal_loseKeywords_preserves_counted .bloodthirst true isOnBf
      #[Keyword.bloodthirstX] st (by unfold KeywordAbility.hasCounted; rw [← Array.any_toList]; rfl)
  exact ⟨hx, hbx, hv⟩

/-- CR 613.1f / 702.54c: A Layer-6 entry with `rem = .none` adds `e.addKw`'s Bloodthirst
instances cumulatively on top of `cur.kw`. -/
theorem applyLayer6Entry_bloodthirst_of_no_removal (mode : Layer6Mode) (isOnBf : Bool)
    (staticTsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State) (e : Layer6UnifiedEntry)
    (hrem : e.rem = .none) :
    let st' := applyLayer6Entry mode true isOnBf staticTsOf cur e
    KeywordAbility.bloodthirstValues st'.kw =
      KeywordAbility.bloodthirstValues cur.kw ++ KeywordAbility.bloodthirstValues e.addKw ∧
    KeywordAbility.bloodthirstXCount st'.kw =
      KeywordAbility.bloodthirstXCount cur.kw + KeywordAbility.bloodthirstXCount e.addKw ∧
    KeywordAbility.hasBloodthirst st'.kw =
      (KeywordAbility.hasBloodthirst cur.kw || KeywordAbility.hasBloodthirst e.addKw) := by
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  have hkw : (applyLayer6Entry mode true isOnBf staticTsOf cur e).kw =
      KeywordAbility.merge cur.kw e.addKw := by
    unfold applyLayer6Entry
    cases mode <;> (rw [hr]; rfl)
  dsimp only
  rw [hkw, KeywordAbility.bloodthirstValues_merge, KeywordAbility.bloodthirstXCount_merge]
  refine ⟨rfl, rfl, ?_⟩
  exact Bool.eq_iff_iff.mpr (by
    rw [KeywordAbility.hasBloodthirst_merge_iff, Bool.or_eq_true])

/-- CR 101.2 / 613.1f / 702.54a–c: `finalizeLayer6State` (applying CR 101.2 `cantHaveKeywords`
filtering) never increases `Bloodthirst N` or `Bloodthirst X` counts. -/
theorem finalizeLayer6State_bloodthirst_le (g : Game) (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let st' := finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st
    (KeywordAbility.bloodthirstValues st'.kw).size ≤ (KeywordAbility.bloodthirstValues st.kw).size ∧
    KeywordAbility.bloodthirstXCount st'.kw ≤ KeywordAbility.bloodthirstXCount st.kw := by
  have hN : (KeywordAbility.bloodthirstValues
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw).size ≤
      (KeywordAbility.bloodthirstValues st.kw).size := by
    rw [KeywordAbility.bloodthirstValues_eq_countedValues,
      KeywordAbility.bloodthirstValues_eq_countedValues,
      ← KeywordAbility.countedCount_eq_countedValues_size,
      ← KeywordAbility.countedCount_eq_countedValues_size]
    exact finalizeLayer6State_countedCount_le .bloodthirst g mode trackKw o bc oTcs
      intrinsicLandMana peerStaticsOf? st
  have hX : KeywordAbility.bloodthirstXCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.bloodthirstXCount st.kw :=
    finalizeLayer6State_countSimple_le (.mechanic .bloodthirstX) g mode trackKw o bc oTcs
      intrinsicLandMana peerStaticsOf? st
  exact ⟨hN, hX⟩

/-- CR 613.1f / 702.54a–c: Fast Layer-6 evaluation (`evalLayer6Fast`) agrees identically with full
Layer-6 evaluation (`evalLayer6`) on `bloodthirstValues`, `bloodthirstXCount`, `hasBloodthirstX`,
and `hasBloodthirst`. -/
theorem evalLayer6Fast_bloodthirst_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bloodthirstValues (g.evalLayer6Fast o).kw =
      KeywordAbility.bloodthirstValues (g.evalLayer6 o).kw ∧
    KeywordAbility.bloodthirstXCount (g.evalLayer6Fast o).kw =
      KeywordAbility.bloodthirstXCount (g.evalLayer6 o).kw ∧
    KeywordAbility.hasBloodthirstX (g.evalLayer6Fast o).kw =
      KeywordAbility.hasBloodthirstX (g.evalLayer6 o).kw ∧
    KeywordAbility.hasBloodthirst (g.evalLayer6Fast o).kw =
      KeywordAbility.hasBloodthirst (g.evalLayer6 o).kw := by
  have hkw : (g.evalLayer6Fast o).kw = (g.evalLayer6 o).kw := evalLayer6Fast_kw g o
  rw [hkw]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- CR 113.7a / 613.1f / 702.54a–c: `Game.snapshot o` preserves `bloodthirstValues`,
`bloodthirstXCount`, `hasBloodthirstX`, and `hasBloodthirst` identically with `evalLayer6Fast` and
`evalLayer6`. -/
theorem snapshot_bloodthirst_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.bloodthirstValues (g.snapshot o).keywords =
      KeywordAbility.bloodthirstValues (g.evalLayer6Fast o).kw ∧
    KeywordAbility.bloodthirstXCount (g.snapshot o).keywords =
      KeywordAbility.bloodthirstXCount (g.evalLayer6Fast o).kw ∧
    KeywordAbility.hasBloodthirstX (g.snapshot o).keywords =
      KeywordAbility.hasBloodthirstX (g.evalLayer6Fast o).kw ∧
    KeywordAbility.hasBloodthirst (g.snapshot o).keywords =
      KeywordAbility.hasBloodthirst (g.evalLayer6Fast o).kw :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 113.7a / 613.1f / 702.54a–c: `Game.snapshot o` agrees with full `evalLayer6` on all
Bloodthirst observables. -/
theorem snapshot_bloodthirst_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bloodthirstValues (g.snapshot o).keywords =
      KeywordAbility.bloodthirstValues (g.evalLayer6 o).kw ∧
    KeywordAbility.bloodthirstXCount (g.snapshot o).keywords =
      KeywordAbility.bloodthirstXCount (g.evalLayer6 o).kw ∧
    KeywordAbility.hasBloodthirstX (g.snapshot o).keywords =
      KeywordAbility.hasBloodthirstX (g.evalLayer6 o).kw ∧
    KeywordAbility.hasBloodthirst (g.snapshot o).keywords =
      KeywordAbility.hasBloodthirst (g.evalLayer6 o).kw :=
  evalLayer6Fast_bloodthirst_eq_evalLayer6 g o

end Game

/-! ### 5. CR 702.54a–b / CR 102.2–3 / CR 119.2–3,8 / CR 120.3,8 / CR 702.90b / CR 800.4i / CR 810.9 — Opponent Damage Tracking -/

namespace GameEvent

/-- Pure per-packet contribution to `damageDealtToPlayersThisTurn`. -/
def bloodthirstPacketDamage (isTarget : PlayerId → Bool) (pkt : DamagePacket) : Nat :=
  match pkt.recipient with
  | .player pid => if isTarget pid then pkt.amount else 0
  | .permanent _ => 0
  | .battle _ => 0

/-- Pure per-event contribution to `damageDealtToPlayersThisTurn` on `turn`. -/
def bloodthirstEventDamage (turn : Nat) (isTarget : PlayerId → Bool) (e : GameEvent) : Nat :=
  if e.turn == turn then
    match e.change with
    | .rules (.damage (.dealt pkts)) =>
      pkts.foldl (fun s pkt => s + bloodthirstPacketDamage isTarget pkt) 0
    | _ => 0
  else 0

private theorem packetFold_eq_bloodthirst (isTarget : PlayerId → Bool)
    (pkts : Array DamagePacket) (acc : Nat) :
    pkts.foldl (fun s pkt =>
      match pkt.recipient with
      | .player pid => if isTarget pid then s + pkt.amount else s
      | _ => s) acc =
      acc + pkts.foldl (fun s pkt => s + bloodthirstPacketDamage isTarget pkt) 0 := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hstep : ∀ (l : List DamagePacket) (init : Nat),
      l.foldl (fun s pkt =>
        match pkt.recipient with
        | .player pid => if isTarget pid then s + pkt.amount else s
        | _ => s) init =
        init + l.foldl (fun s pkt => s + bloodthirstPacketDamage isTarget pkt) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons pkt rest ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      cases hrec : pkt.recipient with
      | player pid =>
        dsimp only
        cases ht : isTarget pid with
        | false =>
          have h0 : bloodthirstPacketDamage isTarget pkt = 0 := by
            simp [bloodthirstPacketDamage, hrec, ht]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [h0]
          exact ih init
        | true =>
          have hval : bloodthirstPacketDamage isTarget pkt = pkt.amount := by
            simp [bloodthirstPacketDamage, hrec, ht]
          simp only [↓reduceIte]
          rw [hval, ih (init + pkt.amount),
            foldl_add_shift_bt rest (bloodthirstPacketDamage isTarget) pkt.amount,
            Nat.add_assoc]
      | permanent obj =>
        dsimp only
        have h0 : bloodthirstPacketDamage isTarget pkt = 0 := by
          simp [bloodthirstPacketDamage, hrec]
        rw [h0]
        exact ih init
      | battle obj =>
        dsimp only
        have h0 : bloodthirstPacketDamage isTarget pkt = 0 := by
          simp [bloodthirstPacketDamage, hrec]
        rw [h0]
        exact ih init
  exact hstep pkts.toList acc

private theorem range_size_eq_bt (lo stop : Nat) : [lo:stop].size = stop - lo := by
  simp [Std.Legacy.Range.size]

private theorem forIn'_id_congr_bt {α : Type} (l : List Nat) (init : α)
    (f g : (i : Nat) → i ∈ l → α → Id (ForInStep α))
    (h : ∀ i (hi : i ∈ l) acc, f i hi acc = g i hi acc) :
    Id.run (forIn' l init f) = Id.run (forIn' l init g) := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn'_cons]
    rw [h a List.mem_cons_self init]
    cases g a List.mem_cons_self init with
    | done b => rfl
    | yield b =>
      exact ih b
        (fun i hi acc => f i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => g i (List.mem_cons_of_mem a hi) acc)
        (fun i hi acc => h i (List.mem_cons_of_mem a hi) acc)

private theorem forIn'_yield_eq_foldl_bt (l : List Nat) (step : Nat → Nat → Nat) (init : Nat) :
    Id.run (forIn' l init (fun i _ acc => pure (ForInStep.yield (step acc i)))) =
      l.foldl step init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn'_cons, List.foldl_cons]
    exact ih (step init a)

private theorem list_range'_eq_map_range_bt (lo n : Nat) :
    List.range' lo n = (List.range n).map (lo + ·) := by
  induction n generalizing lo with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.range_succ_eq_map, List.map_cons, List.map_map, ih (lo + 1)]
    simp only [Nat.add_zero, List.cons.injEq, true_and]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp]
    omega

/-- Exact list-range recurrence for `damageDealtToPlayersThisTurn` over `[lo, min hi events.size)`. -/
theorem damageDealtToPlayersThisTurn_eq_sum_range (events : Array GameEvent) (turn : Nat)
    (isTarget : PlayerId → Bool) (lo hi : Nat) :
    GameEvent.damageDealtToPlayersThisTurn events turn isTarget lo hi =
      (List.range (min hi events.size - lo)).foldl (fun acc off =>
        if h : lo + off < events.size then
          acc + bloodthirstEventDamage turn isTarget (events[lo + off]'h)
        else acc) 0 := by
  unfold GameEvent.damageDealtToPlayersThisTurn GameEvent.foldTurnRange
  dsimp only [Id.run, Bind.bind, Pure.pure]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hcongr :
      Id.run (forIn' (List.range' lo [lo:min hi events.size].size) 0 fun a h acc =>
        have hlt : a < events.size := by
          have hmem := List.mem_range'.mp h
          have hsz := range_size_eq_bt lo (min hi events.size)
          omega
        if ((events[a]'hlt).turn == turn) = true then
          pure (ForInStep.yield
            (match (events[a]'hlt).change with
            | .rules (.damage (.dealt pkts)) =>
              pkts.foldl (fun s pkt =>
                match pkt.recipient with
                | .player pid => if isTarget pid then s + pkt.amount else s
                | _ => s) acc
            | _ => acc))
        else pure (ForInStep.yield acc)) =
      Id.run (forIn' (List.range' lo [lo:min hi events.size].size) 0 fun a _ acc =>
        pure (ForInStep.yield
          (if hlt : a < events.size then
            acc + bloodthirstEventDamage turn isTarget (events[a]'hlt)
          else acc))) := by
    apply forIn'_id_congr_bt
    intro a h acc
    have hlt : a < events.size := by
      have hmem := List.mem_range'.mp h
      have hsz := range_size_eq_bt lo (min hi events.size)
      omega
    simp only [hlt, ↓reduceDIte]
    unfold bloodthirstEventDamage
    cases ht : ((events[a]'hlt).turn == turn) with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      cases hc : (events[a]'hlt).change with
      | rules r =>
        cases r with
        | damage d =>
          cases d with
          | dealt pkts =>
            exact congrArg (fun x => pure (ForInStep.yield x)) (packetFold_eq_bloodthirst isTarget pkts acc)
          | _ => simp
        | _ => simp
      | _ => simp
  refine Eq.trans hcongr ?_
  rw [forIn'_yield_eq_foldl_bt, range_size_eq_bt, list_range'_eq_map_range_bt, List.foldl_map]

/-- CR 702.54a–b: An empty range (`hi ≤ lo`) contributes `0` damage. -/
theorem damageDealtToPlayersThisTurn_of_hi_le_lo (events : Array GameEvent) (turn : Nat)
    (isTarget : PlayerId → Bool) {lo hi : Nat} (hle : hi ≤ lo) :
    GameEvent.damageDealtToPlayersThisTurn events turn isTarget lo hi = 0 := by
  rw [damageDealtToPlayersThisTurn_eq_sum_range]
  have hzero : min hi events.size - lo = 0 := by omega
  rw [hzero]
  rfl

/-- CR 702.54a–b: Appending one event `e` to `events` adds `bloodthirstEventDamage turn isTarget e`
when `lo ≤ events.size`. -/
theorem damageDealtToPlayersThisTurn_push (events : Array GameEvent) (e : GameEvent)
    (turn : Nat) (isTarget : PlayerId → Bool) {lo : Nat} (hlo : lo ≤ events.size) :
    GameEvent.damageDealtToPlayersThisTurn (events.push e) turn isTarget lo (events.push e).size =
      GameEvent.damageDealtToPlayersThisTurn events turn isTarget lo events.size +
        bloodthirstEventDamage turn isTarget e := by
  rw [damageDealtToPlayersThisTurn_eq_sum_range, damageDealtToPlayersThisTurn_eq_sum_range]
  have hsz : (events.push e).size = events.size + 1 := by simp
  simp only [Nat.min_self, hsz]
  have hsub : events.size + 1 - lo = (events.size - lo) + 1 := by omega
  rw [hsub, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hprefix :
      (List.range (events.size - lo)).foldl (fun acc off =>
        if h : lo + off < events.size + 1 then
          acc + bloodthirstEventDamage turn isTarget ((events.push e)[lo + off]'(by rw [Array.size_push]; exact h))
        else acc) 0 =
      (List.range (events.size - lo)).foldl (fun acc off =>
        if h : lo + off < events.size then
          acc + bloodthirstEventDamage turn isTarget (events[lo + off]'h)
        else acc) 0 := by
    have hmem : ∀ (l : List Nat) (acc : Nat), (∀ off ∈ l, lo + off < events.size) →
        l.foldl (fun acc off =>
          if h : lo + off < events.size + 1 then
            acc + bloodthirstEventDamage turn isTarget ((events.push e)[lo + off]'(by rw [Array.size_push]; exact h))
          else acc) acc =
        l.foldl (fun acc off =>
          if h : lo + off < events.size then
            acc + bloodthirstEventDamage turn isTarget (events[lo + off]'h)
          else acc) acc := by
      intro l
      induction l with
      | nil => intro acc _; rfl
      | cons off rest ih =>
        intro acc hall
        have hoff : lo + off < events.size := hall off (List.mem_cons_self)
        have hoff1 : lo + off < events.size + 1 := by omega
        simp only [List.foldl_cons, hoff, hoff1, ↓reduceDIte, Array.getElem_push_lt hoff]
        exact ih _ (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    exact hmem (List.range (events.size - lo)) 0 (fun off hoff => by
      have := List.mem_range.mp hoff
      omega)
  have hlast : lo + (events.size - lo) = events.size := by omega
  have hltLast : events.size < events.size + 1 := Nat.lt_succ_self _
  have hgetLast : (events.push e)[lo + (events.size - lo)]'(by rw [Array.size_push]; omega) = e := by
    simp only [hlast, Array.getElem_push_eq]
  rw [hprefix]
  simp only [hlast, hltLast, ↓reduceDIte, Array.getElem_push_eq]

/-- CR 702.54a–b: Full-log `damageDealtToPlayersThisTurn` splits additively across `a ++ b`. -/
theorem damageDealtToPlayersThisTurn_append (a b : Array GameEvent) (turn : Nat)
    (isTarget : PlayerId → Bool) :
    GameEvent.damageDealtToPlayersThisTurn (a ++ b) turn isTarget =
      GameEvent.damageDealtToPlayersThisTurn a turn isTarget +
        GameEvent.damageDealtToPlayersThisTurn b turn isTarget := by
  have hgo : ∀ (l : List GameEvent) (acc : Array GameEvent),
      GameEvent.damageDealtToPlayersThisTurn (acc ++ l.toArray) turn isTarget 0 (acc ++ l.toArray).size =
        GameEvent.damageDealtToPlayersThisTurn acc turn isTarget 0 acc.size +
          GameEvent.damageDealtToPlayersThisTurn l.toArray turn isTarget 0 l.toArray.size := by
    intro l
    induction l with
    | nil =>
      intro acc
      have hempty : GameEvent.damageDealtToPlayersThisTurn (#[] : Array GameEvent) turn isTarget 0 0 = 0 := by
        simp [GameEvent.damageDealtToPlayersThisTurn, GameEvent.foldTurnRange]
      simpa using hempty.symm ▸ (Nat.add_zero _).symm
    | cons e rest ih =>
      intro acc
      have h1 : acc ++ (e :: rest).toArray = (acc.push e) ++ rest.toArray := by
        apply Array.ext'
        simp [Array.toList_append]
      have h2 : (e :: rest).toArray = (#[e] : Array GameEvent) ++ rest.toArray := by
        apply Array.ext'
        simp
      rw [h1, ih (acc.push e),
        damageDealtToPlayersThisTurn_push acc e turn isTarget (Nat.zero_le _)]
      rw [h2, ih #[e]]
      have hsingle : GameEvent.damageDealtToPlayersThisTurn (#[e] : Array GameEvent) turn isTarget =
          bloodthirstEventDamage turn isTarget e := by
        have hp := damageDealtToPlayersThisTurn_push #[] e turn isTarget (Nat.zero_le 0)
        have h0 : GameEvent.damageDealtToPlayersThisTurn (#[] : Array GameEvent) turn isTarget 0 0 = 0 := by
          simp [GameEvent.damageDealtToPlayersThisTurn, GameEvent.foldTurnRange]
        simpa [h0] using hp
      rw [hsingle, Nat.add_assoc]
  simpa only [Array.toArray_toList] using hgo b.toList a

/-- CR 702.54a–b / 119.2–3,8 / 120.3 / 120.8 / 702.90b: A `.damage (.dealt pkts)` event on `turn`
contributes the sum of `pkt.amount` across all packets whose recipient is a matching player
(combat or noncombat, Infect or ordinary damage, regardless of life-total locks). -/
theorem bloodthirstEventDamage_dealt (turn : Nat) (isTarget : PlayerId → Bool)
    (pkts : Array DamagePacket) (cause : EventCause) :
    bloodthirstEventDamage turn isTarget (.rules turn (.damage (.dealt pkts)) cause) =
      pkts.foldl (fun s pkt => s + bloodthirstPacketDamage isTarget pkt) 0 := by
  simp [bloodthirstEventDamage, GameEvent.turn, GameEvent.change]

/-- CR 702.54a–b / 120.8: A zero-amount damage packet contributes `0` even to a matching player. -/
theorem bloodthirstPacketDamage_zero_amount (isTarget : PlayerId → Bool)
    (src : EventObject) (pid : PlayerId) (combat : Bool) :
    bloodthirstPacketDamage isTarget
      { source := src, recipient := .player pid, amount := 0, combat := combat } = 0 := by
  unfold bloodthirstPacketDamage
  dsimp only
  cases isTarget pid <;> rfl

/-- CR 702.54a–b / 120.3: Damage dealt to a permanent (creature or planeswalker) contributes `0`. -/
theorem bloodthirstPacketDamage_permanent (isTarget : PlayerId → Bool)
    (src obj : EventObject) (amt : Nat) (combat : Bool) :
    bloodthirstPacketDamage isTarget
      { source := src, recipient := .permanent obj, amount := amt, combat := combat } = 0 := rfl

/-- CR 702.54a–b / 120.3 / 310.6: Damage dealt to a battle contributes `0`. -/
theorem bloodthirstPacketDamage_battle (isTarget : PlayerId → Bool)
    (src obj : EventObject) (amt : Nat) (combat : Bool) :
    bloodthirstPacketDamage isTarget
      { source := src, recipient := .battle obj, amount := amt, combat := combat } = 0 := rfl

/-- CR 702.54a–b / 120.8: Prevented damage events contribute `0`. -/
theorem bloodthirstEventDamage_prevented (turn : Nat) (isTarget : PlayerId → Bool)
    (src : EventObject) (rec : DamageRecipient) (amt : Nat) (cause : EventCause) :
    bloodthirstEventDamage turn isTarget (.rules turn (.damage (.prevented src rec amt)) cause) = 0 := by
  simp [bloodthirstEventDamage, GameEvent.turn, GameEvent.change]

/-- CR 702.54a–b: Non-damage life loss (lose life, pay life, Afflict) and life gain contribute `0`. -/
theorem bloodthirstEventDamage_life (turn : Nat) (isTarget : PlayerId → Bool)
    (le : LifeEvent) (cause : EventCause) :
    bloodthirstEventDamage turn isTarget (.rules turn (.life le) cause) = 0 := by
  simp [bloodthirstEventDamage, GameEvent.turn, GameEvent.change]

/-- CR 702.54a–b: Any event on a different turn (`e.turn ≠ turn`) contributes `0` (next-turn reset). -/
theorem bloodthirstEventDamage_wrong_turn {turn : Nat} (isTarget : PlayerId → Bool)
    (e : GameEvent) (hne : e.turn ≠ turn) :
    bloodthirstEventDamage turn isTarget e = 0 := by
  unfold bloodthirstEventDamage
  have hbeq : (e.turn == turn) = false := beq_false_of_ne hne
  simp [hbeq]

/-- CR 702.54a–b: If `events` contains a `.damage (.dealt pkts)` event on `turn` with index in
`[lo, min hi events.size)` carrying a packet with `recipient = .player pid`, `isTarget pid = true`,
and `amount > 0`, then `damageDealtToPlayersThisTurn ≥ amount > 0`. -/
theorem damageDealtToPlayersThisTurn_pos_of_mem_packet (events : Array GameEvent) (turn : Nat)
    (isTarget : PlayerId → Bool) (lo hi : Nat) (i : Nat) (hiLo : lo ≤ i)
    (hiLt : i < min hi events.size)
    (pkts : Array DamagePacket) (cause : EventCause)
    (hev : events[i]'(Nat.lt_of_lt_of_le hiLt (Nat.min_le_right hi events.size)) =
      .rules turn (.damage (.dealt pkts)) cause)
    (pkt : DamagePacket) (hpkt : pkt ∈ pkts)
    (pid : PlayerId) (hrec : pkt.recipient = .player pid) (htgt : isTarget pid = true) :
    pkt.amount ≤ GameEvent.damageDealtToPlayersThisTurn events turn isTarget lo hi := by
  rw [damageDealtToPlayersThisTurn_eq_sum_range]
  have hoffMem : i - lo ∈ List.range (min hi events.size - lo) :=
    List.mem_range.mpr (by omega)
  have hfoldGe : ∀ (l : List Nat) (f : Nat → Nat) (x : Nat), x ∈ l →
      f x ≤ l.foldl (fun acc y => acc + f y) 0 := by
    intro l f x hx
    induction l with
    | nil => cases hx
    | cons y rest ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift_bt rest f (f y)]
      cases hx with
      | head => exact Nat.le_add_right _ _
      | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)
  have hsumGe := hfoldGe (List.range (min hi events.size - lo))
    (fun off =>
      if h : lo + off < events.size then
        bloodthirstEventDamage turn isTarget (events[lo + off]'h)
      else 0)
    (i - lo) hoffMem
  have hfoldEq :
      (List.range (min hi events.size - lo)).foldl (fun acc off =>
        if h : lo + off < events.size then
          acc + bloodthirstEventDamage turn isTarget (events[lo + off]'h)
        else acc) 0 =
      (List.range (min hi events.size - lo)).foldl (fun acc off =>
        acc + if h : lo + off < events.size then
          bloodthirstEventDamage turn isTarget (events[lo + off]'h)
        else 0) 0 := by
    congr 1
    funext acc off
    split <;> simp
  rw [hfoldEq]
  have hidx : lo + (i - lo) = i := by omega
  have hiEv : i < events.size := Nat.lt_of_lt_of_le hiLt (Nat.min_le_right hi events.size)
  have hevDmg : bloodthirstEventDamage turn isTarget (events[i]'hiEv) =
      pkts.foldl (fun s p => s + bloodthirstPacketDamage isTarget p) 0 := by
    rw [hev, bloodthirstEventDamage_dealt]
  have hpktLe : pkt.amount ≤ pkts.foldl (fun s p => s + bloodthirstPacketDamage isTarget p) 0 := by
    rw [← Array.foldl_toList]
    have hmemList : pkt ∈ pkts.toList := Array.mem_toList_iff.mpr hpkt
    have hlistGe : ∀ (l : List DamagePacket), pkt ∈ l →
        bloodthirstPacketDamage isTarget pkt ≤
          l.foldl (fun s p => s + bloodthirstPacketDamage isTarget p) 0 := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons p rest ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_shift_bt rest (bloodthirstPacketDamage isTarget) (bloodthirstPacketDamage isTarget p)]
        cases hl with
        | head => exact Nat.le_add_right _ _
        | tail _ hm => exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)
    have hval : bloodthirstPacketDamage isTarget pkt = pkt.amount := by
      simp [bloodthirstPacketDamage, hrec, htgt]
    simpa only [hval] using hlistGe pkts.toList hmemList
  have hitem : (if h : lo + (i - lo) < events.size then
      bloodthirstEventDamage turn isTarget (events[lo + (i - lo)]'h) else 0) =
      bloodthirstEventDamage turn isTarget (events[i]'hiEv) := by
    simp only [hidx, hiEv, ↓reduceDIte]
  rw [hitem, hevDmg] at hsumGe
  exact Nat.le_trans hpktLe hsumGe

end GameEvent

namespace Game

private theorem playerId_beq_iff_bt (a b : PlayerId) : (a == b) = true ↔ a = b := by
  rcases a with ⟨i⟩; rcases b with ⟨j⟩
  change (i == j) = true ↔ PlayerId.mk i = PlayerId.mk j
  simp

/-- CR 702.54a–b: When `g.events = #[]`, no opponent has been dealt damage this turn (`= 0`). -/
theorem opponentDamageDealtThisTurn_empty (g : Game) (p : PlayerId)
    (hevs : g.events = #[]) :
    g.opponentDamageDealtThisTurn p = 0 := by
  unfold Game.opponentDamageDealtThisTurn
  cases g.turnEventRange g.turnNumber with
  | mk lo hi =>
    dsimp only
    rw [GameEvent.damageDealtToPlayersThisTurn_eq_sum_range, hevs]
    simp

/-- CR 702.54a–b / CR 102.2 / CR 102.3 / CR 810.9: Exact predicate used by
`Game.opponentDamageDealtThisTurn`: excludes `p` itself and any Two-Headed Giant teammate of `p`,
and includes every opponent regardless of whether that opponent subsequently left the game
(CR 800.4i). -/
theorem opponentDamageDealtThisTurn_self_false (g : Game) (p : PlayerId) :
    (p != p && !g.areTeammates p p) = false := by
  have h : (p == p) = true := (playerId_beq_iff_bt p p).mpr rfl
  simp [bne, h]

/-- CR 102.3 / CR 810.9: A Two-Headed Giant teammate `q` (`g.areTeammates p q = true`) is excluded
from `p`'s Bloodthirst opponent-damage predicate. -/
theorem opponentDamageDealtThisTurn_teammate_false (g : Game) (p q : PlayerId)
    (htm : g.areTeammates p q = true) :
    (q != p && !g.areTeammates p q) = false := by
  simp [htm]

/-- CR 102.2 / CR 102.3 / CR 800.4i / CR 810.9: Any distinct non-teammate player `q` (`q ≠ p`,
`g.areTeammates p q = false`) satisfies `p`'s Bloodthirst opponent-damage predicate—whether `q` is
still in the game or departed later this turn. -/
theorem opponentDamageDealtThisTurn_opponent_true (g : Game) (p q : PlayerId)
    (hne : q ≠ p) (hnotTm : g.areTeammates p q = false) :
    (q != p && !g.areTeammates p q) = true := by
  have hqb : (q == p) = false := Bool.eq_false_iff.mpr fun hc => hne ((playerId_beq_iff_bt q p).mp hc)
  simp [bne, hqb, hnotTm]

/-- CR 702.54a–b: On a single current-turn damage event with full turn range `(0, g.events.size)`,
`opponentDamageDealtThisTurn p` equals `amt` for any opponent `q` (`q ≠ p`, not a teammate), and
`0` when `q = p` (self-damage) or `q` is a teammate (CR 102.3 / 810.9). -/
theorem opponentDamageDealtThisTurn_single_event (g : Game) (p q : PlayerId)
    (src : EventObject) (amt : Nat) (combat : Bool) (cause : EventCause)
    (hevs : g.events =
      #[.rules g.turnNumber
          (.damage (.dealt #[{ source := src, recipient := .player q, amount := amt, combat := combat }]))
          cause])
    (hrange : g.turnEventRange g.turnNumber = (0, 1)) :
    g.opponentDamageDealtThisTurn p =
      if q ≠ p ∧ g.areTeammates p q = false then amt else 0 := by
  unfold Game.opponentDamageDealtThisTurn
  rw [hrange, hevs]
  dsimp only
  rw [GameEvent.damageDealtToPlayersThisTurn_eq_sum_range]
  simp only [Array.size_singleton, Nat.min_self, Nat.sub_zero, List.range_one, List.foldl_cons,
    List.foldl_nil, Nat.add_zero, Nat.zero_lt_one, ↓reduceDIte, Array.getElem_singleton,
    GameEvent.bloodthirstEventDamage_dealt]
  have hfold :
      Array.foldl (fun s pkt => s + GameEvent.bloodthirstPacketDamage (fun r => r != p && !g.areTeammates p r) pkt) 0
        #[{ source := src, recipient := DamageRecipient.player q, amount := amt, combat := combat }] 0 1 =
      GameEvent.bloodthirstPacketDamage (fun r => r != p && !g.areTeammates p r)
        { source := src, recipient := DamageRecipient.player q, amount := amt, combat := combat } := by
    simp
  rw [hfold, Nat.zero_add]
  dsimp only [GameEvent.bloodthirstPacketDamage]
  by_cases hne : q ≠ p
  · by_cases htm : g.areTeammates p q = false
    · simp only [opponentDamageDealtThisTurn_opponent_true g p q hne htm, ↓reduceIte]
      simp [hne, htm]
    · have htmT : g.areTeammates p q = true := by
        cases h : g.areTeammates p q
        · exact absurd h htm
        · rfl
      simp only [opponentDamageDealtThisTurn_teammate_false g p q htmT, Bool.false_eq_true, ↓reduceIte]
      simp [htmT]
  · have hq : q = p := Classical.not_not.mp hne
    subst hq
    simp only [opponentDamageDealtThisTurn_self_false g q, Bool.false_eq_true, ↓reduceIte]
    simp

/-- CR 702.54b / CR 810.9: In multiplayer (3+ player FFA or Two-Headed Giant), simultaneous
damage packets dealt to two opponents `q1` and `q2` sum to `amt1 + amt2` in
`opponentDamageDealtThisTurn p` (even if `q1` and `q2` are distinct defending heads on an opposing
2HG team). -/
theorem opponentDamageDealtThisTurn_two_opponents_sum (g : Game) (p q1 q2 : PlayerId)
    (src1 src2 : EventObject) (amt1 amt2 : Nat) (c1 c2 : Bool) (cause : EventCause)
    (hne1 : q1 ≠ p) (hnotTm1 : g.areTeammates p q1 = false)
    (hne2 : q2 ≠ p) (hnotTm2 : g.areTeammates p q2 = false)
    (hevs : g.events =
      #[.rules g.turnNumber
          (.damage (.dealt #[
            { source := src1, recipient := .player q1, amount := amt1, combat := c1 },
            { source := src2, recipient := .player q2, amount := amt2, combat := c2 }]))
          cause])
    (hrange : g.turnEventRange g.turnNumber = (0, 1)) :
    g.opponentDamageDealtThisTurn p = amt1 + amt2 := by
  unfold Game.opponentDamageDealtThisTurn
  rw [hrange, hevs]
  dsimp only
  rw [GameEvent.damageDealtToPlayersThisTurn_eq_sum_range]
  have hq1 : (q1 != p) = true := by
    have h := Bool.eq_false_iff.mpr fun hc => hne1 ((playerId_beq_iff_bt q1 p).mp hc)
    simp [bne, h]
  have hq2 : (q2 != p) = true := by
    have h := Bool.eq_false_iff.mpr fun hc => hne2 ((playerId_beq_iff_bt q2 p).mp hc)
    simp [bne, h]
  simp [GameEvent.bloodthirstEventDamage_dealt, GameEvent.bloodthirstPacketDamage,
    hq1, hq2, hnotTm1, hnotTm2]

/-! ### 6. CR 616.1e / CR 616.1g — Replacement Tiering & Commutation for Bloodthirst -/

/-- CR 616.1e / 702.54a–c: Bloodthirst's `.entersWithCountersSelf` replacement sits in CR 616.1e
tier `.other`, strictly after `.self` (616.1a), `.control` (616.1b), `.copy` (616.1c), and
`.backFaceUp` (616.1d). -/
theorem replacementKind_tier_bloodthirst (oid : ObjectId) (n : Nat) :
    (ReplacementKind.entersWithCountersSelf oid .plusOnePlusOne n).tier = .other ∧
    ReplacementTier.self.rank < ReplacementTier.other.rank ∧
    ReplacementTier.control.rank < ReplacementTier.other.rank ∧
    ReplacementTier.copy.rank < ReplacementTier.other.rank ∧
    ReplacementTier.backFaceUp.rank < ReplacementTier.other.rank := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide

/-- CR 616.1e / 702.54a–c: `classifyReplKind` maps Bloodthirst's `.entersWithCountersSelf` to
`.entersWithCountersSelf .plusOnePlusOne`. -/
theorem classifyReplKind_bloodthirst (oid : ObjectId) (n : Nat) :
    classifyReplKind (.entersWithCountersSelf oid .plusOnePlusOne n) =
      .entersWithCountersSelf .plusOnePlusOne := rfl

/-- CR 616.1e / 702.54a–c: Bloodthirst's `.entersWithCountersSelf .plusOnePlusOne` commutes with
enters-tapped, Unleash, Amplify, as-enters choices, extra-counter replacements (e.g. Arwen /
co-entering counters), and self-counter replacements of any non-`+1/+1` counter kind. -/
theorem replacementPairCommutes_bloodthirst_commuting (oid : ObjectId) (n : Nat)
    (sa sb : ReplacementSpec)
    (ha : sa.kind = .entersWithCountersSelf oid .plusOnePlusOne n) :
    (sb.kind = .entersTappedSelf oid →
      replacementPairCommutes (.replacement sa) (.replacement sb) = true) ∧
    (∀ instIdx, sb.kind = .unleashPlusOneCounter oid instIdx →
      replacementPairCommutes (.replacement sa) (.replacement sb) = true) ∧
    (∀ instIdx ampN, sb.kind = .amplifyDone oid instIdx ampN →
      replacementPairCommutes (.replacement sa) (.replacement sb) = true) ∧
    (∀ k m, sb.kind = .entersWithExtraCounters oid k m →
      replacementPairCommutes (.replacement sa) (.replacement sb) = true) ∧
    (∀ k m, k ≠ .plusOnePlusOne → sb.kind = .entersWithCountersSelf oid k m →
      replacementPairCommutes (.replacement sa) (.replacement sb) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hb; simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]
  · intro instIdx hb; simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]
  · intro instIdx ampN hb; simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]
  · intro k m hb; simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb]
  · intro k m hne hb
    have hnb : (CounterKind.plusOnePlusOne != k) = true := by
      cases k <;> first | exact absurd rfl hne | rfl
    simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb, hnb]

/-- CR 616.1g / 702.54a–c: Among CR 616.1g contained `.plusOnePlusOne` counter-putting modifiers,
two additive modifiers commute, two multiplicative modifiers commute, and an additive modifier
(*Hardened Scales* / *Doc Samson*) with a multiplicative modifier (*Doubling Season*) does NOT
commute (pausing for the affected player's CR 616.1 order choice). -/
theorem replacementPairCommutes_bloodthirst_616g_modifiers
    (sa sb : ReplacementSpec) (oid : ObjectId)
    (addA multA addB multB : Nat) (effA effB : Bool)
    (ha : sa.kind = .modifyCountersPut (some oid) (some .plusOnePlusOne) addA multA none none effA)
    (hb : sb.kind = .modifyCountersPut (some oid) (some .plusOnePlusOne) addB multB none none effB) :
    ((multA = 1 ∧ multB = 1) →
      replacementPairCommutes (.replacement sa) (.replacement sb) = true) ∧
    ((addA = 0 ∧ addB = 0) →
      replacementPairCommutes (.replacement sa) (.replacement sb) = true) ∧
    ((addA > 0 ∧ multA = 1 ∧ addB = 0 ∧ multB > 1) →
      replacementPairCommutes (.replacement sa) (.replacement sb) = false) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hmA, hmB⟩
    simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb, hmA, hmB]
  · rintro ⟨haA, haB⟩
    simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb, haA, haB]
  · rintro ⟨haA, hmA, haB, hmB⟩
    have hA0 : (addA == 0) = false := beq_false_of_ne (Nat.ne_of_gt haA)
    have hB1 : (multB == 1) = false := beq_false_of_ne (Nat.ne_of_gt hmB)
    have hsame : (some CounterKind.plusOnePlusOne != some CounterKind.plusOnePlusOne) = false := rfl
    simp [replacementPairCommutes, classifyReplKind, replClassCommutes, ha, hb, hA0, hB1, hsame]

/-! ### 7. CR 122.1a / CR 704.5q — Entering Counter Materialization & Pairwise Counter Annihilation -/

/-- CR 702.54a–c / CR 122.1a: Materializing an entering `CounterBag` containing `n` `+1/+1`
counters onto `Status` sets `status.plusOnePlusOne = n`. -/
theorem status_withCounterBag_bloodthirst (s : Status) (n : Nat) :
    let bag := CounterBag.add (#[] : CounterBag) .plusOnePlusOne n
    (s.withCounterBag bag).plusOnePlusOne = n := by
  dsimp only [Status.withCounterBag, Status.plusOnePlusOne]
  rw [CounterBag.canonical_count, CounterBag.add_count]
  have h0 : CounterBag.count (#[] : CounterBag) .plusOnePlusOne = 0 := rfl
  simp [h0]

/-- CR 704.5q / CR 122.1a / CR 702.54a–c: Pairwise CR 704.5q counter annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters, leaving at least one count at `0`, preserving the exact net Layer 7c P/T offset, and
leaving every other counter kind untouched. -/
theorem status_counterAnnihilation_704_5q_bt (s : Status) :
    let k := Nat.min s.plusOnePlusOne s.minusOneMinusOne
    let s' := (s.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
      .minusOneMinusOne (.removed k)
    s'.plusOnePlusOne = s.plusOnePlusOne - k ∧
    s'.minusOneMinusOne = s.minusOneMinusOne - k ∧
    (s'.plusOnePlusOne = 0 ∨ s'.minusOneMinusOne = 0) ∧
    (s'.plusOnePlusOne : Int) - (s'.minusOneMinusOne : Int) =
      (s.plusOnePlusOne : Int) - (s.minusOneMinusOne : Int) ∧
    (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
      s'.counterCount ck = s.counterCount ck) := by
  intro k s'
  have hne : CounterKind.plusOnePlusOne ≠ CounterKind.minusOneMinusOne := by decide
  have hplus : s'.plusOnePlusOne = s.plusOnePlusOne - k := by
    dsimp only [s', Status.plusOnePlusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [hne, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp
  have hminus : s'.minusOneMinusOne = s.minusOneMinusOne - k := by
    dsimp only [s', Status.minusOneMinusOne, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [↓reduceIte]
    rw [CounterBag.sub_count]
    simp [Ne.symm hne]
  refine ⟨hplus, hminus, ?_, ?_, ?_⟩
  · rw [hplus, hminus]
    by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
    · left
      have hk : k = s.plusOnePlusOne := Nat.min_eq_left hle
      rw [hk, Nat.sub_self]
    · right
      have hk : k = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [hk, Nat.sub_self]
  · rw [hplus, hminus]
    have hle1 : k ≤ s.plusOnePlusOne := Nat.min_le_left _ _
    have hle2 : k ≤ s.minusOneMinusOne := Nat.min_le_right _ _
    omega
  · intro ck h1 h2
    dsimp only [s', Status.counterCount, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [h2, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp only [h1, ↓reduceIte]

end Game

end Mtg.Engine
