import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Layers.ApplyChange
import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesCountedKeywordLayer6
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.LayersLayer6Clean

/-!
# CR 702.112 Renown AST, Cumulativity, Counter, Layer-6 & Designation Core Proofs (`Mtg.Engine.Proofs.RulesRenownLayer6`)

Non-precompiled `Mtg.Engine.GameCore`-tier Tier-B kernel-checked formal proof suite covering the
`GameCore`-tier aspects of **CR 702.112 (Renown)** (subrules **CR 702.112a–c** on the 6 November
2026 Comprehensive Rules, completely off `Mtg.Engine.Game`, `Mtg.Engine.OracleParser`, and
`Mtg.Engine.CardPrint`):

- **CR 702.112a** (AST, `CountedKeyword.renown` & `ParamKeywordTag.counted .renown` canonical
  Oracle name `"renown"` and parsing across lowercase/title forms, `KeywordTag` matching and
  `hasTag` equivalence with `KeywordAbility.hasRenown`, exact `KeywordAbility.expand (.counted .renown n)`
  producing the sole `"When this creature deals combat damage to a player, if it isn't renowned,
  put N +1/+1 counters on it and it becomes renowned."` triggered ability `renownTrigger n` with
  intervening-`"if"` condition `renownInterveningIf`, zero static/activated/special-action/
  additional-cost/alternative-cost/spell-instruction expansions, `usesLookBack = false` per
  CR 603.10, `isAttackTrigger = false` per CR 508.3a, `grouping = .perPlayerInBatch` per
  CR 510.2 / CR 603.2c, `activeZones = #[.battlefield]` per CR 113.6, `effect.targets = .none`
  per CR 115.10a, `limit = .unlimited`, `isManaAbility = false` per CR 605.1b,
  `isManaSpentCastScry = false`, Layer-3 text-change invariance across `CountedKeyword.renown`,
  `KeywordAbility.counted .renown n`, `renownValues`, `renownCount`, `hasRenown`, and empty
  text-change invariance on `renownTrigger n` and `renownInterveningIf` per CR 612.2 / CR 613.1c)
- **CR 702.112c** (cumulative multiplicity of multiple renown instances: `isCumulative = true`,
  `KeywordAbility.add` / `merge` / `mergeAll` preserving multiplicity across identical and distinct
  values, `KeywordAbility.renownCount` and `KeywordAbility.renownValues` additivity,
  `KeywordAbility.expandAll` emitting one `renownTrigger n` per instance, and exact
  `expandedKeywordTriggers` bijection with `renownValues`, including `Renown 0`)
- **CR 122.1b** (absence of renown keyword counters: `CounterKind.grantedKeyword?_ne_renown`,
  `keywordCounterAbilities_renownValues_empty`, `keywordCounterAbilities_hasRenown_false`, and
  `keywordCounterAbilities_renownCount_zero`)
- **CR 101.2 / CR 113.2c / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 702.112a /
  CR 708.2a** (battlefield-only `keywordFunctionsInZone`, `resolveProtectionKeywords`,
  `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState` face-down masking and face-up
  multiplicity, `applyLayer6Removal`, `applyLayer6Entry`, `finalizeLayer6State` CR 101.2
  `cantHaveKeywords` suppression and `.full`-mode trigger preservation, `evalLayer6Fast` vs.
  `evalLayer6` agreement, and `Game.snapshot` / `lkiEventObjectAsGameObject` consistency)
- **CR 702.112b** (core semantics of the `renowned` permanent designation:
  - AST, tagging, default unrenowned status (`Status.default_renowned`, `EventObject.default_renowned`),
    `AstFold`, `AstTransform`, `ExprTransform`, and Layer-3 `HasTextChange` functoriality
    (CR 612.2 / CR 613.1c).
  - Marker identification & LKI consistency (CR 702.112b / CR 113.7a) across `Game.snapshot`,
    `Game.lkiEventObjectAsGameObject`, `EvalExpr.evalObjectPredWith`, `Game.evalObjPredL4`, and
    `EvalExpr.evalConditionWith` for `renownInterveningIf`.
  - Designation state reducer `applyPermanentDesignationEvent` & `Game.applyChange` updating solely
    `status.renowned`, preserving all other fields and objects, and idempotence when already renowned.
  - Persistence until leaving the battlefield (CR 702.112b) across every non-leaving permanent
    event (including counter placement/removal, tapping/untapping, turning face up/down, exert,
    regeneration shields, attachments, pairing, protector changes, and every non-`.renowned`
    designation), phasing out/in (CR 702.26d), transforming/converting (CR 701.27c / CR 701.28c /
    CR 712.15), combat/damage/life/player/turn/cleanup (CR 514.2)/continuous-effect (including
    Layer 1a copy, Layer 2 control change, Layer 6 ability removal)/delayed-trigger events, and
    full `Game.applyChange`.
  - Reset to `status.renowned = false` upon leaving the battlefield or moving to any zone as a new
    object in `materializeMovedObject` and `applyZoneMovedEvent` (CR 702.112b / CR 400.7),
    `status.renowned = false` on newly created objects in `applyZoneCreatedEvent`, and
    `status.renowned = false` on stack copies in `applyStackObjectEvent` (CR 702.112b / CR 707.10).
  - Non-copiability and non-ability semantics (CR 702.112b / CR 613.1a–d,f / CR 613.2 / CR 707.2 /
    CR 708.2): toggling `o.status.renowned` leaves Layer 1 copiable values, face-down masking,
    Layer 2 controller, Layer 3 text changes, clean Layer 4 types/subtypes/supertypes, and clean
    Layer 6 abilities completely invariant; Layer 6 ability removal never clears `status.renowned`).

Generic cumulative `CountedKeyword` Layer-6 lemmas delegate to
`Mtg.Engine.Proofs.RulesCountedKeywordLayer6`.
-/

namespace Mtg.Engine

namespace KeywordAbility

/-- The CR 702.112a intervening-`"if"` condition `"if it isn't renowned"`. -/
def renownInterveningIf : Condition :=
  .not (Condition.thisMatches (.hasDesignation .renowned))

/-- The CR 702.112a triggered ability expanded from `Renown n`:
`"When this creature deals combat damage to a player, if it isn't renowned, put N +1/+1 counters on it and it becomes renowned."` -/
def renownTrigger (n : Nat) : TriggeredAbility :=
  { word := .when
    pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
    grouping := .perPlayerInBatch
    interveningIf? := some renownInterveningIf
    effect := {
      body := .seq #[
        .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n))) .this),
        .permanent (.setDesignation .this .renowned true)
      ] } }

/-- Total number of `Renown N` instances in `ks` (CR 702.112c: each triggers separately). -/
def renownCount (ks : Array KeywordAbility) : Nat :=
  KeywordAbility.countedCount .renown ks

/-- Extract `n` when `tr` is the exact CR 702.112a Renown trigger `renownTrigger n`. -/
def renownTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body, tr.isBackup with
  | .when,
    .damageDealt (.sameAs .this) (.player ⟨.anyPlayer, .any⟩) true false false none none,
    .perPlayerInBatch,
    some (.not (.all conds)),
    [.battlefield], .unlimited, [], [],
    .seq steps, false =>
    match conds.toList, steps.toList with
    | [.exists .this, .forAll .this (.hasDesignation .renowned)],
      [.permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n)) false) .this none),
       .permanent (.setDesignation .this .renowned true)] =>
      some n
    | _, _ => none
  | _, _, _, _, _, _, _, _, _, _ => none

/-- Bridge between production `KeywordAbility.hasRenown` and parametric `hasCounted .renown`. -/
theorem hasRenown_eq_hasCounted (ks : Array KeywordAbility) :
    KeywordAbility.hasRenown ks = KeywordAbility.hasCounted .renown ks := by
  unfold KeywordAbility.hasRenown KeywordAbility.hasCounted
  congr 1
  funext k
  cases k with
  | counted c _ => cases c <;> rfl
  | _ => rfl

/-- Bridge between production `KeywordAbility.renownValues` and parametric `countedValues .renown`. -/
theorem renownValues_eq_countedValues (ks : Array KeywordAbility) :
    KeywordAbility.renownValues ks = KeywordAbility.countedValues .renown ks := by
  unfold KeywordAbility.renownValues KeywordAbility.countedValues KeywordAbility.countedVal?
  congr 1
  funext k
  cases k with
  | counted c _ => cases c <;> rfl
  | _ => rfl

end KeywordAbility

namespace Game

/-- Number of `Renown N` instances currently on `o` in Layer 6 (CR 702.112c). -/
def renownCount (g : Game) (o : GameObject) : Nat :=
  g.countedCount .renown o

/-- Bridge between production `Game.hasRenown` and parametric `Game.hasCounted .renown`. -/
theorem hasRenown_eq_hasCounted (g : Game) (o : GameObject) :
    g.hasRenown o = g.hasCounted .renown o :=
  KeywordAbility.hasRenown_eq_hasCounted (g.currentKeywords o)

/-- Bridge between production `Game.renownValues` and parametric `Game.countedValues .renown`. -/
theorem renownValues_eq_countedValues (g : Game) (o : GameObject) :
    g.renownValues o = g.countedValues .renown o :=
  KeywordAbility.renownValues_eq_countedValues (g.currentKeywords o)

end Game

/-! ### 1. CR 702.112a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

theorem renown_oracleName : CountedKeyword.renown.oracleName = "renown" := rfl

theorem renown_mem_all : CountedKeyword.renown ∈ CountedKeyword.all :=
  CountedKeyword.mem_all .renown

theorem renown_ofOracle? : CountedKeyword.ofOracle? "renown" = some .renown := rfl

theorem renown_isCumulative : CountedKeyword.renown.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

theorem counted_renown_oracleName :
    (ParamKeywordTag.counted .renown).oracleName = "renown" := rfl

theorem counted_renown_ofOracle? :
    ParamKeywordTag.ofOracle? "renown" = some (.counted .renown) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "renown".trimAscii.copy = "renown" :=
    trimAscii_copy_eq_self_of_no_ws "renown" (by decide)
  have hlow : "renown".map Char.toLower = "renown" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

theorem counted_renown_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Renown" = some (.counted .renown) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Renown".trimAscii.copy = "Renown" :=
    trimAscii_copy_eq_self_of_no_ws "Renown" (by decide)
  have hlow : "Renown".map Char.toLower = "renown" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

theorem applyTextChanges_countedKeyword_renown (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.renown = CountedKeyword.renown := rfl

theorem applyTextChanges_renown (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .renown n) =
      KeywordAbility.counted .renown n :=
  applyTextChanges_counted .renown tcs n

theorem applyTextChanges_empty_renownTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.renownTrigger n) =
      KeywordAbility.renownTrigger n := rfl

theorem applyTextChanges_empty_renownInterveningIf :
    HasTextChange.applyTextChanges #[] KeywordAbility.renownInterveningIf =
      KeywordAbility.renownInterveningIf := rfl

end HasTextChange

namespace KeywordAbility

theorem renown_isCumulative (n : Nat) :
    (KeywordAbility.counted .renown n).isCumulative = true := rfl

theorem matchesTag_renown (n : Nat) :
    (KeywordAbility.counted .renown n).matchesTag (.param (.counted .renown)) = true := rfl

theorem matchesTag_renown_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .renown n).matchesTag (.simple sk) = false := rfl

theorem matchesTag_renown_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .renown n).matchesTag (.param pt) = true ↔ pt = .counted .renown :=
  matchesTag_counted_param_iff .renown n pt

theorem matchesTag_eq_param_renown_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .renown)) = true ↔ ∃ n, kw = .counted .renown n :=
  matchesTag_eq_param_counted_iff .renown rfl kw

theorem hasTag_renown_eq_hasRenown (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .renown)) = KeywordAbility.hasRenown ks := by
  rw [hasRenown_eq_hasCounted]
  exact hasTag_counted_eq_hasCounted .renown rfl ks

theorem expand_renown_components (n : Nat) :
    (KeywordAbility.expand (.counted .renown n)).triggeredAbilities = #[renownTrigger n] ∧
    (KeywordAbility.expand (.counted .renown n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .renown n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem expand_renown_pattern_flags_rn (n : Nat) :
    ((KeywordAbility.expand (.counted .renown n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  rw [(expand_renown_components n).1]
  simp [renownTrigger, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

theorem renownTrigger_fields (n : Nat) :
    (renownTrigger n).word = .when ∧
    (renownTrigger n).pattern =
      .damageDealt (.sameAs .this) (.player .any) (combatOnly := true) ∧
    (renownTrigger n).grouping = .perPlayerInBatch ∧
    (renownTrigger n).interveningIf? = some renownInterveningIf ∧
    (renownTrigger n).activeZones = #[.battlefield] ∧
    (renownTrigger n).limit = .unlimited ∧
    (renownTrigger n).effect.targets = .none ∧
    (renownTrigger n).effect.body =
      .seq #[
        .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat n))) .this),
        .permanent (.setDesignation .this .renowned true)
      ] ∧
    (renownTrigger n).onceEachTurn = false ∧
    (renownTrigger n).onceEver = false ∧
    (renownTrigger n).optionalOnceEachTurn = false ∧
    (renownTrigger n).isManaAbility = false ∧
    (renownTrigger n).isManaSpentCastScry = false := by
  have hmana : (renownTrigger n).isManaAbility = false := by
    simp [renownTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

theorem renownTriggerVal?_renownTrigger (n : Nat) :
    renownTriggerVal? (renownTrigger n) = some n := rfl

theorem renownTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    renownTriggerVal? tr = some n ↔ tr = renownTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩, isBak⟩
    unfold renownTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i conds steps hzones hslots hcross
      split at h
      · rename_i k hconds hsteps
        injection h with hnk
        subst hnk
        have hz : zones = #[.battlefield] := Array.ext' hzones
        have hs : slots = #[] := Array.ext' hslots
        have hc : cross = #[] := Array.ext' hcross
        have hcd : conds = #[.exists .this, .forAll .this (.hasDesignation .renowned)] := Array.ext' hconds
        have hst : steps = #[
            .permanent (.modifyCounters (.put .plusOnePlusOne (.const (Int.ofNat k)) false) .this none),
            .permanent (.setDesignation .this .renowned true)] := Array.ext' hsteps
        rw [hz, hs, hc, hcd, hst]
        rfl
      · exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact renownTriggerVal?_renownTrigger n

theorem renownTrigger_injective {n m : Nat}
    (h : renownTrigger n = renownTrigger m) : n = m := by
  have h1 := congrArg renownTriggerVal? h
  simp [renownTriggerVal?_renownTrigger] at h1
  exact h1

theorem renownValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.renownValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.renownValues ks := by
  rw [renownValues_eq_countedValues, renownValues_eq_countedValues]
  exact countedValues_applyTextChanges .renown tcs ks

theorem renownCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.renownCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.renownCount ks :=
  countedCount_applyTextChanges .renown tcs ks

theorem hasRenown_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasRenown (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasRenown ks := by
  rw [hasRenown_eq_hasCounted, hasRenown_eq_hasCounted]
  exact hasCounted_applyTextChanges .renown tcs ks

/-! ### 2. CR 702.112c — Cumulativity & Multiplicity Preservation -/

theorem renownCount_eq_renownValues_size (ks : Array KeywordAbility) :
    KeywordAbility.renownCount ks = (KeywordAbility.renownValues ks).size := by
  rw [renownValues_eq_countedValues]
  exact countedCount_eq_countedValues_size .renown ks

theorem hasRenown_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasRenown ks = true ↔ ∃ n, KeywordAbility.counted .renown n ∈ ks := by
  rw [hasRenown_eq_hasCounted]
  exact hasCounted_iff_exists_mem .renown ks

theorem renownCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.renownCount ks ↔ KeywordAbility.hasRenown ks = true := by
  rw [hasRenown_eq_hasCounted]
  exact countedCount_pos_iff .renown ks

theorem add_renown (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .renown n) = ks.push (.counted .renown n) :=
  add_counted .renown rfl ks n

theorem renownValues_add_renown (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.renownValues (KeywordAbility.add ks (.counted .renown n)) =
      (KeywordAbility.renownValues ks).push n := by
  rw [renownValues_eq_countedValues, renownValues_eq_countedValues]
  exact countedValues_add_counted .renown rfl ks n

theorem renownValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.renownValues (KeywordAbility.add ks k) =
      match k with
      | .counted .renown n => (KeywordAbility.renownValues ks).push n
      | _ => KeywordAbility.renownValues ks := by
  rw [renownValues_eq_countedValues, renownValues_eq_countedValues]
  rw [countedValues_add .renown rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem renownCount_add_renown (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.renownCount (KeywordAbility.add ks (.counted .renown n)) =
      KeywordAbility.renownCount ks + 1 :=
  countedCount_add_counted .renown rfl ks n

theorem renownCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.renownCount (KeywordAbility.add ks k) =
      KeywordAbility.renownCount ks + match k with | .counted .renown _ => 1 | _ => 0 := by
  change KeywordAbility.countedCount .renown (KeywordAbility.add ks k) = _
  rw [countedCount_add .renown rfl]
  cases k with
  | counted c n => cases c <;> rfl
  | _ => rfl

theorem merge_renown_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .renown n] #[.counted .renown m] =
      #[.counted .renown n, .counted .renown m] :=
  merge_counted_preserves_multiplicity .renown rfl n m

theorem renownValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.renownValues (KeywordAbility.merge a b) =
      KeywordAbility.renownValues a ++ KeywordAbility.renownValues b := by
  rw [renownValues_eq_countedValues, renownValues_eq_countedValues, renownValues_eq_countedValues]
  exact countedValues_merge .renown rfl a b

theorem merge_hasRenown_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasRenown (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasRenown a = true ∨ KeywordAbility.hasRenown b = true := by
  rw [hasRenown_eq_hasCounted, hasRenown_eq_hasCounted, hasRenown_eq_hasCounted]
  exact merge_hasCounted_iff .renown rfl a b

theorem renownCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.renownCount (KeywordAbility.merge a b) =
      KeywordAbility.renownCount a + KeywordAbility.renownCount b :=
  countedCount_merge .renown rfl a b

theorem renownCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.renownCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.renownCount ks) 0 :=
  countedCount_mergeAll .renown rfl kss

theorem expandAll_append_triggeredAbilities_rn (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities :=
  expandAll_append_triggeredAbilities a b

theorem expandAll_push_renown_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .renown n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (renownTrigger n) :=
  expandAll_push_counted_triggeredAbilities .renown renownTrigger (fun _ => rfl) ks n

theorem expandAll_replicate_renown_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .renown n))).triggeredAbilities =
      Array.replicate k (renownTrigger n) :=
  expandAll_replicate_counted_triggeredAbilities .renown renownTrigger (fun _ => rfl) k n

theorem expandAll_map_renown_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .renown))).triggeredAbilities =
      ns.map renownTrigger :=
  expandAll_map_counted_triggeredAbilities .renown renownTrigger (fun _ => rfl) ns

end KeywordAbility

namespace EventObject

theorem hasRenown_iff_mem (eo : EventObject) :
    KeywordAbility.hasRenown eo.keywords = true ↔ ∃ n, KeywordAbility.counted .renown n ∈ eo.keywords :=
  KeywordAbility.hasRenown_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Renown Keyword Counters -/

namespace CounterKind

theorem grantedKeyword?_ne_renown (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .renown n) :=
  CounterKind.grantedKeyword?_ne_counted ck .renown n

end CounterKind

namespace Game

theorem keywordCounterAbilities_renownValues_empty (o : GameObject) :
    KeywordAbility.renownValues (Game.keywordCounterAbilities o) = #[] := by
  rw [KeywordAbility.renownValues_eq_countedValues]
  exact keywordCounterAbilities_countedValues_empty .renown rfl o

theorem keywordCounterAbilities_hasRenown_false (o : GameObject) :
    KeywordAbility.hasRenown (Game.keywordCounterAbilities o) = false := by
  rw [KeywordAbility.hasRenown_eq_hasCounted]
  exact keywordCounterAbilities_hasCounted_false .renown rfl o

theorem keywordCounterAbilities_renownCount_zero (o : GameObject) :
    KeywordAbility.renownCount (Game.keywordCounterAbilities o) = 0 :=
  keywordCounterAbilities_countedCount_zero .renown rfl o

/-! ### 4. Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

theorem keywordFunctionsInZone_renown (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .renown n) = (zk == .battlefield) := by
  cases zk <;> rfl

theorem expandedKeywordTriggers_renown_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .renown n] =
      (KeywordAbility.expand (.counted .renown n)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_renown_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .renown n, .counted .renown m] =
      (KeywordAbility.expand (.counted .renown n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .renown m)).triggeredAbilities := rfl

theorem expandedKeywordTriggers_append_rn (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b :=
  expandedKeywordTriggers_append_counted a b

theorem expandedKeywordTriggers_push_renown (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .renown n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.renownTrigger n) :=
  expandedKeywordTriggers_push_counted .renown KeywordAbility.renownTrigger (fun _ => rfl) ks n

theorem expandedKeywordTriggers_renown_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .renown n)) =
      Array.replicate k (KeywordAbility.renownTrigger n) :=
  expandedKeywordTriggers_counted_replicate .renown KeywordAbility.renownTrigger (fun _ => rfl) k n

theorem expandedKeywordTriggers_renown_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .renown)) =
      ns.map KeywordAbility.renownTrigger :=
  expandedKeywordTriggers_counted_map .renown KeywordAbility.renownTrigger (fun _ => rfl) ns

private theorem expand_nonRenown_renownTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .renown n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.renownTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk => cases mk <;> rfl
    | playtest pk => cases pk <;> rfl
    | _ => rfl
  | playtest pk => cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | renown => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

theorem expandedKeywordTriggers_filterMap_renownTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.renownTriggerVal? =
      KeywordAbility.renownValues ks := by
  rw [KeywordAbility.renownValues_eq_countedValues]
  exact expandedKeywordTriggers_filterMap_countedTriggerVal? .renown KeywordAbility.renownTrigger
    KeywordAbility.renownTriggerVal? (fun _ => rfl) KeywordAbility.renownTriggerVal?_renownTrigger
    expand_nonRenown_renownTriggerVal?_empty ks

theorem mem_expandedKeywordTriggers_renown_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .renown n ∈ ks) :
    KeywordAbility.renownTrigger n ∈ expandedKeywordTriggers ks :=
  mem_expandedKeywordTriggers_counted_of_mem .renown KeywordAbility.renownTrigger
    KeywordAbility.renownTriggerVal? (fun _ => rfl) KeywordAbility.renownTriggerVal?_renownTrigger
    KeywordAbility.renownTriggerVal?_eq_some_iff expand_nonRenown_renownTriggerVal?_empty hmem

theorem resolveProtectionKeywords_renownValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.renownValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.renownValues ks := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  exact resolveProtectionKeywords_countedValues .renown src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_renownCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.renownCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.renownCount ks :=
  resolveProtectionKeywords_countedCount .renown src ks dropUnchosen cmdId?

theorem resolveProtectionKeywords_hasRenown (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasRenown (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasRenown ks := by
  rw [KeywordAbility.hasRenown_eq_hasCounted, KeywordAbility.hasRenown_eq_hasCounted]
  exact resolveProtectionKeywords_hasCounted .renown src ks dropUnchosen cmdId?

theorem baseKeywordsWithCounters_lki_renownValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.renownValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.renownValues o.printed.keywords := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  exact baseKeywordsWithCounters_lki_countedValues .renown g o hlki

theorem baseKeywordsWithCounters_faceDown_renownValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.renownValues (g.baseKeywordsWithCounters o) = #[] := by
  rw [KeywordAbility.renownValues_eq_countedValues]
  exact baseKeywordsWithCounters_faceDown_countedValues_empty .renown rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceDown_no_renown (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasRenown (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.renownCount (g.baseKeywordsWithCounters o) = 0 := by
  rw [KeywordAbility.hasRenown_eq_hasCounted]
  exact baseKeywordsWithCounters_faceDown_no_counted .renown rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_renownValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.renownValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.renownValues (g.baseCard o).keywords := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  exact baseKeywordsWithCounters_faceUp_countedValues .renown rfl g o hlki hfd

theorem baseKeywordsWithCounters_faceUp_renownCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.renownCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.renownCount (g.baseCard o).keywords ∧
    KeywordAbility.hasRenown (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasRenown (g.baseCard o).keywords := by
  rw [KeywordAbility.hasRenown_eq_hasCounted, KeywordAbility.hasRenown_eq_hasCounted]
  exact baseKeywordsWithCounters_faceUp_countedCount_and_has .renown rfl g o hlki hfd

theorem renownValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.renownValues o = KeywordAbility.renownValues o.printed.keywords := by
  rw [Game.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  exact countedValues_lkiSnapshot .renown g o hlki

theorem hasRenown_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasRenown o = KeywordAbility.hasRenown o.printed.keywords ∧
    g.renownCount o = KeywordAbility.renownCount o.printed.keywords := by
  rw [Game.hasRenown_eq_hasCounted, KeywordAbility.hasRenown_eq_hasCounted]
  exact hasCounted_and_count_lkiSnapshot .renown g o hlki

theorem renownValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.renownValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.renownValues eo.keywords := by
  rw [Game.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  exact countedValues_lkiEventObjectAsGameObject .renown rfl g eo

theorem hasRenown_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasRenown (lkiEventObjectAsGameObject eo) = KeywordAbility.hasRenown eo.keywords ∧
    g.renownCount (lkiEventObjectAsGameObject eo) = KeywordAbility.renownCount eo.keywords := by
  rw [Game.hasRenown_eq_hasCounted, KeywordAbility.hasRenown_eq_hasCounted]
  exact hasCounted_and_count_lkiEventObjectAsGameObject .renown rfl g eo

theorem mkLayer6InitState_masked_no_renown (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.renownValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasRenown
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.renownCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.hasRenown_eq_hasCounted]
  exact mkLayer6InitState_masked_no_counted .renown mode trackKw o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem mkLayer6InitState_faceUp_renown (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.renownValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.renownValues bc.keywords ∧
    KeywordAbility.renownCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.renownCount bc.keywords ∧
    KeywordAbility.hasRenown
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasRenown bc.keywords := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues,
    KeywordAbility.hasRenown_eq_hasCounted, KeywordAbility.hasRenown_eq_hasCounted]
  exact mkLayer6InitState_faceUp_counted .renown mode trackKw hnotStat o bc oTcs intrinsicLandMana
    mappedOwnStatics initBaseTs

theorem applyLayer6Removal_all_no_renown (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.renownValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasRenown (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.renownCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.hasRenown_eq_hasCounted]
  exact applyLayer6Removal_all_no_counted .renown trackKw isOnBf st

theorem applyLayer6Removal_loseIndestructible_preserves_renown (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.renownValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.renownValues st.kw := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  exact applyLayer6Removal_loseIndestructible_preserves_counted .renown trackKw isOnBf st

theorem applyLayer6Removal_loseKeywords_renownValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.renownValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.renownValues st.kw).filter (fun n => !ks.contains (.counted .renown n)) := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  exact applyLayer6Removal_loseKeywords_countedValues .renown isOnBf ks st

theorem applyLayer6Removal_loseKeywords_preserves_renown (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasRenown ks = false) :
    KeywordAbility.renownValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.renownValues st.kw := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues]
  rw [KeywordAbility.hasRenown_eq_hasCounted] at hno
  exact applyLayer6Removal_loseKeywords_preserves_counted .renown trackKw isOnBf ks st hno

theorem applyLayer6Removal_renownCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.renownCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.renownCount st.kw :=
  applyLayer6Removal_countedCount_le .renown trackKw isOnBf rem st

theorem applyLayer6Entry_hasRenown_of_addRenown (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasRenown e.addKw = true) :
    KeywordAbility.hasRenown (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  rw [KeywordAbility.hasRenown_eq_hasCounted] at hadd ⊢
  exact applyLayer6Entry_hasCounted_of_addCounted .renown rfl mode isOnBf tsOf cur e hadd

theorem applyLayer6Entry_renown_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.renownValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.renownValues cur.kw ++ KeywordAbility.renownValues e.addKw ∧
    KeywordAbility.renownCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.renownCount cur.kw + KeywordAbility.renownCount e.addKw := by
  rw [KeywordAbility.renownValues_eq_countedValues, KeywordAbility.renownValues_eq_countedValues,
    KeywordAbility.renownValues_eq_countedValues]
  exact applyLayer6Entry_counted_of_no_removal .renown rfl mode isOnBf tsOf cur e hrem

theorem finalizeLayer6State_renownCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.renownCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.renownCount st.kw :=
  finalizeLayer6State_countedCount_le .renown g mode trackKw o bc oTcs intrinsicLandMana
    peerStaticsOf? st

theorem finalizeLayer6State_full_renown_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .renown n ∈ fin.kw →
      KeywordAbility.renownTrigger n ∈ fin.triggers :=
  finalizeLayer6State_full_counted_triggers .renown KeywordAbility.renownTrigger
    KeywordAbility.renownTriggerVal? (fun _ => rfl) KeywordAbility.renownTriggerVal?_renownTrigger
    KeywordAbility.renownTriggerVal?_eq_some_iff expand_nonRenown_renownTriggerVal?_empty
    g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem finalizeLayer6State_full_renownTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.renownCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.renownTriggerVal?).size :=
  finalizeLayer6State_full_countedTriggerVals_ge .renown KeywordAbility.renownTrigger
    KeywordAbility.renownTriggerVal? (fun _ => rfl) KeywordAbility.renownTriggerVal?_renownTrigger
    expand_nonRenown_renownTriggerVal?_empty g o bc oTcs intrinsicLandMana peerStaticsOf? st

theorem evalLayer6Fast_hasRenown_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasRenown (g.evalLayer6Fast o).kw =
      KeywordAbility.hasRenown (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasRenown (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_renownValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.renownValues (g.evalLayer6Fast o).kw =
      KeywordAbility.renownValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.renownValues (g.evalLayer6Fast_kw o)

theorem evalLayer6Fast_renownCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.renownCount (g.evalLayer6Fast o).kw =
      KeywordAbility.renownCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.renownCount (g.evalLayer6Fast_kw o)

theorem triggeredAbilities_eq_evalLayer6_renown (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

theorem snapshot_hasRenown_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasRenown (g.snapshot o).keywords =
      KeywordAbility.hasRenown (g.evalLayer6Fast o).kw := rfl

theorem snapshot_hasRenown_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasRenown (g.snapshot o).keywords =
      KeywordAbility.hasRenown (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasRenown_eq_evalLayer6 g o

theorem snapshot_renownValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.renownValues (g.snapshot o).keywords =
      KeywordAbility.renownValues (g.evalLayer6Fast o).kw := rfl

theorem snapshot_renownValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.renownValues (g.snapshot o).keywords =
      KeywordAbility.renownValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_renownValues_eq_evalLayer6 g o

theorem snapshot_renownCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.renownCount (g.snapshot o).keywords =
      KeywordAbility.renownCount (g.evalLayer6Fast o).kw := rfl

theorem snapshot_renownCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.renownCount (g.snapshot o).keywords =
      KeywordAbility.renownCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_renownCount_eq_evalLayer6 g o

theorem snapshot_triggeredAbilities_eq_evalLayer6_renown (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game

/-! ### 5. CR 702.112b — `renowned` Designation AST, Marker Identification, Reducers, Persistence, Zone-Change Reset & Non-Copiability -/

theorem PermanentDesignation.renowned_tag :
    PermanentDesignation.renowned.tag = .renowned := rfl

theorem PermanentDesignation.tag_eq_renowned_iff (d : PermanentDesignation) :
    d.tag = .renowned ↔ d = .renowned := by
  cases d <;> simp [PermanentDesignation.tag]

theorem Status.default_renowned :
    ({} : Status).renowned = false := rfl

theorem Status.withCounterBag_renowned (s : Status) (bag : CounterBag) :
    (s.withCounterBag bag).renowned = s.renowned := rfl

theorem EventObject.default_renowned :
    ({} : EventObject).renowned = false := rfl

/-- CR 702.112b / CR 612.2 / CR 613.1c: Layer-3 text changes map functorially into the
target object expression of `PermanentOp.setDesignation objs .renowned value`, preserving
the `.renowned` tag and boolean flag. -/
theorem setDesignation_renowned_applyTextChanges (tcs : Array TextChange)
    (objs : ObjectExpr) (value : Bool) :
    HasTextChange.applyTextChanges tcs (PermanentOp.setDesignation objs .renowned value) =
      PermanentOp.setDesignation (HasTextChange.applyTextChanges tcs objs) .renowned value := by
  change (if tcs.isEmpty then PermanentOp.setDesignation objs .renowned value
          else PermanentOp.setDesignation (HasTextChange.applyTextChanges tcs objs) .renowned value) = _
  split
  · rename_i hemp
    have htcs : tcs = #[] := Array.isEmpty_iff.mp hemp
    subst htcs
    rfl
  · rfl

theorem setDesignation_renowned_applyTextChanges_empty (objs : ObjectExpr) (value : Bool) :
    HasTextChange.applyTextChanges #[] (PermanentOp.setDesignation objs .renowned value) =
      PermanentOp.setDesignation objs .renowned value := rfl

theorem hasDesignation_renowned_applyTextChanges_empty :
    HasTextChange.applyTextChanges #[] (ObjectPred.hasDesignation .renowned) =
      ObjectPred.hasDesignation .renowned := rfl

theorem mapPermanentOp_setDesignation_renowned (tr : AstTransform)
    (objs : ObjectExpr) (value : Bool) :
    tr.mapPermanentOp (.setDesignation objs .renowned value) =
      .setDesignation (tr.expr.mapObjectExpr objs) .renowned value := rfl

theorem foldPermanentOp_setDesignation_renowned {α : Type} (f : AstFold α) (acc : α)
    (objs : ObjectExpr) (value : Bool) :
    f.foldPermanentOp acc (.setDesignation objs .renowned value) =
      f.expr.foldObjectExpr acc objs := rfl

theorem mapObjectPred_hasDesignation_renowned (tr : ExprTransform) :
    tr.mapObjectPred (.hasDesignation .renowned) =
      tr.onObjectPred (.hasDesignation .renowned) := by
  rw [ExprTransform.mapObjectPred.eq_def]
  rfl

namespace Game

/-- CR 702.112b / CR 113.7a: `Game.snapshot` preserves `status.renowned` verbatim in
`EventObject.renowned`. -/
theorem snapshot_renowned (g : Game) (o : GameObject) :
    (g.snapshot o).renowned = o.status.renowned := rfl

/-- CR 702.112b / CR 113.7a: Reconstructing an LKI `GameObject` from an `EventObject`
preserves `renowned`. -/
theorem lkiEventObjectAsGameObject_renowned (eo : EventObject) (prepared : Option Bool := none) :
    (Game.lkiEventObjectAsGameObject eo prepared).status.renowned = eo.renowned := rfl

/-- CR 702.112b / CR 113.7a: Round-tripping through `Game.snapshot` and
`Game.lkiEventObjectAsGameObject` preserves `status.renowned`. -/
theorem lkiEventObjectAsGameObject_snapshot_renowned (g : Game) (o : GameObject)
    (prepared : Option Bool := none) :
    (Game.lkiEventObjectAsGameObject (g.snapshot o) prepared).status.renowned =
      o.status.renowned := rfl

/-- CR 702.112b: In Layer 4 static-predicate evaluation, `ObjectPred.hasDesignation .renowned`
identifies a candidate permanent strictly by `cand.status.renowned`. -/
theorem evalObjPredL4_hasDesignation_renowned (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (cand : GameObject) (candL4 : Array CardType × Array CardSubtype × Array Supertype) :
    g.evalObjPredL4 src srcCtrl cand candL4 (.hasDesignation .renowned) =
      cand.status.renowned := by
  unfold evalObjPredL4 evalObjPredL4With
  rfl

end Game

namespace EvalExpr

/-- CR 702.112b: On a live object view, `ObjectPred.hasDesignation .renowned` evaluates to
`o.status.renowned`. -/
theorem evalObjectPredWith_hasDesignation_renowned_live (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.live o) (.hasDesignation .renowned) hoist =
      o.status.renowned :=
  evalObjectPredWith_hasDesignation_renowned ops g env (.live o) hoist

/-- CR 702.112b / CR 113.7a: On an LKI snapshot view, `ObjectPred.hasDesignation .renowned`
evaluates to `eo.renowned`. -/
theorem evalObjectPredWith_hasDesignation_renowned_lki (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (eo : EventObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.lki eo) (.hasDesignation .renowned) hoist =
      eo.renowned :=
  evalObjectPredWith_hasDesignation_renowned ops g env (.lki eo) hoist

/-- CR 702.112b / CR 113.7a: Evaluating `.hasDesignation .renowned` on `g.snapshot o` agrees
with live `o.status.renowned`. -/
theorem evalObjectPredWith_hasDesignation_renowned_snapshot (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hoist : HoistedPredCtx := {}) :
    evalObjectPredWith ops g env (.lki (g.snapshot o)) (.hasDesignation .renowned) hoist =
      o.status.renowned :=
  evalObjectPredWith_hasDesignation_renowned ops g env (.lki (g.snapshot o)) hoist

private theorem array_attach_all_pair_rn {α : Type} (a b : α)
    (f : { x : α // x ∈ #[a, b] } → Bool) :
    #[a, b].attach.all f = (f ⟨a, by simp⟩ && f ⟨b, by simp⟩) := by
  simp [Array.attach, Array.attachWith]

/-- CR 702.112a–b: When `.this` resolves to a live object `o`,
`Condition.thisMatches (.hasDesignation .renowned)` evaluates to `o.status.renowned`, and
`renownInterveningIf` evaluates to `!o.status.renowned`. -/
theorem evalConditionWith_renownInterveningIf_live (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (o : GameObject) (hthis : resolveRefViewsWith ops g env .this = #[.live o]) :
    evalConditionWith ops g env KeywordAbility.renownInterveningIf = !o.status.renowned := by
  unfold KeywordAbility.renownInterveningIf
  rw [evalConditionWith.eq_def]
  dsimp only
  congr 1
  unfold Condition.thisMatches
  rw [evalConditionWith.eq_def]
  dsimp only
  rw [array_attach_all_pair_rn]
  have h1 : evalConditionWith ops g env (.exists .this) = true := by
    rw [evalConditionWith.eq_def]
    simp [evalObjectsWith_this, hthis]
  have h2 : evalConditionWith ops g env (.forAll .this (.hasDesignation .renowned)) =
      o.status.renowned := by
    rw [evalConditionWith.eq_def]
    simp only [evalObjectsWith_this, hthis]
    have hem : (#[ObjectView.live o]).isEmpty = false := rfl
    have hall : ∀ (p : ObjectView → Bool), (#[ObjectView.live o]).all p = p (.live o) := fun p => by
      simp
    rw [hem, hall]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalObjectPredWith_hasDesignation_renowned_live ops g env o _
  rw [h1, h2]
  simp

/-- CR 702.112a–b / CR 113.7a: When `.this` resolves to an LKI snapshot `eo`,
`renownInterveningIf` evaluates to `!eo.renowned`. -/
theorem evalConditionWith_renownInterveningIf_lki (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (eo : EventObject) (hthis : resolveRefViewsWith ops g env .this = #[.lki eo]) :
    evalConditionWith ops g env KeywordAbility.renownInterveningIf = !eo.renowned := by
  unfold KeywordAbility.renownInterveningIf
  rw [evalConditionWith.eq_def]
  dsimp only
  congr 1
  unfold Condition.thisMatches
  rw [evalConditionWith.eq_def]
  dsimp only
  rw [array_attach_all_pair_rn]
  have h1 : evalConditionWith ops g env (.exists .this) = true := by
    rw [evalConditionWith.eq_def]
    simp [evalObjectsWith_this, hthis]
  have h2 : evalConditionWith ops g env (.forAll .this (.hasDesignation .renowned)) =
      eo.renowned := by
    rw [evalConditionWith.eq_def]
    simp only [evalObjectsWith_this, hthis]
    have hem : (#[ObjectView.lki eo]).isEmpty = false := rfl
    have hall : ∀ (p : ObjectView → Bool), (#[ObjectView.lki eo]).all p = p (.lki eo) := fun p => by
      simp
    rw [hem, hall]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact evalObjectPredWith_hasDesignation_renowned_lki ops g env eo _
  rw [h1, h2]
  simp

end EvalExpr

namespace Game

/-! #### Designation State Reducer (`applyPermanentDesignationEvent` & `applyChange`) (CR 702.112a–b) -/

/-- CR 702.112b: When `object.id` is not present in `g`, applying a `.renowned`
designation event leaves `g` unchanged. -/
theorem applyPermanentDesignationEvent_renowned_none (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat)
    (hnone : findEventObjectIdx? g eo.id = none) :
    g.applyPermanentDesignationEvent eo .renowned gained evIdx? = g := by
  rw [applyPermanentDesignationEvent_renowned]
  split
  · rename_i i h
    rw [hnone] at h
    cases h
  · rfl

/-- CR 702.112a–b: When `findEventObjectIdx? g eo.id = some i`, applying a `.renowned`
designation event preserves `g.objects.size`, sets `status.renowned := gained` at index `i`
without changing any other field of `g.objects[i]`, and leaves every other object `k ≠ i`
unchanged. -/
theorem applyPermanentDesignationEvent_renowned_some (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyPermanentDesignationEvent eo .renowned gained evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      g'.objects[i]'hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := gained } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i → g'.objects[k]'hk' = g.objects[k]'hk) := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have heq : g.applyPermanentDesignationEvent eo .renowned gained evIdx? =
      g.setObjectAt i
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := gained } }
        hi rfl rfl := by
    rw [applyPermanentDesignationEvent_renowned]
    split
    · rename_i j h
      rw [hidx] at h
      cases h
      rfl
    · rename_i h
      rw [hidx] at h
      cases h
  dsimp only
  rw [heq]
  have hsz : (g.setObjectAt i
      { g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := gained } }
      hi rfl rfl).objects.size = g.objects.size := by
    simp [setObjectAt]
  refine ⟨hsz, ⟨by omega, ?_⟩, fun k hk hk' hne => ?_⟩
  · simp [setObjectAt]
  · simp [setObjectAt, Array.getElem_set, Ne.symm hne]

/-- CR 702.112a: Setting `status.renowned := true` via `applyPermanentDesignationEvent`
sets `(g'.objects[i]).status.renowned = true`. -/
theorem applyPermanentDesignationEvent_renowned_sets_true (g : Game) (eo : EventObject)
    (evIdx? : Option Nat) (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyPermanentDesignationEvent eo .renowned true evIdx?
    ∃ (hi' : i < g'.objects.size), (g'.objects[i]'hi').status.renowned = true := by
  rcases applyPermanentDesignationEvent_renowned_some g eo true evIdx? i hidx with ⟨_, ⟨hi', hoi⟩, _⟩
  exact ⟨hi', by simp [hoi]⟩

/-- CR 702.112b: Applying `PermanentEvent.designation eo .renowned true` to an object that is
already renowned leaves its `GameObject` record identical (idempotence). -/
theorem applyPermanentDesignationEvent_renowned_already_true (g : Game) (eo : EventObject)
    (evIdx? : Option Nat) (i : Nat) (hidx : findEventObjectIdx? g eo.id = some i)
    (halready : (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hidx)).status.renowned = true) :
    (g.applyPermanentDesignationEvent eo .renowned true evIdx?).objects = g.objects := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
  have heq : g.applyPermanentDesignationEvent eo .renowned true evIdx? =
      g.setObjectAt i
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := true } }
        hi rfl rfl := by
    rw [applyPermanentDesignationEvent_renowned]
    split
    · rename_i j h
      rw [hidx] at h
      cases h
      rfl
    · rename_i h
      rw [hidx] at h
      cases h
  rw [heq]
  have hst : ({ (g.objects[i]'hi).status with renowned := true } : Status) = (g.objects[i]'hi).status := by
    cases hs : (g.objects[i]'hi).status
    simp only [hs] at halready
    subst halready
    rfl
  have hobj : ({ g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := true } } : GameObject) =
      g.objects[i]'hi := by
    rw [hst]
  simp only [setObjectAt, hobj, Array.set_getElem_self]

/-- CR 702.112a–b: Through full `Game.applyChange`, recording a `.renowned` designation
event updates `status.renowned := gained` at index `i`, preserves `objects.size`, and leaves
every other object `k ≠ i` unchanged. -/
theorem applyChange_permanent_designation_renowned_some (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (i : Nat)
    (hidx : findEventObjectIdx? g eo.id = some i) :
    let g' := g.applyChange (.rules (.permanent (.designation eo .renowned gained))) evIdx?
    have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hidx
    g'.objects.size = g.objects.size ∧
    (∃ (hi' : i < g'.objects.size),
      g'.objects[i]'hi' =
        { g.objects[i]'hi with status := { (g.objects[i]'hi).status with renowned := gained } }) ∧
    (∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < g'.objects.size),
      k ≠ i → g'.objects[k]'hk' = g.objects[k]'hk) := by
  simpa only [applyChange_permanent_designation_renowned] using
    applyPermanentDesignationEvent_renowned_some g eo gained evIdx? i hidx

theorem applyChange_permanent_designation_renowned_none (g : Game) (eo : EventObject)
    (gained : Bool) (evIdx? : Option Nat) (hnone : findEventObjectIdx? g eo.id = none) :
    g.applyChange (.rules (.permanent (.designation eo .renowned gained))) evIdx? = g := by
  rw [applyChange_permanent_designation_renowned]
  exact applyPermanentDesignationEvent_renowned_none g eo gained evIdx? hnone

/-! #### Persistence Until Leaving the Battlefield (CR 702.112b; CR 702.26d on phasing; CR 701.27c / CR 701.28c / CR 712.15 on transforming/converting) -/

/-- Helper predicate: `g2` has the same `objects.size` as `g1` and preserves every object's
`id`, `zone`, and `status.renowned`. -/
def PreservesRenowned (g1 g2 : Game) : Prop :=
  g2.objects.size = g1.objects.size ∧
  ∀ (k : Nat) (hk1 : k < g1.objects.size) (hk2 : k < g2.objects.size),
    (g2.objects[k]'hk2).id = (g1.objects[k]'hk1).id ∧
    (g2.objects[k]'hk2).zone = (g1.objects[k]'hk1).zone ∧
    (g2.objects[k]'hk2).status.renowned = (g1.objects[k]'hk1).status.renowned

theorem PreservesRenowned.refl (g : Game) : PreservesRenowned g g :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem PreservesRenowned.trans {g1 g2 g3 : Game}
    (h12 : PreservesRenowned g1 g2) (h23 : PreservesRenowned g2 g3) :
    PreservesRenowned g1 g3 := by
  refine ⟨h23.1.trans h12.1, fun k hk1 hk3 => ?_⟩
  have hk2 : k < g2.objects.size := by rw [h12.1]; exact hk1
  rcases h12.2 k hk1 hk2 with ⟨hi1, hz1, hr1⟩
  rcases h23.2 k hk2 hk3 with ⟨hi2, hz2, hr2⟩
  exact ⟨hi2.trans hi1, hz2.trans hz1, hr2.trans hr1⟩

theorem PreservesRenowned.of_objects_eq {g1 g2 : Game} (h : g2.objects = g1.objects) :
    PreservesRenowned g1 g2 := by
  refine ⟨by rw [h], fun k hk1 hk2 => ?_⟩
  simp only [h]
  exact ⟨trivial, trivial, trivial⟩

private theorem preservesRenowned_setObjectAt {g : Game} {i : Nat} {o' : GameObject}
    {hi : i < g.objects.size} {hid : g.objects[i].id = o'.id}
    {hzone : g.objects[i].zone = o'.zone}
    (hren : o'.status.renowned = g.objects[i].status.renowned) :
    PreservesRenowned g (g.setObjectAt i o' hi hid hzone) := by
  refine ⟨by simp [setObjectAt], fun k hk1 hk2 => ?_⟩
  simp only [setObjectAt, Array.getElem_set]
  split
  · rename_i heq
    subst heq
    exact ⟨hid.symm, hzone.symm, hren⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem preservesRenowned_foldl {α : Type} (xs : List α) (f : Game → α → Game)
    (hf : ∀ (acc : Game) (x : α), PreservesRenowned acc (f acc x)) (init : Game) :
    PreservesRenowned init (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact PreservesRenowned.refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (hf init x).trans (ih (f init x))

/-- CR 702.112b (and CR 702.26d on `.phasedOut` / `.phasedIn`, since phasing does not
change zones): Tapping/untapping and phasing out/in preserve `status.renowned` on every object. -/
theorem applyPermanentTapPhaseEvent_preserves_renowned (g : Game) (e : PermanentEvent) :
    PreservesRenowned g (g.applyPermanentTapPhaseEvent e) := by
  unfold applyPermanentTapPhaseEvent
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | _ => exact PreservesRenowned.refl g

/-- CR 702.112b (and CR 701.27c / CR 701.28c / CR 712.15 on `.transformed`, since
transforming/converting does not make the permanent a new object): Transforming/converting,
turning face up or face down, noting a mana type, and choosing a copy name all preserve
`status.renowned` on every object. -/
theorem applyPermanentFaceEvent_preserves_renowned (g : Game) (e : PermanentEvent) :
    PreservesRenowned g (g.applyPermanentFaceEvent e) := by
  unfold applyPermanentFaceEvent
  cases e with
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _ | chosenCopyName _ _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | _ => exact PreservesRenowned.refl g

/-- CR 702.112b: Exerting, clearing exert, and adding/consuming/clearing regeneration shields
preserve `status.renowned` on every object. -/
theorem applyPermanentExertRegenEvent_preserves_renowned (g : Game) (e : PermanentEvent) :
    PreservesRenowned g (g.applyPermanentExertRegenEvent e) := by
  unfold applyPermanentExertRegenEvent
  cases e with
  | exerted _ _ | exertCleared _ _ | regenerationShieldAdded _ | regenerationShieldConsumed _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | regenerationShieldsCleared ids =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesRenowned_foldl ids.toList _ (fun acc id => ?_) g
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl acc
  | _ => exact PreservesRenowned.refl g

theorem applyPermanentFaceExertEvent_preserves_renowned (g : Game) (e : PermanentEvent) :
    PreservesRenowned g (g.applyPermanentFaceExertEvent e) := by
  unfold applyPermanentFaceExertEvent
  cases e with
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _ | chosenCopyName _ _ =>
    exact applyPermanentFaceEvent_preserves_renowned g _
  | exerted _ _ | exertCleared _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _ | regenerationShieldsCleared _ =>
    exact applyPermanentExertRegenEvent_preserves_renowned g _
  | _ => exact PreservesRenowned.refl g

/-- CR 702.112b: Putting or removing counters on permanents or players (including removing
all `+1/+1` counters or CR 704.5q counter annihilation, or placing external `+1/+1` counters
on a non-renowned permanent) preserves `status.renowned` on every object. -/
theorem applyPermanentCounterEvent_preserves_renowned (g : Game) (target : CounterTarget)
    (kind : CounterKind) (delta : CounterDelta) (evIdx? : Option Nat) :
    PreservesRenowned g (g.applyPermanentCounterEvent target kind delta evIdx?) := by
  unfold applyPermanentCounterEvent
  cases target with
  | player p =>
    apply PreservesRenowned.of_objects_eq
    have hpl : ∀ (f : (h : p.idx < g.players.size) → Array Player),
        (if h : p.idx < g.players.size then { g with players := f h } else g).objects = g.objects := by
      intro f
      by_cases h : p.idx < g.players.size <;> simp only [h, ↓reduceDIte]
    cases delta with
    | put n =>
      cases kind <;> exact hpl _
    | removed n =>
      cases kind with
      | poison =>
        dsimp only
        by_cases h : p.idx < g.players.size
        · simp only [h, ↓reduceDIte]
          split <;> rfl
        · simp only [h, ↓reduceDIte]
      | _ => exact hpl _
  | object eo =>
    dsimp only
    split
    · refine preservesRenowned_setObjectAt ?_
      have hcnt : ∀ (st : Status), (st.applyCounterDelta kind delta).renowned = st.renowned := by
        intro st
        cases delta <;> rfl
      have hset : ∀ (o : GameObject) (k : CounterKind) (idx : Nat),
          (o.setCounterEventIdx k idx).status.renowned = o.status.renowned := by
        intro o k idx; unfold GameObject.setCounterEventIdx; split <;> rfl
      have herase : ∀ (o : GameObject) (k : CounterKind),
          (o.eraseCounterEventIdx k).status.renowned = o.status.renowned := by
        intro o k; unfold GameObject.eraseCounterEventIdx; split <;> rfl
      split
      · split
        · rw [hset]; exact hcnt _
        · exact hcnt _
      · split
        · rw [herase]; exact hcnt _
        · exact hcnt _
      · exact hcnt _
    · exact PreservesRenowned.refl g

private theorem preservesRenowned_setObjectAt_ts {g : Game} {i : Nat} {o' : GameObject}
    {hi : i < g.objects.size} {hid : g.objects[i].id = o'.id}
    {hzone : g.objects[i].zone = o'.zone} (ts : Nat)
    (hren : o'.status.renowned = g.objects[i].status.renowned) :
    PreservesRenowned g { g.setObjectAt i o' hi hid hzone with timestamp := ts } :=
  PreservesRenowned.trans
    (preservesRenowned_setObjectAt (hid := hid) (hzone := hzone) hren)
    (PreservesRenowned.of_objects_eq (g1 := g.setObjectAt i o' hi hid hzone) rfl)

/-- CR 702.112b: Attaching and unattaching permanents (to permanents or players) preserves
`status.renowned` on every object. -/
theorem applyPermanentAttachEvent_preserves_renowned (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) :
    PreservesRenowned g (g.applyPermanentAttachEvent e evIdx?) := by
  unfold applyPermanentAttachEvent
  cases e with
  | attached _ _ _ | attachedToPlayer _ _ _ _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt_ts _ rfl
    · exact PreservesRenowned.refl g
  | unattached _ _ =>
    dsimp only
    split
    · refine preservesRenowned_setObjectAt ?_
      dsimp only
      split <;> rfl
    · exact PreservesRenowned.refl g
  | unattachedFromPlayer _ _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | _ => exact PreservesRenowned.refl g

/-- CR 702.112b: Every `PermanentEvent` other than `.designation _ .renowned _` preserves
`status.renowned` on every object. -/
theorem applyPermanentEvent_preserves_renowned (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat)
    (hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .renowned v) :
    PreservesRenowned g (g.applyPermanentEvent e evIdx?) := by
  unfold applyPermanentEvent
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    exact applyPermanentTapPhaseEvent_preserves_renowned g _
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _
  | exerted _ _ | exertCleared _ _ | chosenCopyName _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _ | regenerationShieldsCleared _ =>
    exact applyPermanentFaceExertEvent_preserves_renowned g _
  | connived _ _ | explored _ _ _ | exiledWhileActivating _ _ _ _
  | evolved _ _ | trained _ _ | mentored _ _ | exploited _ _ _ | mutated _ _ =>
    exact PreservesRenowned.refl g
  | doorChanged _ rightDoor _ _ _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt (by cases rightDoor <;> rfl)
    · exact PreservesRenowned.refl g
  | paired a b ctrl =>
    dsimp only
    have hstep : ∀ (st : Game) (oid partner : ObjectId),
        PreservesRenowned st
          (match h : st.findObjectIdx? oid with
           | some i =>
             have hi : i < st.objects.size := st.findObjectIdx?_lt oid i h
             let o := st.objects[i]
             st.setObjectAt i
               { o with status := { o.status with pairedWith := some partner, pairedController := some ctrl } } hi rfl rfl
           | none => st) := fun st oid partner => by
      split
      · exact preservesRenowned_setObjectAt rfl
      · exact PreservesRenowned.refl st
    exact (hstep g a b).trans (hstep _ b a)
  | unpaired a b =>
    dsimp only
    have hstep : ∀ (st : Game) (oid partner : ObjectId),
        PreservesRenowned st
          (match h : st.findObjectIdx? oid with
           | some i =>
             have hi : i < st.objects.size := st.findObjectIdx?_lt oid i h
             let o := st.objects[i]
             if o.status.pairedWith == some partner then
               st.setObjectAt i
                 { o with status := { o.status with pairedWith := none, pairedController := none } } hi rfl rfl
             else st
           | none => st) := fun st oid partner => by
      split
      · dsimp only
        split
        · exact preservesRenowned_setObjectAt rfl
        · exact PreservesRenowned.refl st
      · exact PreservesRenowned.refl st
    exact (hstep g a b).trans (hstep _ b a)
  | protectorChanged battle prot? =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | becamePlotted _ _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | counters target kind delta _ =>
    exact applyPermanentCounterEvent_preserves_renowned g target kind delta evIdx?
  | attached _ _ _ | unattached _ _ | attachedToPlayer _ _ _ _ | unattachedFromPlayer _ _ =>
    exact applyPermanentAttachEvent_preserves_renowned g _ evIdx?
  | designation eo d gained =>
    have hd : d ≠ .renowned := fun h => hne eo gained (by rw [h])
    rcases applyPermanentDesignationEvent_other_preserves_renowned g eo d hd gained evIdx? with ⟨hsz, hp⟩
    exact ⟨hsz, fun k hk1 hk2 => hp k hk1 hk2⟩

/-- CR 702.112b: Once a permanent has `status.renowned = true`, no `PermanentEvent` other than
an explicit `.designation _ .renowned false` ever clears `status.renowned`. -/
theorem applyPermanentEvent_monotone_renowned (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) (hnotFalse : ∀ (eo : EventObject), e ≠ .designation eo .renowned false) :
    (g.applyPermanentEvent e evIdx?).objects.size = g.objects.size ∧
    ∀ (k : Nat) (hk : k < g.objects.size) (hk' : k < (g.applyPermanentEvent e evIdx?).objects.size),
      (g.objects[k]'hk).status.renowned = true →
      ((g.applyPermanentEvent e evIdx?).objects[k]'hk').status.renowned = true := by
  by_cases hren : ∃ eo, e = .designation eo .renowned true
  · rcases hren with ⟨eo, rfl⟩
    unfold applyPermanentEvent
    dsimp only
    cases hidx : findEventObjectIdx? g eo.id with
    | none =>
      rw [applyPermanentDesignationEvent_renowned_none g eo true evIdx? hidx]
      exact ⟨rfl, fun _ _ _ h => h⟩
    | some i =>
      rcases applyPermanentDesignationEvent_renowned_some g eo true evIdx? i hidx with ⟨hsz, ⟨hi', hoi⟩, hother⟩
      refine ⟨hsz, fun k hk hk' htrue => ?_⟩
      by_cases hki : k = i
      · subst hki
        simp [hoi]
      · rw [hother k hk hk' hki]
        exact htrue
  · have hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .renowned v := by
      intro eo v heq
      cases v with
      | false => exact hnotFalse eo heq
      | true => exact hren ⟨eo, heq⟩
    rcases applyPermanentEvent_preserves_renowned g e evIdx? hne with ⟨hsz, hp⟩
    exact ⟨hsz, fun k hk hk' htrue => by rw [(hp k hk hk').2.2]; exact htrue⟩

/-- CR 702.112b: Every `CombatEvent` preserves `status.renowned` on every object. -/
theorem applyCombatEvent_preserves_renowned (g : Game) (e : CombatEvent) :
    PreservesRenowned g (g.applyCombatEvent e) := by
  unfold applyCombatEvent
  cases e with
  | attackersDeclared _ decls =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesRenowned_foldl decls.toList _ (fun acc pair => ?_) g
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl acc
  | becameAttacking _ _ | becameBlocked _ _ | removedFromCombat _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | blockersDeclared _ decls =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesRenowned_foldl decls.toList _ (fun acc pair => ?_) g
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl acc
  | addedBlockers _ _ _ _ | remainedUnblocked _ =>
    exact PreservesRenowned.refl g
  | damageAssigned _ forAtk _ =>
    cases forAtk <;> exact PreservesRenowned.of_objects_eq rfl

/-- CR 702.112b: Every `DamageEvent` (including marking damage and clearing marked damage at
cleanup) preserves `status.renowned` on every object. -/
theorem applyDamageEvent_preserves_renowned (g : Game) (e : DamageEvent) :
    PreservesRenowned g (g.applyDamageEvent e) := by
  unfold applyDamageEvent
  cases e with
  | dealt _ | prevented _ _ _ => exact PreservesRenowned.refl g
  | marked _ _ | markedRemoved _ _ =>
    dsimp only
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl g
  | markedCleared ids =>
    dsimp only
    rw [← Array.foldl_toList]
    refine preservesRenowned_foldl ids.toList _ (fun acc id => ?_) g
    split
    · exact preservesRenowned_setObjectAt rfl
    · exact PreservesRenowned.refl acc

/-- CR 702.112b: Every `LifeEvent` leaves `g.objects` unchanged and preserves `status.renowned`. -/
theorem applyLifeEvent_preserves_renowned (g : Game) (e : LifeEvent) :
    PreservesRenowned g (g.applyLifeEvent e) := by
  apply PreservesRenowned.of_objects_eq
  unfold applyLifeEvent
  cases e <;> (dsimp only; first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem applyPlayerManaEvent_objects_rn (g : Game) (e : PlayerEvent) :
    (g.applyPlayerManaEvent e).objects = g.objects := by
  unfold applyPlayerManaEvent
  cases e with
  | manaAdded _ _ | manaSpent _ _ _ | manaEmptied _ _ _ _ => dsimp only; split <;> rfl
  | _ => rfl

private theorem applyPlayerLibraryEvent_objects_rn (g : Game) (e : PlayerEvent) :
    (g.applyPlayerLibraryEvent e).objects = g.objects := by
  unfold applyPlayerLibraryEvent
  cases e with
  | scried _ _ _ _ _ | surveilled _ _ _ _ _ | fatesealed _ _ _ _ _ _ =>
    dsimp only; split <;> first | rfl | (split <;> rfl)
  | shuffled _ _ => dsimp only; split <;> rfl
  | _ => rfl

private theorem applyPlayerRingMonarchDesignationEvent_objects_rn (g : Game) (e : PlayerEvent) :
    (g.applyPlayerRingMonarchDesignationEvent e).objects = g.objects := by
  unfold applyPlayerRingMonarchDesignationEvent
  cases e with
  | ringTempted _ _ _ | gainedDesignation _ _ => dsimp only; split <;> rfl
  | becameMonarch _ _ => rfl
  | _ => rfl

private theorem applyPlayerLifecycleEvent_objects_rn (g : Game) (e : PlayerEvent) :
    (g.applyPlayerLifecycleEvent e).objects = g.objects := by
  unfold applyPlayerLifecycleEvent
  cases e with
  | lost _ _ | leftGame _ | speedSet _ _ => dsimp only; split <;> rfl
  | gameEnded _ => rfl
  | _ => rfl

private theorem applyPlayerStatusEvent_objects_rn (g : Game) (e : PlayerEvent) :
    (g.applyPlayerStatusEvent e).objects = g.objects := by
  unfold applyPlayerStatusEvent
  cases e with
  | ringTempted _ _ _ | becameMonarch _ _ | gainedDesignation _ _ =>
    exact applyPlayerRingMonarchDesignationEvent_objects_rn g _
  | _ => exact applyPlayerLifecycleEvent_objects_rn g _

/-- CR 702.112b: Every `PlayerEvent` leaves `g.objects` unchanged and preserves `status.renowned`. -/
theorem applyPlayerEvent_preserves_renowned (g : Game) (e : PlayerEvent) :
    PreservesRenowned g (g.applyPlayerEvent e) := by
  apply PreservesRenowned.of_objects_eq
  unfold applyPlayerEvent
  cases e with
  | manaAdded _ _ | manaSpent _ _ _ | manaEmptied _ _ _ _ =>
    exact applyPlayerManaEvent_objects_rn g _
  | scried _ _ _ _ _ | surveilled _ _ _ _ _ | fatesealed _ _ _ _ _ _ | shuffled _ _ =>
    exact applyPlayerLibraryEvent_objects_rn g _
  | ringTempted _ _ _ | becameMonarch _ _ | gainedDesignation _ _
  | lost _ _ | leftGame _ | speedSet _ _ | gameEnded _ =>
    exact applyPlayerStatusEvent_objects_rn g _
  | _ => rfl

/-- CR 702.112b / CR 613.1a–b,f / CR 514.2: Every `ContinuousEffectEvent` leaves `g.objects`
unchanged and preserves `status.renowned`. -/
theorem applyContinuousEffectEvent_preserves_renowned (g : Game) (e : ContinuousEffectEvent) :
    PreservesRenowned g (g.applyContinuousEffectEvent e) := by
  apply PreservesRenowned.of_objects_eq
  unfold applyContinuousEffectEvent
  cases e with
  | created _ _ => rfl
  | expired _ _ => dsimp only; split <;> rfl

/-- CR 702.112b: Clearing summoning sickness at turn start preserves `status.renowned`. -/
theorem clearSummoningSickFor_preserves_renowned (g : Game) (ap : PlayerId) :
    PreservesRenowned g (g.clearSummoningSickFor ap) := by
  unfold clearSummoningSickFor
  refine ⟨by simp, fun k hk1 hk2 => ?_⟩
  simp only [Array.getElem_map]
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem clearSummoningSickFor_preserves_renowned_of_eq {g g0 : Game}
    (h : g0.objects = g.objects) (ap : PlayerId) :
    PreservesRenowned g (g0.clearSummoningSickFor ap) :=
  (PreservesRenowned.of_objects_eq h).trans (clearSummoningSickFor_preserves_renowned g0 ap)

private theorem if_sameShared_preserves_renowned (b : Bool) (g g0 : Game) (p : PlayerId)
    (h : g0.objects = g.objects) :
    PreservesRenowned g (if b then g0 else g0.clearSummoningSickFor p) := by
  cases b
  · exact clearSummoningSickFor_preserves_renowned_of_eq h p
  · exact PreservesRenowned.of_objects_eq h

private theorem applyTurnBeganEvent_preserves_renowned (g : Game) (priorLimit : Nat)
    (p : PlayerId) (extra : Bool) :
    PreservesRenowned g (g.applyTurnBeganEvent priorLimit p extra) := by
  unfold applyTurnBeganEvent
  exact if_sameShared_preserves_renowned _ g _ p rfl

private theorem applyTurnStepPhaseEvent_objects_rn (g : Game) (e : TurnEvent) :
    (g.applyTurnStepPhaseEvent e).objects = g.objects := by
  unfold applyTurnStepPhaseEvent
  cases e <;> first
    | rfl
    | (dsimp only; split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))))

private theorem applyTurnExtraAndDayNightEvent_objects_rn (g : Game) (e : TurnEvent) :
    (g.applyTurnExtraAndDayNightEvent e).objects = g.objects := by
  unfold applyTurnExtraAndDayNightEvent
  cases e with
  | extraStepAdded _ _ => dsimp only; split <;> first | rfl | (split <;> first | rfl | (split <;> rfl))
  | dayNightChanged _ => rfl
  | extraPhaseAdded _ afterPhase _ _ _ _ _ =>
    dsimp only
    split
    · cases afterPhase with
      | after ph => cases ph <;> first | rfl | (dsimp only; split <;> rfl)
      | current => dsimp only; split <;> rfl
    · split <;> rfl
  | _ => rfl

/-- CR 702.112b / CR 514.2: Every `TurnEvent` (turns, phases, steps, cleanup, extra turns/phases/
steps, day/night) preserves `status.renowned` on every object. -/
theorem applyTurnEvent_preserves_renowned (g : Game) (e : TurnEvent) :
    PreservesRenowned g (g.applyTurnEvent e) := by
  unfold applyTurnEvent
  dsimp only
  cases e with
  | turnBegan p extra =>
    exact applyTurnBeganEvent_preserves_renowned g _ p extra
  | phaseBegan ph =>
    apply PreservesRenowned.of_objects_eq
    unfold applyPhaseBeganEvent
    dsimp only
    (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try rfl)
  | extraTurnAdded _ _ _ =>
    apply PreservesRenowned.of_objects_eq
    unfold applyExtraTurnAddedEvent
    rfl
  | turnEnded _ | departedTurnSkipped _ | turnOrderReversed =>
    exact PreservesRenowned.refl g
  | stepBegan _ _ | stepEnded _ | phaseEnded _ =>
    apply PreservesRenowned.of_objects_eq
    unfold applyTurnStepPhaseMiscEvent
    exact applyTurnStepPhaseEvent_objects_rn g _
  | extraStepAdded _ _ | dayNightChanged _ | extraPhaseAdded _ _ _ _ _ _ _ =>
    apply PreservesRenowned.of_objects_eq
    unfold applyTurnStepPhaseMiscEvent
    exact applyTurnExtraAndDayNightEvent_objects_rn g _

/-- CR 702.112b: Every `DelayedTriggerEvent` leaves `g.objects` unchanged and preserves
`status.renowned`. -/
theorem applyDelayedTriggerEvent_preserves_renowned (g : Game) (e : DelayedTriggerEvent) :
    PreservesRenowned g (g.applyDelayedTriggerEvent e) := by
  apply PreservesRenowned.of_objects_eq
  unfold applyDelayedTriggerEvent
  cases e <;> first | rfl | (dsimp only; split <;> rfl)

/-- CR 702.112b: Every `ObjectChange` preserves `o.status.renowned`. -/
theorem objectChange_applyChange_preserves_renowned (o : GameObject) (c : ObjectChange) :
    (o.applyChange c).status.renowned = o.status.renowned := by
  cases c with
  | pushLinkedObject _ =>
    unfold GameObject.applyChange
    dsimp only
    split <;> rfl
  | addNotedCreatureType _ =>
    unfold GameObject.applyChange
    dsimp only
    split <;> rfl
  | _ => rfl

/-- CR 702.112b: Full `Game.applyChange` preserves `status.renowned` across every non-leaving
rules event, including through `captureExilePermsOnMove`, `updatePhasedOutTracking`, and
`syncBattlefieldControlChanges`. -/
theorem applyChange_preserves_renowned_of_rules (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) (hr : PreservesRenowned g (g.applyRulesEvent r evIdx?)) :
    PreservesRenowned g (g.applyChange (.rules r) evIdx?) := by
  rcases applyChange_objects_renowned_step g (.rules r) evIdx? with ⟨hsz, hp⟩
  exact hr.trans ⟨hsz, fun k hk1 hk2 => hp k hk1 hk2⟩

theorem applyChange_continuousEffect_preserves_renowned (g : Game) (e : ContinuousEffectEvent)
    (evIdx? : Option Nat) :
    PreservesRenowned g (g.applyChange (.rules (.continuousEffect e)) evIdx?) :=
  applyChange_preserves_renowned_of_rules g (.continuousEffect e) evIdx?
    (applyContinuousEffectEvent_preserves_renowned g e)

theorem applyChange_permanent_preserves_renowned (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat)
    (hne : ∀ (eo : EventObject) (v : Bool), e ≠ .designation eo .renowned v) :
    PreservesRenowned g (g.applyChange (.rules (.permanent e)) evIdx?) :=
  applyChange_preserves_renowned_of_rules g (.permanent e) evIdx?
    (applyPermanentEvent_preserves_renowned g e evIdx? hne)

theorem applyChange_combat_preserves_renowned (g : Game) (e : CombatEvent)
    (evIdx? : Option Nat) :
    PreservesRenowned g (g.applyChange (.rules (.combat e)) evIdx?) :=
  applyChange_preserves_renowned_of_rules g (.combat e) evIdx?
    (applyCombatEvent_preserves_renowned g e)

theorem applyChange_turn_preserves_renowned (g : Game) (e : TurnEvent)
    (evIdx? : Option Nat) :
    PreservesRenowned g (g.applyChange (.rules (.turn e)) evIdx?) :=
  applyChange_preserves_renowned_of_rules g (.turn e) evIdx?
    (applyTurnEvent_preserves_renowned g e)

/-! #### Reset on Leaving the Battlefield & Fresh/Copied Objects (CR 702.112b; CR 400.7 on zone changes; CR 707.10 on stack copies) -/

/-- CR 702.112b / CR 400.7: Moving an object to any zone—whether leaving the battlefield to
graveyard/exile/hand/library/stack/command/ante/outside, entering the battlefield, or blinking
back onto the battlefield as a new object—always materializes a fresh object with
`status.renowned = false`, even when `before.renowned = true` or `after.renowned = true`. -/
theorem materializeMovedObject_renowned_false (before after : EventObject)
    (toZone : Zone) (entersWith : CounterBag) (evIdx? : Option Nat)
    (newId : ObjectId) (ts : Nat) (printed : CardDef) (existing? : Option GameObject) :
    (materializeMovedObject before after toZone entersWith evIdx? newId ts printed existing?).status.renowned =
      false := by
  have hite : ∀ (c : Bool) (s : Status) (bag : CounterBag),
      (if c then s else s.withCounterBag bag).renowned = s.renowned := fun c s bag => by
    cases c <;> rfl
  unfold materializeMovedObject
  dsimp only
  rw [hite]
  cases toZone <;> rfl

private theorem putObject_mem_renowned (g : Game) (fresh : GameObject) :
    ∃ (idx : Nat) (h : idx < (g.putObject fresh).objects.size),
      ((g.putObject fresh).objects[idx]'h).id = fresh.id ∧
      ((g.putObject fresh).objects[idx]'h).status.renowned = fresh.status.renowned := by
  unfold putObject
  dsimp only
  split
  · rename_i idx h
    have hlt := Game.findObjectIdx?_lt _ fresh.id idx h
    refine ⟨idx, ?_, ?_, ?_⟩
    · simp only [Array.size_set]; exact hlt
    · simp only [Array.getElem_set_self]
    · simp only [Array.getElem_set_self]
  · refine ⟨(if g.stateIndex.objCount == g.objects.size then g
        else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }).objects.size,
        ?_, ?_, ?_⟩
    · simp only [Array.size_push]; exact Nat.lt_succ_self _
    · simp only [Array.getElem_push_eq]
    · simp only [Array.getElem_push_eq]

private theorem insertIntoZoneList_objects_rn (st : Game) (oid : ObjectId) (dest : Zone)
    (lp : Option LibraryPosition) :
    (st.insertIntoZoneList oid dest lp).objects = st.objects := by
  unfold insertIntoZoneList
  cases dest with
  | library _ | hand _ | graveyard _ =>
    unfold modifyPlayer
    dsimp only
    split <;> rfl
  | _ => rfl

private theorem remapPerpetualEffects_objects_rn (st : Game) (oldId nid : ObjectId) :
    (st.remapPerpetualEffects oldId nid).objects = st.objects := by
  unfold remapPerpetualEffects
  dsimp only
  split
  · rfl
  · split <;> rfl

private theorem zoneMovedTail_objects_rn (g : Game) (existing : GameObject)
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) (printed : CardDef) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let fresh := materializeMovedObject before after toZone entersWith evIdx? newId (g.timestamp + 1) printed (some existing)
    let g1 := ((g.stripFromZoneList existing.id .battlefield).replaceObjectMoved existing.id fresh).remapPerpetualEffects existing.id newId
    let g' := ({ g1 with
        nextObjectId := max g1.nextObjectId (newId.raw + 1)
        timestamp := max g1.timestamp (g.timestamp + 1) }).insertIntoZoneList newId toZone libPos
    g'.objects =
      (((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id).putObject fresh).objects := by
  intro newId fresh g1 g'
  dsimp only [g', g1]
  rw [insertIntoZoneList_objects_rn]
  exact remapPerpetualEffects_objects_rn _ existing.id newId

private theorem array_exists_renowned_false_of_eq {xs ys : Array GameObject} (h : xs = ys)
    {newId : ObjectId}
    (hex : ∃ (idx : Nat) (hlt : idx < ys.size),
      (ys[idx]'hlt).id = newId ∧ (ys[idx]'hlt).status.renowned = false) :
    ∃ (idx : Nat) (hlt : idx < xs.size),
      (xs[idx]'hlt).id = newId ∧ (xs[idx]'hlt).status.renowned = false :=
  h.symm ▸ hex

private theorem zoneMovedTail_renowned_false (g : Game) (existing : GameObject)
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) (printed : CardDef) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let fresh := materializeMovedObject before after toZone entersWith evIdx? newId (g.timestamp + 1) printed (some existing)
    let g1 := ((g.stripFromZoneList existing.id .battlefield).replaceObjectMoved existing.id fresh).remapPerpetualEffects existing.id newId
    let g' := ({ g1 with
        nextObjectId := max g1.nextObjectId (newId.raw + 1)
        timestamp := max g1.timestamp (g.timestamp + 1) }).insertIntoZoneList newId toZone libPos
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).id = newId ∧
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.renowned = false := by
  intro newId fresh g1 g'
  have hobjEq : g'.objects =
      (((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id).putObject fresh).objects :=
    zoneMovedTail_objects_rn g existing before after toZone entersWith libPos evIdx? printed
  rcases putObject_mem_renowned
    ((g.stripFromZoneList existing.id .battlefield).removeObjectById existing.id) fresh with ⟨idx, hlt, hid, hren⟩
  exact array_exists_renowned_false_of_eq hobjEq
    ⟨idx, hlt, hid, hren.trans (materializeMovedObject_renowned_false before after toZone entersWith evIdx?
      newId (g.timestamp + 1) printed (some existing))⟩

/-- CR 702.112b / CR 400.7: Whenever a battlefield permanent `existing` leaves the battlefield
via `applyZoneMovedEvent` to any zone `toZone` (graveyard, exile, hand, library, stack, command,
ante, outside, or blinking back to the battlefield as a new object), the resulting object at
`newId` in `g'.objects` has `status.renowned = false`, even when `existing.status.renowned = true`,
`before.renowned = true`, and `after.renowned = true`. -/
theorem applyZoneMovedEvent_leaves_battlefield_renowned_false (g : Game)
    (before after : EventObject) (toZone : Zone) (entersWith : CounterBag)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat)
    (existing : GameObject)
    (hexist : before.id.bind (fun bid => (g.findObject? bid).filter (·.zone == .battlefield)) = some existing) :
    let newId : ObjectId := after.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneMovedEvent before after .battlefield toZone entersWith libPos evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).id = newId ∧
      (GetElem.getElem (coll := Array GameObject) (idx := Nat) (elem := GameObject)
        (valid := fun xs idx => idx < xs.size) g'.objects idx h).status.renowned = false := by
  dsimp only
  unfold applyZoneMovedEvent
  dsimp only
  rw [hexist]
  have hneq : (Zone.battlefield == Zone.stack) = false := rfl
  simp only [hneq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  exact zoneMovedTail_renowned_false g existing before after (toZone.toOwnerZone after.owner) entersWith libPos evIdx? _

/-- CR 702.112b: Creating any new object via `applyZoneCreatedEvent` (tokens, emblems, conjured
cards, in any zone) always produces an object with `status.renowned = false`, even when
`object.renowned = true`. -/
theorem applyZoneCreatedEvent_fresh_renowned_false (g : Game) (object : EventObject)
    (controller : PlayerId) (evIdx? : Option Nat) :
    let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyZoneCreatedEvent object controller evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (g'.objects[idx]'h).id = newId ∧ (g'.objects[idx]'h).status.renowned = false := by
  dsimp only
  unfold applyZoneCreatedEvent
  dsimp only
  let effZone := object.zone.toOwnerZone object.owner
  let newId : ObjectId := object.id.getD ⟨g.nextObjectId⟩
  let baseStatus : Status :=
    if effZone == Zone.battlefield then
      let faceDown := object.faceDown
      let printed := adjustTokenCardDef object.token object.toCardDef
      let prepared :=
        !faceDown &&
          if object.copiable.isSome then object.prepared
          else object.prepared || printed.entersPrepared
      let echoUnpaid :=
        !faceDown &&
          (object.echoUnpaid || printed.hasEcho || object.keywords.any (fun | .echo _ => true | _ => false))
      let bestowed := object.attachedTo.isSome && object.bestowed
      { tapped := object.tapped
        summoningSick := true
        attackingTarget := object.attackingTarget
        phasedOut := object.phasedOut
        faceDown := faceDown
        chosenOdd := if !faceDown then object.chosenOdd else none
        chosenCreatureType := if !faceDown then object.chosenCreatureType else none
        chosenPlaneswalkerType := if !faceDown then object.chosenPlaneswalkerType else none
        chosenColor := if !faceDown then object.chosenColor else none
        chosenColors := if !faceDown then object.chosenColors else ColorSet.empty
        chosenName := if !faceDown then object.chosenName else none
        chosenCardType := if !faceDown then object.chosenCardType else none
        chosenBasicLandType := if !faceDown then object.chosenBasicLandType else none
        chosenAnchor := if !faceDown then object.chosenAnchor else none
        chosenNumber := if !faceDown then object.chosenNumber else none
        etbLifePaid := if !faceDown then object.etbLifePaid else none
        chosenPlayer := if !faceDown then object.chosenPlayer else none
        secondChosenPlayer := if !faceDown then object.secondChosenPlayer else none
        protector := if !faceDown then object.protector else none
        prepared := prepared
        transformed := object.transformed
        classLevel := object.classLevel
        echoUnpaid := echoUnpaid
        echoControlEventIdx := if echoUnpaid then evIdx? else none
        bestowed := bestowed
        leftDoorUnlocked := !faceDown && object.leftDoorUnlocked
        rightDoorUnlocked := !faceDown && object.rightDoorUnlocked
        leftDoorUnlockedEventIdx := if !faceDown && object.leftDoorUnlocked then evIdx? else none
        rightDoorUnlockedEventIdx := if !faceDown && object.rightDoorUnlocked then evIdx? else none }
    else if effZone == Zone.stack || effZone == Zone.exile then
      { faceDown := object.faceDown, bestowed := effZone == .stack && object.bestowed }
    else {}
  have hbase : baseStatus.renowned = false := by
    dsimp only [baseStatus]
    split
    · rfl
    · split <;> rfl
  have hst : (if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters).renowned = false := by
    split
    · exact hbase
    · rw [Status.withCounterBag_renowned]; exact hbase
  let fresh : GameObject :=
    { id := newId
      printed := adjustTokenCardDef object.token object.toCardDef
      owner := object.owner
      controller := if effZone == Zone.battlefield || effZone == Zone.stack then
          object.controller.orElse (fun _ => some controller) else object.controller
      defaultController := if effZone == Zone.battlefield then
          object.defaultController.orElse (fun _ =>
            if effZone == Zone.battlefield || effZone == Zone.stack then
              object.controller.orElse (fun _ => some controller) else object.controller)
        else none
      zone := effZone
      status := if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters
      timestamp := g.timestamp + 1
      entryEventIdx := evIdx?
      attachedEventIdx := if effZone == Zone.battlefield then
          evIdx?.bind (fun idx => (if effZone == Zone.battlefield then object.attachedTo else none).map (·, idx))
        else none
      counterEventIdx := match evIdx? with
        | some idx => GameObject.initCounterEventIdx
            (if object.counters.isEmpty then baseStatus else baseStatus.withCounterBag object.counters).counters idx
        | none => #[]
      attachedTo := if effZone == Zone.battlefield then object.attachedTo else none
      attachedToPlayer := if effZone == Zone.battlefield then object.attachedToPlayer else none
      adventurerCard := object.adventurerCard
      isCopy := object.isCopy
      isCommander := object.isCommander
      chosenX := if effZone == Zone.stack then object.chosenX else none }
  rcases putObject_mem_renowned g fresh with ⟨idx, hlt, hid, hren⟩
  refine ⟨idx, ?_, ?_, ?_⟩
  · rw [insertIntoZoneList_objects_rn]; exact hlt
  · simp only [insertIntoZoneList_objects_rn]; exact hid
  · simp only [insertIntoZoneList_objects_rn]; exact hren.trans hst

private theorem putObject_mem_renowned_false (g : Game) (fresh : GameObject)
    (nid : ObjectId) (hid : fresh.id = nid) (hren : fresh.status.renowned = false) :
    ∃ (idx : Nat) (h : idx < (g.putObject fresh).objects.size),
      ((g.putObject fresh).objects[idx]'h).id = nid ∧
      ((g.putObject fresh).objects[idx]'h).status.renowned = false := by
  rcases putObject_mem_renowned g fresh with ⟨idx, hlt, hi, hr⟩
  exact ⟨idx, hlt, hi.trans hid, hr.trans hren⟩

/-- CR 702.112b / CR 707.10: Creating a copy on the stack via `StackObjectEvent.copied` always
produces a stack object with `status.renowned = false`, even if `copy.renowned = true`. -/
theorem applyStackObjectEvent_copied_renowned_false (g : Game) (original : ObjectId)
    (copy : EventObject) (controller : PlayerId) (evIdx? : Option Nat) :
    let newId : ObjectId := copy.id.getD ⟨g.nextObjectId⟩
    let g' := g.applyStackObjectEvent (.copied original copy controller) evIdx?
    ∃ (idx : Nat) (h : idx < g'.objects.size),
      (g'.objects[idx]'h).id = newId ∧ (g'.objects[idx]'h).status.renowned = false := by
  dsimp only
  unfold applyStackObjectEvent
  dsimp only
  apply putObject_mem_renowned_false
  · split <;> rfl
  · split <;> (dsimp only; split <;> first | rfl | (split <;> rfl))

/-! #### Non-Copiability & Non-Ability Semantics (CR 702.112b / CR 613.1a–d,f / CR 613.2 / CR 707.2 / CR 708.2) -/

/-- CR 702.112b / CR 708.2: Toggling `o.status.renowned` does not affect face-down masking. -/
theorem isFaceDownMasked_renowned_indep (o : GameObject) (b : Bool) :
    isFaceDownMasked { o with status := { o.status with renowned := b } } =
      isFaceDownMasked o := rfl

/-- CR 702.112b / CR 613.1a / CR 613.2 / CR 707.2: Toggling `o.status.renowned` leaves
Layer 1 `baseCard`, `baseCardWithTs`, `fastBaseCard`, `activeLayer1CopyChain`, and
`isCopyObject` completely unchanged. -/
theorem baseCard_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.baseCard { o with status := { o.status with renowned := b } } = g.baseCard o := by
  unfold baseCard; rw [copiableValues_renowned_indep g o b]

theorem baseCardWithTs_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.baseCardWithTs { o with status := { o.status with renowned := b } } = g.baseCardWithTs o := by
  unfold baseCardWithTs; rw [copiableValuesWithTs_renowned_indep g o b]

theorem fastBaseCard_renowned_indep (g : Game) (hasCopy : Bool) (o : GameObject) (b : Bool) :
    g.fastBaseCard hasCopy { o with status := { o.status with renowned := b } } =
      g.fastBaseCard hasCopy o := by
  unfold fastBaseCard; rw [baseCard_renowned_indep g o b]

/-- CR 702.112b / CR 613.1b: Toggling `o.status.renowned` leaves Layer 2
`effectiveControllerWithApplied` and `controllerOf` unchanged. -/
theorem effectiveControllerWithApplied_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.effectiveControllerWithApplied { o with status := { o.status with renowned := b } } =
      g.effectiveControllerWithApplied o := by
  unfold effectiveControllerWithApplied
  have hbc : g.baseCard { o with status := { o.status with renowned := b } } = g.baseCard o :=
    baseCard_renowned_indep g o b
  dsimp only
  rw [hbc]
  rfl

theorem controllerOf_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.controllerOf { o with status := { o.status with renowned := b } } = g.controllerOf o := by
  unfold controllerOf effectiveController?
  rw [effectiveControllerWithApplied_renowned_indep]

/-- CR 702.112b / CR 613.1c: Toggling `o.status.renowned` leaves Layer 3 `evalLayer3`
unchanged. -/
theorem evalLayer3_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.evalLayer3 { o with status := { o.status with renowned := b } } = g.evalLayer3 o := by
  unfold evalLayer3
  have hbc : g.baseCard { o with status := { o.status with renowned := b } } = g.baseCard o :=
    baseCard_renowned_indep g o b
  have hctrl : ∀ p, g.controlledBy { o with status := { o.status with renowned := b } } p =
      g.controlledBy o p := fun p => by
    unfold controlledBy; rw [controllerOf_renowned_indep]
  dsimp only
  simp only [hbc, hctrl]
  rfl

private theorem forIn_list_noop_rn {α β : Type} (xs : List α) (init : β)
    (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ xs, f x init = pure (ForInStep.yield init)) :
    (ForIn.forIn (m := Id) xs init f) = init := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [List.forIn_cons]
    simp only [h a List.mem_cons_self, Bind.bind, Pure.pure]
    exact ih (fun x hx => h x (List.mem_cons_of_mem a hx))

private theorem forIn_array_noop_rn {α β : Type} (arr : Array α) (init : β)
    (f : α → β → Id (ForInStep β))
    (h : ∀ x ∈ arr, f x init = pure (ForInStep.yield init)) :
    (ForIn.forIn (m := Id) arr init f) = init := by
  rw [← Array.forIn_toList]
  exact forIn_list_noop_rn arr.toList init f (fun x hx => h x (Array.mem_def.mpr hx))

private theorem evalLayer4NonBattlefield_congr_rn (g : Game) (o1 o2 : GameObject)
    (hbc : g.baseCard o1 = g.baseCard o2)
    (hl3 : g.evalLayer3 o1 = g.evalLayer3 o2)
    (hfd : isFaceDownMasked o1 = isFaceDownMasked o2)
    (hbe : isBestowAura o1 = isBestowAura o2)
    (hzk : o1.zone.kind = o2.zone.kind) :
    g.evalLayer4NonBattlefield o1 = g.evalLayer4NonBattlefield o2 := by
  unfold evalLayer4NonBattlefield
  dsimp only
  rw [hbc, hl3, hfd, hbe, hzk]

/-- CR 702.112b / CR 613.1d: Toggling `o.status.renowned` unconditionally leaves non-battlefield
Layer 4 evaluation (`evalLayer4NonBattlefield` and `evalLayer4NonBattlefieldWithPeers`) unchanged. -/
theorem evalLayer4NonBattlefield_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.evalLayer4NonBattlefield { o with status := { o.status with renowned := b } } =
      g.evalLayer4NonBattlefield o :=
  evalLayer4NonBattlefield_congr_rn g _ o
    (baseCard_renowned_indep g o b) (evalLayer3_renowned_indep g o b) rfl rfl rfl

theorem evalLayer4NonBattlefieldWithPeers_renowned_indep (g : Game) (o : GameObject) (b : Bool) :
    g.evalLayer4NonBattlefieldWithPeers { o with status := { o.status with renowned := b } } =
      g.evalLayer4NonBattlefieldWithPeers o := by
  unfold evalLayer4NonBattlefieldWithPeers
  dsimp only
  rw [evalLayer4NonBattlefield_renowned_indep g o b]
  rfl

private theorem hasActiveBasicLandSetEffect_clean_false_rn (g : Game)
    (hbf : ∀ src ∈ g.battlefield, src.printed.staticAbilities = #[] ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.hasActiveBasicLandSetEffect (some {}) = false := by
  unfold hasActiveBasicLandSetEffect
  simp only [Option.getD_some, hcmd, heff, Bool.false_and, Bool.false_or, Array.any_empty,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rw [Array.any_eq_false]
  intro i hi
  have ⟨hst, hnr⟩ := hbf g.battlefield[i] (Array.getElem_mem hi)
  cases hfd : g.battlefield[i].status.faceDown
  · simp [fastBaseCard, hfd, hnr, hst]
  · simp

private theorem evalLayer4Prepare_clean_pending_empty_rn (g : Game) (o : GameObject)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    (g.evalLayer4Prepare o (some g.layerSummary)).pending = #[] := by
  have hls : g.layerSummary = {} := by simp [layerSummary, heff]
  have hbasic : g.hasActiveBasicLandSetEffect (some {}) = false :=
    hasActiveBasicLandSetEffect_clean_false_rn g (fun src h => ⟨(hbf src h).1, (hbf src h).2.2.2⟩) hcmd heff
  unfold evalLayer4Prepare evalLayer4PrepareWith
  dsimp only
  rw [hls, hcmd]
  simp only [Option.getD_some, hbasic, Bool.or_false, Bool.not_false, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte, Id.run, Bind.bind, Pure.pure]
  rw [forIn_array_noop_rn g.battlefield #[]]
  · have hempty : ∀ (f : GameObject → Array (L4TsSource × Layer4Entry) → Id (ForInStep (Array (L4TsSource × Layer4Entry)))),
        ForIn.forIn (m := Id) (#[] : Array GameObject) #[] f = #[] := fun f => by
      rw [← Array.forIn_toList]; rfl
    cases hfd : o.status.faceDown
    · simp only [fastBaseCard, hfd, hnotRoom, hostat, holm, Bool.false_or, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, Bool.not_true, hempty]
      rw [show (o.printed.keywords.any _) = false from by
        rw [Array.any_eq_false]; intro i hi
        have h := Array.any_eq_false.mp horec i hi
        cases hk : o.printed.keywords[i] <;> (rw [hk] at h; exact h)]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hempty, ite_self]
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hempty]
  · intro src hsrc
    rcases hbf src hsrc with ⟨hsSt, hsLm, hsRec, hsNr⟩
    cases hfd : src.status.faceDown
    · simp only [fastBaseCard, hfd, hsNr, hsSt, hsLm, Bool.false_or, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Array.isEmpty_empty, Bool.not_true]
      rw [show (src.printed.keywords.any _) = false from by
        rw [Array.any_eq_false]; intro i hi
        have h := Array.any_eq_false.mp hsRec i hi
        cases hk : src.printed.keywords[i] <;> (rw [hk] at h; exact h)]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, ite_self]
      rfl
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem evalLayer4Prepare_init_congr_rn (g : Game) (o1 o2 : GameObject)
    (ls? : Option LayerSummary)
    (hfbc : g.fastBaseCard (ls?.getD g.layerSummary).hasCopy o1 = g.fastBaseCard (ls?.getD g.layerSummary).hasCopy o2)
    (hl3 : g.evalLayer3 o1 = g.evalLayer3 o2)
    (hbe : isBestowAura o1 = isBestowAura o2)
    (hfd : o1.status.faceDown = o2.status.faceDown)
    (hcct : o1.status.chosenCardType = o2.status.chosenCardType)
    (hrb : g.isLegendaryRingBearer o1 = g.isLegendaryRingBearer o2) :
    (g.evalLayer4Prepare o1 ls?).initTypes = (g.evalLayer4Prepare o2 ls?).initTypes ∧
    (g.evalLayer4Prepare o1 ls?).initSubs = (g.evalLayer4Prepare o2 ls?).initSubs ∧
    (g.evalLayer4Prepare o1 ls?).initSups = (g.evalLayer4Prepare o2 ls?).initSups := by
  unfold evalLayer4Prepare evalLayer4PrepareWith
  dsimp only
  rw [hfbc, hl3, hbe, hfd, hcct, hrb]
  exact ⟨rfl, rfl, rfl⟩

/-- CR 702.112b / CR 613.1d: On a clean board with no static abilities or living metal on
`o`, battlefield permanents, command-zone objects, or active continuous effects, toggling
`o.status.renowned` leaves Layer 4 `evalLayer4Full` and `evalLayer4` unchanged. -/
theorem evalLayer4Full_clean_renowned_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer4Full { o with status := { o.status with renowned := b } } (some g.layerSummary) =
      g.evalLayer4Full o (some g.layerSummary) := by
  let o' : GameObject := { o with status := { o.status with renowned := b } }
  change g.evalLayer4Full o' (some g.layerSummary) = g.evalLayer4Full o (some g.layerSummary)
  unfold evalLayer4Full
  change (if o.isLkiSnapshot = true then _ else if (!o.isOnBattlefield) = true then _ else _) =
    (if o.isLkiSnapshot = true then _ else if (!o.isOnBattlefield) = true then _ else _)
  by_cases hlki : o.isLkiSnapshot = true
  · simp only [hlki, ↓reduceIte]; rfl
  · simp only [hlki]
    by_cases hbfOn : (!o.isOnBattlefield) = true
    · simp only [hbfOn, ↓reduceIte]
      exact evalLayer4NonBattlefieldWithPeers_renowned_indep g o b
    · simp only [hbfOn]
      have hp' : (g.evalLayer4Prepare o' (some g.layerSummary)).pending = #[] :=
        evalLayer4Prepare_clean_pending_empty_rn g o' hostat hnotRoom holm horec hbf hcmd heff
      have hp : (g.evalLayer4Prepare o (some g.layerSummary)).pending = #[] :=
        evalLayer4Prepare_clean_pending_empty_rn g o hostat hnotRoom holm horec hbf hcmd heff
      rcases evalLayer4Prepare_init_congr_rn g o' o (some g.layerSummary)
          (fastBaseCard_renowned_indep g _ o b) (evalLayer3_renowned_indep g o b) rfl rfl rfl rfl with ⟨ht, hsub, hsup⟩
      unfold evalLayer4Finish evalLayer4FinishWith
      change (if (g.evalLayer4Prepare o' (some g.layerSummary)).pending.isEmpty then _ else _) =
        (if (g.evalLayer4Prepare o (some g.layerSummary)).pending.isEmpty then _ else _)
      rw [hp', hp]
      simp only [Array.isEmpty_empty, ↓reduceIte]
      rw [ht, hsub, hsup]

theorem evalLayer4_clean_renowned_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false)
    (hcmd : g.zoneObjects .command = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer4 { o with status := { o.status with renowned := b } } = g.evalLayer4 o := by
  unfold evalLayer4
  have h1 := evalLayer4Full_clean_renowned_indep g o b hostat hnotRoom holm horec hbf hcmd heff
  have h2 : g.evalLayer4Full { o with status := { o.status with renowned := b } } none =
      g.evalLayer4Full { o with status := { o.status with renowned := b } } (some g.layerSummary) := by
    unfold evalLayer4Full
    cases o.isLkiSnapshot with
    | false => cases o.isOnBattlefield <;> rfl
    | true => rfl
  have h3 : g.evalLayer4Full o none = g.evalLayer4Full o (some g.layerSummary) := by
    unfold evalLayer4Full
    cases o.isLkiSnapshot with
    | false => cases o.isOnBattlefield <;> rfl
    | true => rfl
  rw [h2, h3, h1]

/-- CR 702.112b / CR 613.1f: On a clean board (`battlefield = #[]`, empty command zone,
empty graveyards, empty `activeEffects`) with no static abilities, living metal, or reconfigure on
`o`, toggling `o.status.renowned` leaves `evalLayer6Fast` and `evalLayer6` (keywords, static
abilities, triggered abilities, activated abilities, ward costs, and mana grants) completely
unchanged—renowned confers zero intrinsic abilities. -/
theorem evalLayer6Fast_clean_renowned_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer6Fast { o with status := { o.status with renowned := b } } = g.evalLayer6Fast o := by
  have hbfAll : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false := by
    intro src hsrc; rw [hbf] at hsrc; simp at hsrc
  exact evalLayer6Aux_clean_renowned_indep g false .full 2 o b hostat hnotRoom hbf hcmd hgy heff
    (evalLayer4Full_clean_renowned_indep g o b hostat hnotRoom holm horec hbfAll hcmd heff)

theorem evalLayer6_clean_renowned_indep (g : Game) (o : GameObject) (b : Bool)
    (hostat : o.printed.staticAbilities = #[])
    (hnotRoom : o.printed.isRoomCard = false)
    (holm : o.printed.hasSimpleKeyword (.mechanic .livingMetal) = false)
    (horec : o.printed.hasReconfigure = false)
    (hbf : g.battlefield = #[])
    (hcmd : g.zoneObjects .command = #[])
    (hgy : ∀ pl ∈ g.players, pl.graveyard = #[])
    (heff : g.activeEffects = #[]) :
    g.evalLayer6 { o with status := { o.status with renowned := b } } = g.evalLayer6 o := by
  have hbfAll : ∀ src ∈ g.battlefield,
      src.printed.staticAbilities = #[] ∧ src.printed.hasSimpleKeyword (.mechanic .livingMetal) = false ∧
      src.printed.hasReconfigure = false ∧ src.printed.isRoomCard = false := by
    intro src hsrc; rw [hbf] at hsrc; simp at hsrc
  exact evalLayer6Aux_clean_renowned_indep g true .full 2 o b hostat hnotRoom hbf hcmd hgy heff
    (evalLayer4Full_clean_renowned_indep g o b hostat hnotRoom holm horec hbfAll hcmd heff)

/-- CR 702.112b / CR 613.1f: Installing a Layer 6 ability-removal continuous effect
(`AbilityRemoval.all` or `AbilityRemoval.loseKeywords`) via `Game.applyChange` preserves
`status.renowned` on every object—losing all abilities never un-renowns a permanent. -/
theorem applyChange_loseAllAbilities_preserves_renowned (g : Game) (eid : EffectId)
    (sc : ObjectScope) (rem : AbilityRemoval) (dur : EffectDuration) (evIdx? : Option Nat) :
    PreservesRenowned g
      (g.applyChange (.rules (.continuousEffect (.created eid (.layered sc (.abilities {} rem) dur)))) evIdx?) :=
  applyChange_continuousEffect_preserves_renowned g
    (.created eid (.layered sc (.abilities {} rem) dur)) evIdx?

end Game
end Mtg.Engine
