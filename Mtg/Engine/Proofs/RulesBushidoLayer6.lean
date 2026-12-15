import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.45 Bushido AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesBushidoLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.45 (Bushido)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.45a** (AST, `CountedKeyword.bushido` / `ParamKeywordTag.counted .bushido` canonical
  Oracle name and parsing, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasBushido`, exact `KeywordAbility.expand (.counted .bushido n)` producing the
  sole `"Whenever this creature blocks or becomes blocked, it gets +N/+N until end of turn"`
  triggered ability `bushidoTrigger n` with zero static/activated/special-action/additional-cost/
  alternative-cost/spell-instruction expansions, `usesLookBack = false` and
  `isAttackTrigger = false` per CR 508.3a / 509.3a,c / 603.10, `activeZones = #[.battlefield]`
  per CR 113.6, `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  Layer-3 text-change invariance across `KeywordAbility.counted .bushido n`, `bushidoValues`,
  `bushidoCount`, and `hasBushido`, and `EventObject` LKI consistency)
- **CR 702.45b** (cumulative multiplicity of multiple bushido instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` preserving every identical and distinct
  `.counted .bushido n` instance additively rather than deduplicating, `KeywordAbility.expandAll`
  and `expandedKeywordTriggers` emitting one `bushidoTrigger n` per `.counted .bushido n`
  instance—including `Bushido 0` and mixed keyword arrays—with an exact bijection between
  `bushidoValues ks` and `bushidoTriggerVal?`-extracted triggers in `expandedKeywordTriggers ks`)
- **CR 122.1b** (absence of bushido keyword counters: `CounterKind.grantedKeyword?_ne_bushido`,
  `keywordCounterAbilities_bushidoValues_empty`, `keywordCounterAbilities_hasBushido_false`, and
  `keywordCounterAbilities_bushidoCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down masking and face-up multiplicity preservation, `applyLayer6Removal` across `.all`,
  `.loseIndestructible`, and selective `.loseKeywords` filtering by exact `Bushido N`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode trigger expansion, `evalLayer6Fast` vs. `evalLayer6` agreement
  on both keywords and triggers, and `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesBushido`, which adds CR 702.45a–b trigger-pattern
matching (`flattenDisjuncts`, `BatchEventMask`, `patternCouldMatchMask`, `matchCombatPattern`,
`matchAtomicPattern` for both `.blocks (.sameAs .this)` and `.becomesBlocked (.sameAs .this)`),
non-attack-trigger exclusion, trigger conditions, and CR 603.2d trigger doubling
(`triggerConditionHolds`, `extraTriggerCopies`, `enqueueWaitingTriggers`), Declare Blockers
`blockersDeclared` / `becameBlocked` / `remainedUnblocked` / `removedFromCombat` state reducers
(CR 506.4 / 509.1g–h / 509.3a,c), trigger-resolution effect installation (`execInstallEffect`,
`pumpPermanent`, CR 113.7a / 400.7 / 611.2a,c / 702.26b), Layer 7c `+N/+N` P/T evaluation and
Layer 7d P/T-switch ordering (`pumpOf`, `snapshotPT`, CR 613.4c–d), and CR 514.2 cleanup expiry.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Bushido n` keyword ability (CR 702.45a). -/
def bushido (n : Nat) : KeywordAbility := .counted .bushido n

end Keyword

namespace KeywordAbility

/-- The CR 702.45a triggered ability expanded from `Bushido n`:
`"Whenever this creature blocks or becomes blocked, it gets +N/+N until end of turn."` -/
def bushidoTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this))
    effect := { body := Instruction.pumpFixed .this (Int.ofNat n) (Int.ofNat n) } }

/-- True when `ks` contains any `Bushido N` keyword ability (CR 702.45a). -/
def hasBushido (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted .bushido _ => true | _ => false

/-- Individual bushido values `n` for each `.counted .bushido n` instance in `ks`, preserving
order and multiplicity (CR 702.45a–b). -/
def bushidoValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .bushido n => some n | _ => none

/-- Total number of `Bushido N` instances in `ks` (CR 702.45b: each triggers separately). -/
def bushidoCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .counted .bushido _ => acc + 1 | _ => acc) 0

/-- Extract `n` when `tr` is the exact CR 702.45a Bushido trigger `bushidoTrigger n`. -/
def bushidoTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever, .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this) 1), .perOccurrence,
    none, [.battlefield], .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn .this
      (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat m)))) =>
    if n == m then some n else none
  | _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Bushido N` keyword ability in Layer 6 (CR 702.45a). -/
def hasBushido (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasBushido (g.currentKeywords o)

/-- Individual bushido values for each `.counted .bushido n` instance currently on `o` in Layer 6,
preserving order and multiplicity (CR 702.45a–b). -/
def bushidoValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.bushidoValues (g.currentKeywords o)

/-- Number of `Bushido N` instances currently on `o` in Layer 6 (CR 702.45b). -/
def bushidoCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.bushidoCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `KeywordAbility.counted .bushido` -/

private def isBushidoKw : KeywordAbility → Bool
  | .counted .bushido _ => true
  | _ => false

private def bushidoVal? : KeywordAbility → Option Nat
  | .counted .bushido n => some n
  | _ => none

private theorem countedKeyword_beq_bushido_iff (ck : CountedKeyword) :
    (ck == CountedKeyword.bushido) = true ↔ ck = .bushido := by
  cases ck <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem paramKeywordTag_beq_counted_bushido_iff (pt : ParamKeywordTag) :
    (pt == ParamKeywordTag.counted .bushido) = true ↔ pt = .counted .bushido := by
  cases pt with
  | counted ck =>
    change (ck == CountedKeyword.bushido) = true ↔ ParamKeywordTag.counted ck = .counted .bushido
    rw [countedKeyword_beq_bushido_iff]
    exact ⟨fun h => congrArg ParamKeywordTag.counted h, fun h => ParamKeywordTag.counted.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem hasBushido_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasBushido ks = ks.toList.any isBushidoKw := by
  unfold KeywordAbility.hasBushido
  rw [← Array.any_toList]
  rfl

private theorem list_bushidoCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .counted .bushido _ => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap bushidoVal?).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | counted ck n =>
      cases ck with
      | bushido =>
        rw [ih (init + 1)]
        simp [bushidoVal?]
        omega
      | _ =>
        rw [ih init]
        rfl
    | _ =>
      rw [ih init]
      rfl

private theorem bushidoCount_eq_filterMap_length (arr : Array KeywordAbility) :
    KeywordAbility.bushidoCount arr = (arr.toList.filterMap bushidoVal?).length := by
  unfold KeywordAbility.bushidoCount
  rw [← Array.foldl_toList, list_bushidoCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem bushidoValues_eq_toList_filterMap (ks : Array KeywordAbility) :
    (KeywordAbility.bushidoValues ks).toList = ks.toList.filterMap bushidoVal? := by
  unfold KeywordAbility.bushidoValues
  rw [Array.toList_filterMap]
  rfl

private theorem bushidoValues_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.bushidoValues (ks.push k) =
      match k with
      | .counted .bushido n => (KeywordAbility.bushidoValues ks).push n
      | _ => KeywordAbility.bushidoValues ks := by
  apply Array.ext'
  rw [bushidoValues_eq_toList_filterMap, Array.toList_push, List.filterMap_append]
  cases k with
  | counted ck n =>
    cases ck with
    | bushido => simp [bushidoVal?, bushidoValues_eq_toList_filterMap]
    | _ => simp [bushidoVal?, bushidoValues_eq_toList_filterMap]
  | _ =>
    simp [bushidoVal?, bushidoValues_eq_toList_filterMap]

private theorem bushidoValues_append (a b : Array KeywordAbility) :
    KeywordAbility.bushidoValues (a ++ b) =
      KeywordAbility.bushidoValues a ++ KeywordAbility.bushidoValues b := by
  apply Array.ext'
  rw [bushidoValues_eq_toList_filterMap, Array.toList_append, Array.toList_append,
    List.filterMap_append, bushidoValues_eq_toList_filterMap, bushidoValues_eq_toList_filterMap]

private theorem list_filterMap_bushidoVal_length_filter_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    ((xs.filter p).filterMap bushidoVal?).length ≤ (xs.filterMap bushidoVal?).length := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hval : bushidoVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega
    | true =>
      simp only [↓reduceIte]
      cases hval : bushidoVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega

private theorem array_filter_bushidoCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.bushidoCount (ks.filter p) ≤ KeywordAbility.bushidoCount ks := by
  rw [bushidoCount_eq_filterMap_length, bushidoCount_eq_filterMap_length, Array.toList_filter]
  exact list_filterMap_bushidoVal_length_filter_le ks.toList p

/-! ### 1. CR 702.45a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.45a: Canonical Oracle text name of `CountedKeyword.bushido`. -/
theorem bushido_oracleName : CountedKeyword.bushido.oracleName = "bushido" := rfl

/-- CR 702.45a: `CountedKeyword.bushido` belongs to `CountedKeyword.all`. -/
theorem bushido_mem_all : CountedKeyword.bushido ∈ CountedKeyword.all := by
  simp [CountedKeyword.all]

/-- CR 702.45a: `CountedKeyword.ofOracle?` parses `"bushido"` to `some .bushido`. -/
theorem bushido_ofOracle? : CountedKeyword.ofOracle? "bushido" = some .bushido := rfl

/-- CR 702.45b: Multiple instances of bushido are cumulative (`CountedKeyword.isCumulative = true`). -/
theorem bushido_isCumulative : CountedKeyword.bushido.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.45a: Canonical Oracle text name of `ParamKeywordTag.counted .bushido`. -/
theorem counted_bushido_oracleName :
    (ParamKeywordTag.counted .bushido).oracleName = "bushido" := rfl

/-- CR 702.45a: `ParamKeywordTag.ofOracle?` parses `"bushido"` to `some (.counted .bushido)`. -/
theorem counted_bushido_ofOracle? :
    ParamKeywordTag.ofOracle? "bushido" = some (.counted .bushido) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "bushido".trimAscii.copy = "bushido" :=
    trimAscii_copy_eq_self_of_no_ws "bushido" (by decide)
  have hlow : "bushido".map Char.toLower = "bushido" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.45a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Bushido"` to
`some (.counted .bushido)`. -/
theorem counted_bushido_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Bushido" = some (.counted .bushido) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Bushido".trimAscii.copy = "Bushido" :=
    trimAscii_copy_eq_self_of_no_ws "Bushido" (by decide)
  have hlow : "Bushido".map Char.toLower = "bushido" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.45a: Layer-3 text-changing effects leave `CountedKeyword.bushido`
unchanged. -/
theorem applyTextChanges_countedKeyword_bushido (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.bushido = CountedKeyword.bushido := rfl

/-- CR 612.2 / 613.1c / 702.45a: Layer-3 text-changing effects leave `KeywordAbility.counted .bushido n`
completely unchanged. -/
theorem applyTextChanges_bushido (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .bushido n) =
      KeywordAbility.counted .bushido n := by
  change (if tcs.isEmpty then KeywordAbility.counted .bushido n
          else KeywordAbility.counted .bushido n) = KeywordAbility.counted .bushido n
  split <;> rfl

private theorem applyTextChanges_keywordAbility_bushidoVal? (tcs : Array TextChange)
    (k : KeywordAbility) :
    bushidoVal? (HasTextChange.applyTextChanges tcs k) = bushidoVal? k := by
  by_cases hemp : tcs.isEmpty = true
  · change bushidoVal? (if tcs.isEmpty then k else _) = bushidoVal? k
    simp [hemp]
  · cases k with
    | counted ck n =>
      cases ck with
      | bushido => rw [applyTextChanges_bushido]
      | _ =>
        change bushidoVal? (if tcs.isEmpty then _ else KeywordAbility.counted _ _) = none
        simp [hemp, bushidoVal?]
    | simple _ | hexproof _ | ward _ | protection _ | landwalk _ | toxic _ | affinity _
    | equip _ _ | cycling _ _ | kicker _ | gift _ | flashback _ | morph _ | impending _ _
    | sneak _ | crew _ | teamwork _ | beamMeUp _ | squad _ | multikicker _ | suspend _ _
    | replicate _ | livingWeapon | assist | demonstrate | startYourEngines | evoke _
    | escape _ | champion _ | overload _ | webSlinging _ | mayhem _ | unearth _
    | miracle _ | escalate _ | entwine _ | echo _ | encore _ | bestow _ | partnerLabel _
    | partnerWith _ | foretell _ | companion _ | cumulativeUpkeep _ | outlast _
    | warp _ | ninjutsu _ | commanderNinjutsu _ | blitz _ | dash _ | spectacle _
    | reinforce _ _ | transfigure _ | transmute _ | harmonize _ | eternalize _
    | embalm _ | firebendingX _ | mobilizeX _ | madness _ | emerge _ | disturb _
    | splice _ _ | freerunning _ | levelUp _ | playtest _ =>
      change bushidoVal? (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- CR 612.2 / 613.1c / 702.45a: Empty Layer-3 text changes leave `KeywordAbility.bushidoTrigger n`
unchanged. -/
theorem applyTextChanges_empty_bushidoTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.bushidoTrigger n) =
      KeywordAbility.bushidoTrigger n := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.45b: Multiple instances of bushido on the same creature trigger separately. -/
theorem bushido_isCumulative (n : Nat) :
    (KeywordAbility.counted .bushido n).isCumulative = true := rfl

/-- CR 702.45a: Keyword-tag matching for `Bushido N` (`"with bushido"` / `"without bushido"`). -/
theorem matchesTag_bushido (n : Nat) :
    (KeywordAbility.counted .bushido n).matchesTag (.param (.counted .bushido)) = true := rfl

/-- CR 702.45a: `Bushido N` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_bushido_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .bushido n).matchesTag (.simple sk) = false := rfl

/-- CR 702.45a: `Bushido N` matches a parameterized tag `.param pt` iff `pt = .counted .bushido`. -/
theorem matchesTag_bushido_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .bushido n).matchesTag (.param pt) = true ↔ pt = .counted .bushido := by
  cases pt with
  | counted ck =>
    change (CountedKeyword.bushido == ck) = true ↔ ParamKeywordTag.counted ck = .counted .bushido
    cases ck <;>
      first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.45a: A `KeywordAbility` matches `.param (.counted .bushido)` iff it is `.counted .bushido n`
for some `n : Nat`. -/
theorem matchesTag_eq_param_bushido_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .bushido)) = true ↔ ∃ n, kw = .counted .bushido n := by
  cases kw with
  | counted ck n =>
    change (ck == CountedKeyword.bushido) = true ↔ ∃ m, KeywordAbility.counted ck n = .counted .bushido m
    rw [countedKeyword_beq_bushido_iff]
    constructor
    · rintro rfl; exact ⟨n, rfl⟩
    · rintro ⟨m, h⟩; exact (KeywordAbility.counted.inj h).1
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
    | _ => exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun ⟨_, h⟩ => nomatch h⟩

/-- CR 702.45a: `KeywordAbility.hasTag ks (.param (.counted .bushido))` agrees identically with
`KeywordAbility.hasBushido ks`. -/
theorem hasTag_bushido_eq_hasBushido (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .bushido)) = KeywordAbility.hasBushido ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag
  rw [hasBushido_eq_any_list, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hmt⟩
    rcases (matchesTag_eq_param_bushido_iff k).mp hmt with ⟨n, rfl⟩
    exact ⟨.counted .bushido n, hk, rfl⟩
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | bushido => exact ⟨.counted .bushido n, hk, rfl⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his

/-- CR 702.45a: `Bushido N` expands purely to its `"blocks or becomes blocked"` `+N/+N`
until-end-of-turn triggered ability (`bushidoTrigger n`), with no static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_bushido_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities = #[bushidoTrigger n] ∧
    (KeywordAbility.expand (.counted .bushido n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .bushido n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.45a / 508.3a / 509.3a,c / 603.10: Bushido's `"blocks or becomes blocked"` trigger
pattern is neither a look-back trigger nor an attack trigger. -/
theorem expand_bushido_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .bushido n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  simp [KeywordAbility.expand, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.45a / 113.6 / 115.10a / 509.3a,c / 603.4 / 605.1b / 611.2 / 613.4c / 514.2:
Structural contract of `bushidoTrigger n`: a battlefield-only, non-targeting, non-mana,
unconditional (`interveningIf? = none`), unlimited, `.perOccurrence` `"Whenever"` triggered
ability with pattern `.or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this))` whose body
installs `+N/+N` until end of turn on `.this`. -/
theorem bushidoTrigger_fields (n : Nat) :
    (bushidoTrigger n).word = .whenever ∧
    (bushidoTrigger n).pattern = .or (.blocks (.sameAs .this)) (.becomesBlocked (.sameAs .this)) ∧
    (bushidoTrigger n).grouping = .perOccurrence ∧
    (bushidoTrigger n).interveningIf? = none ∧
    (bushidoTrigger n).activeZones = #[.battlefield] ∧
    (bushidoTrigger n).limit = .unlimited ∧
    (bushidoTrigger n).effect.targets = .none ∧
    (bushidoTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (.const (Int.ofNat n)) (.const (Int.ofNat n)))) ∧
    (bushidoTrigger n).onceEachTurn = false ∧
    (bushidoTrigger n).onceEver = false ∧
    (bushidoTrigger n).optionalOnceEachTurn = false ∧
    (bushidoTrigger n).isManaAbility = false ∧
    (bushidoTrigger n).isManaSpentCastScry = false := by
  have hmana : (bushidoTrigger n).isManaAbility = false := by
    simp [bushidoTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `bushidoTriggerVal?` recovers `some n` from `bushidoTrigger n`. -/
theorem bushidoTriggerVal?_bushidoTrigger (n : Nat) :
    bushidoTriggerVal? (bushidoTrigger n) = some n := by
  change (if n == n then some n else none) = some n
  simp

/-- `bushidoTriggerVal? tr = some n` iff `tr = bushidoTrigger n`. -/
theorem bushidoTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    bushidoTriggerVal? tr = some n ↔ tr = bushidoTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩⟩
    unfold bushidoTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i k m hzones hslots hcross
      split at h
      next heq =>
        have hkm : k = m := beq_iff_eq.mp heq
        subst hkm
        injection h with hnk
        subst hnk
        have hz : zones = #[.battlefield] := Array.ext' hzones
        have hs : slots = #[] := Array.ext' hslots
        have hc : cross = #[] := Array.ext' hcross
        rw [hz, hs, hc]
        rfl
      next => exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact bushidoTriggerVal?_bushidoTrigger n

/-- `bushidoTrigger` is injective in `n` (distinct `Bushido n` and `Bushido m` produce distinct
triggered abilities). -/
theorem bushidoTrigger_injective {n m : Nat} (h : bushidoTrigger n = bushidoTrigger m) : n = m := by
  have h1 := congrArg bushidoTriggerVal? h
  simp [bushidoTriggerVal?_bushidoTrigger] at h1
  exact h1

/-- CR 612.2 / 613.1c / 702.45a–b: Layer-3 text-changing effects preserve `bushidoValues`
identically across any keyword array. -/
theorem bushidoValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.bushidoValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.bushidoValues ks := by
  change KeywordAbility.bushidoValues
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · apply Array.ext'
    rw [bushidoValues_eq_toList_filterMap, bushidoValues_eq_toList_filterMap,
      Array.toList_map, List.filterMap_map]
    congr 1
    funext k
    exact HasTextChange.applyTextChanges_keywordAbility_bushidoVal? tcs k

/-- CR 612.2 / 613.1c / 702.45b: Layer-3 text-changing effects preserve `bushidoCount` identically. -/
theorem bushidoCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.bushidoCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.bushidoCount ks := by
  rw [bushidoCount_eq_filterMap_length, bushidoCount_eq_filterMap_length,
    ← bushidoValues_eq_toList_filterMap, ← bushidoValues_eq_toList_filterMap,
    bushidoValues_applyTextChanges]

/-- CR 612.2 / 613.1c / 702.45a: Layer-3 text-changing effects neither add nor remove Bushido. -/
theorem hasBushido_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasBushido (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasBushido ks := by
  apply Bool.eq_iff_iff.mpr
  rw [hasBushido_eq_any_list, hasBushido_eq_any_list]
  have hiff : ∀ arr : Array KeywordAbility,
      arr.toList.any isBushidoKw = true ↔ 0 < (KeywordAbility.bushidoValues arr).size := by
    intro arr
    rw [List.any_eq_true, ← Array.length_toList, bushidoValues_eq_toList_filterMap,
      List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨k, hk, his⟩
      cases k with
      | counted ck n =>
        cases ck with
        | bushido => exact ⟨n, List.mem_filterMap.mpr ⟨.counted .bushido n, hk, rfl⟩⟩
        | _ => exact Bool.noConfusion his
      | _ => exact Bool.noConfusion his
    · rintro ⟨n, hn⟩
      rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
      cases k with
      | counted ck m =>
        cases ck with
        | bushido => exact ⟨.counted .bushido m, hk, rfl⟩
        | _ => simp [bushidoVal?] at hval
      | _ => simp [bushidoVal?] at hval
  rw [hiff, hiff, bushidoValues_applyTextChanges]

/-! ### 2. CR 702.45b — Cumulativity & Multiplicity Preservation -/

/-- CR 702.45b: `bushidoCount ks` equals `(bushidoValues ks).size`. -/
theorem bushidoCount_eq_bushidoValues_size (ks : Array KeywordAbility) :
    KeywordAbility.bushidoCount ks = (KeywordAbility.bushidoValues ks).size := by
  rw [bushidoCount_eq_filterMap_length, ← bushidoValues_eq_toList_filterMap, Array.length_toList]

/-- CR 702.45a: `hasBushido ks = true` iff `ks` contains `.counted .bushido n` for some `n`. -/
theorem hasBushido_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasBushido ks = true ↔ ∃ n, KeywordAbility.counted .bushido n ∈ ks := by
  rw [hasBushido_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | bushido => exact ⟨n, Array.mem_toList_iff.mp hk⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his
  · rintro ⟨n, hn⟩
    exact ⟨.counted .bushido n, Array.mem_toList_iff.mpr hn, rfl⟩

/-- `0 < bushidoCount ks` iff `hasBushido ks = true`. -/
theorem bushidoCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.bushidoCount ks ↔ KeywordAbility.hasBushido ks = true := by
  rw [bushidoCount_eq_filterMap_length, List.length_pos_iff_exists_mem, hasBushido_iff_exists_mem]
  constructor
  · rintro ⟨n, hn⟩
    rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
    cases k with
    | counted ck m =>
      cases ck with
      | bushido => exact ⟨m, Array.mem_toList_iff.mp hk⟩
      | _ => simp [bushidoVal?] at hval
    | _ => simp [bushidoVal?] at hval
  · rintro ⟨n, hn⟩
    exact ⟨n, List.mem_filterMap.mpr ⟨.counted .bushido n, Array.mem_toList_iff.mpr hn, rfl⟩⟩

/-- CR 702.45b / 113.2c: Adding `.counted .bushido n` always pushes a new entry (never
deduplicating against existing Bushido instances). -/
theorem add_bushido (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .bushido n) = ks.push (.counted .bushido n) := rfl

/-- CR 702.45b: Adding `.counted .bushido n` appends `n` to `bushidoValues`. -/
theorem bushidoValues_add_bushido (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.bushidoValues (KeywordAbility.add ks (.counted .bushido n)) =
      (KeywordAbility.bushidoValues ks).push n := by
  rw [add_bushido, bushidoValues_push]

/-- CR 702.45b: Adding any keyword `k` appends `n` to `bushidoValues` iff `k = .counted .bushido n`,
and leaves `bushidoValues` unchanged otherwise. -/
theorem bushidoValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.bushidoValues (KeywordAbility.add ks k) =
      match k with
      | .counted .bushido n => (KeywordAbility.bushidoValues ks).push n
      | _ => KeywordAbility.bushidoValues ks := by
  cases k with
  | counted ck n =>
    cases ck with
    | bushido => exact bushidoValues_add_bushido ks n
    | _ =>
      unfold KeywordAbility.add
      split
      · rw [bushidoValues_push]
      · rfl
  | _ =>
    unfold KeywordAbility.add
    split
    · rw [bushidoValues_push]
    · rfl

/-- CR 702.45b: Adding `.counted .bushido n` strictly increments `bushidoCount` by `1`. -/
theorem bushidoCount_add_bushido (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.bushidoCount (KeywordAbility.add ks (.counted .bushido n)) =
      KeywordAbility.bushidoCount ks + 1 := by
  rw [bushidoCount_eq_bushidoValues_size, bushidoCount_eq_bushidoValues_size,
    bushidoValues_add_bushido, Array.size_push]

/-- CR 702.45b: Adding any keyword `k` increments `bushidoCount` by `1` iff `k` is a Bushido
instance, and preserves it otherwise. -/
theorem bushidoCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.bushidoCount (KeywordAbility.add ks k) =
      KeywordAbility.bushidoCount ks + match k with | .counted .bushido _ => 1 | _ => 0 := by
  rw [bushidoCount_eq_bushidoValues_size, bushidoCount_eq_bushidoValues_size, bushidoValues_add]
  cases k with
  | counted ck n => cases ck <;> simp
  | _ => simp

/-- CR 702.45b: Merging two bushido instances retains both entries (even for identical `n`). -/
theorem merge_bushido_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .bushido n] #[.counted .bushido m] =
      #[.counted .bushido n, .counted .bushido m] := rfl

/-- CR 702.45b: Merging `a` and `b` concatenates their `bushidoValues` in order. -/
theorem bushidoValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.bushidoValues (KeywordAbility.merge a b) =
      KeywordAbility.bushidoValues a ++ KeywordAbility.bushidoValues b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.bushidoValues (xs.foldl add acc) =
        KeywordAbility.bushidoValues acc ++ (xs.filterMap bushidoVal?).toArray by
    have h := this b.toList a
    rw [← bushidoValues_eq_toList_filterMap] at h
    simpa using h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, bushidoValues_add]
    cases k with
    | counted ck n =>
      cases ck with
      | bushido =>
        apply Array.ext'
        simp [bushidoVal?]
      | _ => rfl
    | _ => rfl

/-- Merging two keyword arrays has Bushido iff either input array has Bushido. -/
theorem merge_hasBushido_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasBushido (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasBushido a = true ∨ KeywordAbility.hasBushido b = true := by
  rw [← bushidoCount_pos_iff, ← bushidoCount_pos_iff, ← bushidoCount_pos_iff,
    bushidoCount_eq_bushidoValues_size, bushidoCount_eq_bushidoValues_size,
    bushidoCount_eq_bushidoValues_size, bushidoValues_merge, Array.size_append]
  omega

/-- CR 702.45b: Merging `a` and `b` adds their Bushido counts exactly. -/
theorem bushidoCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.bushidoCount (KeywordAbility.merge a b) =
      KeywordAbility.bushidoCount a + KeywordAbility.bushidoCount b := by
  rw [bushidoCount_eq_bushidoValues_size, bushidoCount_eq_bushidoValues_size,
    bushidoCount_eq_bushidoValues_size, bushidoValues_merge, Array.size_append]

/-- CR 702.45b: Merging an array of keyword arrays via `KeywordAbility.mergeAll` adds their
Bushido counts across every input array. -/
theorem bushidoCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.bushidoCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.bushidoCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.bushidoCount (xs.foldl merge acc) =
        xs.foldl (fun n ks => n + KeywordAbility.bushidoCount ks)
          (KeywordAbility.bushidoCount acc) by
    have h := this kss.toList #[]
    simpa [KeywordAbility.bushidoCount] using h
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, bushidoCount_merge]

private theorem mergeAll_triggeredAbilities_foldl_bu (xs : List ExpandedKeyword)
    (acc : ExpandedKeyword) :
    (xs.foldl ExpandedKeyword.merge acc).triggeredAbilities =
      acc.triggeredAbilities ++
        (xs.foldl ExpandedKeyword.merge ExpandedKeyword.empty).triggeredAbilities := by
  induction xs generalizing acc with
  | nil => simp [ExpandedKeyword.empty]
  | cons e rest ih =>
    simp only [List.foldl_cons]
    rw [ih (ExpandedKeyword.merge acc e), ih (ExpandedKeyword.merge ExpandedKeyword.empty e)]
    simp [ExpandedKeyword.merge, ExpandedKeyword.empty, Array.append_assoc]

private theorem expandAll_push_triggeredAbilities_bu (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    (KeywordAbility.expandAll (ks.push k)).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities ++ (KeywordAbility.expand k).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_push, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- `KeywordAbility.expandAll (a ++ b)` concatenates the `triggeredAbilities` of `expandAll a`
and `expandAll b`. -/
theorem expandAll_append_triggeredAbilities_bu (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_triggeredAbilities_foldl_bu (b.map expand).toList _

/-- CR 702.45a–b: Pushing `.counted .bushido n` onto `ks` appends `bushidoTrigger n` onto
`(KeywordAbility.expandAll ks).triggeredAbilities`. -/
theorem expandAll_push_bushido_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .bushido n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (bushidoTrigger n) := by
  rw [expandAll_push_triggeredAbilities_bu, (expand_bushido_triggered n).1]
  simp

/-- CR 702.45a–b: Expanding `k` identical instances of `.counted .bushido n` produces `k` separate
copies of `bushidoTrigger n`. -/
theorem expandAll_replicate_bushido_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .bushido n))).triggeredAbilities =
      Array.replicate k (bushidoTrigger n) := by
  induction k with
  | zero =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_bushido_triggeredAbilities, ih, Array.replicate_succ]

/-- CR 702.45a–b: Expanding any array of Bushido instances `ns.map (.counted .bushido)` (identical
or distinct values, including `Bushido 0`) produces exactly `ns.map bushidoTrigger`. -/
theorem expandAll_map_bushido_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .bushido))).triggeredAbilities =
      ns.map bushidoTrigger := by
  suffices ∀ (xs : List Nat),
      (KeywordAbility.expandAll (xs.toArray.map (KeywordAbility.counted .bushido))).triggeredAbilities =
        xs.toArray.map bushidoTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandAll_append_triggeredAbilities_bu, ih, Array.map_append]
    congr 1
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.merge,
      ExpandedKeyword.empty, (expand_bushido_triggered n).1]

end KeywordAbility

namespace EventObject

/-- CR 702.45a / 113.7a: An `EventObject` snapshot has Bushido iff its recorded `keywords`
contains `.counted .bushido n` for some `n`. -/
theorem hasBushido_iff_mem (eo : EventObject) :
    KeywordAbility.hasBushido eo.keywords = true ↔ ∃ n, KeywordAbility.counted .bushido n ∈ eo.keywords :=
  KeywordAbility.hasBushido_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Bushido Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grant Bushido. -/
theorem grantedKeyword?_ne_bushido (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .bushido n) := by
  cases ck <;> simp [CounterKind.grantedKeyword?]

end CounterKind

namespace Game

private theorem bushidoValues_replicate_nonBushido (m : Nat) (kw : KeywordAbility)
    (hnon : ∀ n, kw ≠ .counted .bushido n) :
    KeywordAbility.bushidoValues (Array.replicate m kw) = #[] := by
  induction m with
  | zero => simp [KeywordAbility.bushidoValues]
  | succ k ih =>
    rw [Array.replicate_succ, bushidoValues_push]
    cases kw with
    | counted ck n =>
      cases ck with
      | bushido => exact absurd rfl (hnon n)
      | _ => exact ih
    | _ => exact ih

private theorem keywordCounterAbilities_bushidoValues_aux (o : GameObject) :
    KeywordAbility.bushidoValues (Game.keywordCounterAbilities o) = #[] := by
  unfold Game.keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.bushidoValues]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoBu : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ n, p.2 ≠ .counted .bushido n := by
      intro p hp n heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact CounterKind.grantedKeyword?_ne_bushido k n (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ n, p.2 ≠ .counted .bushido n) →
        KeywordAbility.bushidoValues acc = #[] →
        KeywordAbility.bushidoValues
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoBu rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.bushidoValues_merge, hacc, Array.empty_append]
        have hkw : ∀ n, kw ≠ .counted .bushido n := hall (k, kw) List.mem_cons_self
        split
        · exact bushidoValues_replicate_nonBushido _ kw hkw
        · exact bushidoValues_replicate_nonBushido 1 kw hkw
      · exact hacc

/-- CR 122.1b: `Game.keywordCounterAbilities o` never contains any Bushido value. -/
theorem keywordCounterAbilities_bushidoValues_empty (o : GameObject) :
    KeywordAbility.bushidoValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_bushidoValues_aux o

/-- CR 122.1b: `Game.keywordCounterAbilities o` never grants Bushido (`hasBushido = false`). -/
theorem keywordCounterAbilities_hasBushido_false (o : GameObject) :
    KeywordAbility.hasBushido (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.bushidoCount_pos_iff _).mpr h
  rw [KeywordAbility.bushidoCount_eq_bushidoValues_size,
    keywordCounterAbilities_bushidoValues_empty] at hpos
  simp at hpos

/-- CR 122.1b: `Game.keywordCounterAbilities o` contributes `0` Bushido instances. -/
theorem keywordCounterAbilities_bushidoCount_zero (o : GameObject) :
    KeywordAbility.bushidoCount (Game.keywordCounterAbilities o) = 0 := by
  rw [KeywordAbility.bushidoCount_eq_bushidoValues_size,
    keywordCounterAbilities_bushidoValues_empty]
  rfl

/-! ### 4. CR 702.45a–b / CR 101.2 / CR 113.2c / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 702.178b / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / 702.45a / 702.178b: `keywordFunctionsInZone` classifies `Bushido N` as
battlefield-only (so `Max speed —` off-battlefield self-grants never grant Bushido outside the
battlefield). -/
theorem keywordFunctionsInZone_bushido (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .bushido n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.45a: `expandedKeywordTriggers` expands a single `Bushido N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_bushido_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .bushido n] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities := rfl

/-- CR 702.45b: `expandedKeywordTriggers` preserves multiplicity for multiple `Bushido`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_bushido_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .bushido n, .counted .bushido m] =
      (KeywordAbility.expand (.counted .bushido n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .bushido m)).triggeredAbilities := rfl

private def expandKwTrigStepBu (acc : Array TriggeredAbility) (k : KeywordAbility) :
    Array TriggeredAbility :=
  match k with
  | .simple .exalted | .simple .decayed | .simple .myriad | .simple .undying
  | .simple (.mechanic .persist)
  | .simple (.mechanic .battleCry) | .simple (.mechanic .melee)
  | .simple (.mechanic .storm) | .simple (.mechanic .increment)
  | .simple (.mechanic .gravestorm) | .simple (.mechanic .evolve)
  | .simple (.mechanic .ingest) | .simple (.mechanic .mentor)
  | .simple (.mechanic .jobSelect) | .simple (.mechanic .forMirrodin)
  | .simple (.mechanic .dethrone) | .simple (.mechanic .flanking)
  | .simple (.mechanic .training) | .simple (.mechanic .ravenous)
  | .simple (.mechanic .soulbond) | .simple (.mechanic .exploit)
  | .demonstrate | .livingWeapon
  | .squad _ | .suspend _ _ | .replicate _ | .cumulativeUpkeep _
  | .evoke _ | .champion _ | .echo _ | .partnerWith _
  | .counted .hideaway _ | .counted .vanishing _ | .counted .firebending _
  | .firebendingX _
  | .counted .annihilator _ | .counted .graft _ | .counted .modular _
  | .counted .afterlife _ | .counted .bushido _ | .counted .poisonous _
  | .counted .frenzy _ | .counted .afflict _ | .counted .rampage _
  | .counted .soulshift _ | .counted .fading _ | .counted .fabricate _
  | .counted .renown _ | .counted .mobilize _ | .mobilizeX _ | .gift _ =>
    acc ++ (KeywordAbility.expand k).triggeredAbilities
  | _ => acc

private theorem expandedKeywordTriggers_eq_foldl_bu (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepBu #[] := rfl

private theorem expandKwTrigStepBu_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepBu (a ++ b) k = a ++ expandKwTrigStepBu b k := by
  unfold expandKwTrigStepBu
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_bu (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepBu acc = acc ++ xs.foldl expandKwTrigStepBu #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepBu #[] k)]
    have hstep : expandKwTrigStepBu acc k = acc ++ expandKwTrigStepBu #[] k := by
      simpa using expandKwTrigStepBu_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_bu (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_bu, expandedKeywordTriggers_eq_foldl_bu,
    expandedKeywordTriggers_eq_foldl_bu, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_bu b.toList _

/-- CR 702.45a–b: Pushing `.counted .bushido n` onto `ks` appends `bushidoTrigger n` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_bushido (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .bushido n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.bushidoTrigger n) := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_bu, expandedKeywordTriggers_bushido_singleton]
  simp [KeywordAbility.expand, KeywordAbility.bushidoTrigger]

/-- CR 702.45b: `expandedKeywordTriggers` on `k` identical instances of `Bushido n` produces
`k` copies of `bushidoTrigger n`. -/
theorem expandedKeywordTriggers_bushido_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .bushido n)) =
      Array.replicate k (KeywordAbility.bushidoTrigger n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_bushido, ih, Array.replicate_succ]

/-- CR 702.45a–b: `expandedKeywordTriggers` on any array of Bushido instances
`ns.map (.counted .bushido)` produces exactly `ns.map bushidoTrigger` (preserving order,
multiplicity, mixed values, and `Bushido 0`). -/
theorem expandedKeywordTriggers_bushido_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .bushido)) =
      ns.map KeywordAbility.bushidoTrigger := by
  suffices ∀ (xs : List Nat),
      expandedKeywordTriggers (xs.toArray.map (KeywordAbility.counted .bushido)) =
        xs.toArray.map KeywordAbility.bushidoTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil => simp [expandedKeywordTriggers]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandedKeywordTriggers_append_bu, ih, Array.map_append]
    congr 1
    simp [expandedKeywordTriggers, KeywordAbility.expand, KeywordAbility.bushidoTrigger]

private theorem expand_nonBushido_bushidoTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .bushido n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.bushidoTriggerVal? = #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> rfl
    | playtest pk =>
      cases pk <;> rfl
    | _ => rfl
  | playtest pk =>
    cases pk <;> rfl
  | counted ck n =>
    cases ck with
    | bushido => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

private theorem expandKwTrigStepBu_empty_nonBushido (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .bushido n) :
    (expandKwTrigStepBu #[] k).filterMap KeywordAbility.bushidoTriggerVal? = #[] := by
  have h : expandKwTrigStepBu #[] k = #[] ∨
      expandKwTrigStepBu #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStepBu
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonBushido_bushidoTriggerVal?_empty k hnon

/-- CR 702.45a–b: Across ANY keyword array `ks` (containing Bushido alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `bushidoTriggerVal?` recovers the exact
`KeywordAbility.bushidoValues ks` array in order and multiplicity. -/
theorem expandedKeywordTriggers_filterMap_bushidoTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.bushidoTriggerVal? =
      KeywordAbility.bushidoValues ks := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filterMap KeywordAbility.bushidoTriggerVal? =
        KeywordAbility.bushidoValues xs.toArray by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_bu, bushidoValues_append]
    have hfmApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filterMap KeywordAbility.bushidoTriggerVal? =
          u.filterMap KeywordAbility.bushidoTriggerVal? ++
            v.filterMap KeywordAbility.bushidoTriggerVal? := fun u v => by
      apply Array.ext'
      simp
    rw [hfmApp, ih]
    congr 1
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStepBu #[] k := by
      rw [expandedKeywordTriggers_eq_foldl_bu]
      rfl
    rw [hsingle]
    by_cases hbu : ∃ n, k = .counted .bushido n
    · rcases hbu with ⟨n, rfl⟩
      have h1 : expandKwTrigStepBu #[] (.counted .bushido n) = #[KeywordAbility.bushidoTrigger n] := rfl
      rw [h1]
      apply Array.ext'
      simp [KeywordAbility.bushidoTriggerVal?_bushidoTrigger, KeywordAbility.bushidoValues]
    · have hnon : ∀ n, k ≠ .counted .bushido n := fun n heq => hbu ⟨n, heq⟩
      have hv : KeywordAbility.bushidoValues #[k] = #[] := by
        have h := bushidoValues_push #[] k
        cases k with
        | counted ck n =>
          cases ck with
          | bushido => exact absurd rfl (hnon n)
          | _ => exact h
        | _ => exact h
      rw [hv]
      exact expandKwTrigStepBu_empty_nonBushido k hnon

/-- CR 702.45a: If `KeywordAbility.counted .bushido n ∈ ks`, then
`bushidoTrigger n ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_bushido_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .bushido n ∈ ks) :
    KeywordAbility.bushidoTrigger n ∈ expandedKeywordTriggers ks := by
  have hval : n ∈ KeywordAbility.bushidoValues ks := by
    rw [← Array.mem_toList_iff, bushidoValues_eq_toList_filterMap]
    exact List.mem_filterMap.mpr ⟨.counted .bushido n, Array.mem_toList_iff.mpr hmem, rfl⟩
  rw [← expandedKeywordTriggers_filterMap_bushidoTriggerVal?, ← Array.mem_toList_iff,
    Array.toList_filterMap] at hval
  rcases List.mem_filterMap.mp hval with ⟨tr, htr, htv⟩
  rw [(KeywordAbility.bushidoTriggerVal?_eq_some_iff tr n).mp htv] at htr
  exact Array.mem_toList_iff.mp htr

/-- `resolveProtectionKeywords` preserves the exact `bushidoValues` of `ks` (only resolving
source-bound `.protection` and `.hexproof` variants). -/
theorem resolveProtectionKeywords_bushidoValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.bushidoValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.bushidoValues ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.bushidoValues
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
        KeywordAbility.bushidoValues acc ++ (xs.filterMap bushidoVal?).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.bushidoValues #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← bushidoValues_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.bushidoValues
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.bushidoValues a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [bushidoValues_push]
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [bushidoValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [bushidoValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [bushidoValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [bushidoValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [bushidoValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [bushidoValues_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [bushidoValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [bushidoValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [bushidoValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [bushidoValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [bushidoValues_push]; rfl)
    · cases k with
      | counted ck n =>
        cases ck with
        | bushido =>
          rw [bushidoValues_push]
          apply Array.ext'
          simp [bushidoVal?]
        | _ =>
          rw [bushidoValues_push]
          rfl
      | _ =>
        rw [bushidoValues_push]
        rfl

/-- `resolveProtectionKeywords` preserves `KeywordAbility.bushidoCount`. -/
theorem resolveProtectionKeywords_bushidoCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.bushidoCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.bushidoCount ks := by
  rw [KeywordAbility.bushidoCount_eq_bushidoValues_size,
    KeywordAbility.bushidoCount_eq_bushidoValues_size,
    resolveProtectionKeywords_bushidoValues src ks dropUnchosen cmdId?]

/-- `resolveProtectionKeywords` preserves `KeywordAbility.hasBushido`. -/
theorem resolveProtectionKeywords_hasBushido (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasBushido (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasBushido ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.bushidoCount_pos_iff, ← KeywordAbility.bushidoCount_pos_iff,
    resolveProtectionKeywords_bushidoCount src ks dropUnchosen cmdId?]

/-- CR 113.7a / 702.45a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`bushidoValues` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_bushidoValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.bushidoValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.bushidoValues o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_bushidoValues o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.45a: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Bushido (face-down masking hides printed Bushido and no keyword counter grants it). -/
theorem baseKeywordsWithCounters_faceDown_bushidoValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.bushidoValues (g.baseKeywordsWithCounters o) = #[] := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_bushidoValues_empty o

/-- CR 708.2a / 122.1b / 702.45a: A face-down non-LKI object's `baseKeywordsWithCounters` has
`hasBushido = false` and `bushidoCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_no_bushido (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasBushido (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.bushidoCount (g.baseKeywordsWithCounters o) = 0 := by
  have hempty := baseKeywordsWithCounters_faceDown_bushidoValues_empty g o hlki hfd
  have hcnt : KeywordAbility.bushidoCount (g.baseKeywordsWithCounters o) = 0 := by
    rw [KeywordAbility.bushidoCount_eq_bushidoValues_size, hempty]; rfl
  refine ⟨?_, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.bushidoCount_pos_iff _).mpr h
  omega

/-- CR 613.1a,c / 122.1b / 702.45a–b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `bushidoValues` of its Layer-1 base card `(g.baseCard o).keywords`
(invariant under Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_bushidoValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.bushidoValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.bushidoValues (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.bushidoValues_merge, resolveProtectionKeywords_bushidoValues,
    keywordCounterAbilities_bushidoValues_empty, Array.append_empty]
  split
  · rfl
  · exact KeywordAbility.bushidoValues_applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords

/-- CR 613.1a,c / 122.1b / 702.45b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves `bushidoCount` and `hasBushido` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_bushidoCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.bushidoCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.bushidoCount (g.baseCard o).keywords ∧
    KeywordAbility.hasBushido (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasBushido (g.baseCard o).keywords := by
  have hvals := baseKeywordsWithCounters_faceUp_bushidoValues g o hlki hfd
  have hcnt : KeywordAbility.bushidoCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.bushidoCount (g.baseCard o).keywords := by
    rw [KeywordAbility.bushidoCount_eq_bushidoValues_size,
      KeywordAbility.bushidoCount_eq_bushidoValues_size, hvals]
  refine ⟨hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.bushidoCount_pos_iff, ← KeywordAbility.bushidoCount_pos_iff, hcnt]

/-- CR 113.7a / 702.45a–b: On an LKI snapshot, `Game.bushidoValues` evaluates directly to
`KeywordAbility.bushidoValues o.printed.keywords`. -/
theorem bushidoValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.bushidoValues o = KeywordAbility.bushidoValues o.printed.keywords := by
  unfold bushidoValues currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_bushidoValues o o.printed.keywords false

/-- CR 113.7a / 702.45a–b: On an LKI snapshot, `Game.hasBushido` and `Game.bushidoCount` evaluate
directly to `o.printed.keywords`. -/
theorem hasBushido_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasBushido o = KeywordAbility.hasBushido o.printed.keywords ∧
    g.bushidoCount o = KeywordAbility.bushidoCount o.printed.keywords := by
  have hcnt : g.bushidoCount o = KeywordAbility.bushidoCount o.printed.keywords := by
    unfold bushidoCount
    rw [KeywordAbility.bushidoCount_eq_bushidoValues_size,
      KeywordAbility.bushidoCount_eq_bushidoValues_size]
    exact congrArg Array.size (bushidoValues_lkiSnapshot g o hlki)
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasBushido
  rw [← KeywordAbility.bushidoCount_pos_iff, ← KeywordAbility.bushidoCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 113.7a / 702.45a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `bushidoValues`, `hasBushido`, and `bushidoCount`. -/
theorem bushidoValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.bushidoValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.bushidoValues eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  rw [bushidoValues_lkiSnapshot g _ hlki]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hpush : ∀ ks, KeywordAbility.bushidoValues
      (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
       then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.bushidoValues ks := fun ks => by
    split
    · rw [bushidoValues_push]
    · rfl
  split
  · have hch : KeywordAbility.bushidoValues #[Keyword.changeling] = #[] := rfl
    rw [hpush, KeywordAbility.bushidoValues_merge, hch, Array.append_empty]
  · exact hpush eo.keywords

/-- CR 113.7a / 702.45a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `hasBushido` and `bushidoCount`. -/
theorem hasBushido_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasBushido (lkiEventObjectAsGameObject eo) = KeywordAbility.hasBushido eo.keywords ∧
    g.bushidoCount (lkiEventObjectAsGameObject eo) = KeywordAbility.bushidoCount eo.keywords := by
  have hvals := bushidoValues_lkiEventObjectAsGameObject g eo
  have hcnt : g.bushidoCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.bushidoCount eo.keywords := by
    unfold bushidoCount
    rw [KeywordAbility.bushidoCount_eq_bushidoValues_size,
      KeywordAbility.bushidoCount_eq_bushidoValues_size]
    exact congrArg Array.size hvals
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasBushido
  rw [← KeywordAbility.bushidoCount_pos_iff, ← KeywordAbility.bushidoCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed Bushido (`bushidoValues = #[]`,
`hasBushido = false`, `bushidoCount = 0`) and `retainsBase = false`. -/
theorem mkLayer6InitState_masked_no_bushido (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.bushidoValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasBushido
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.bushidoCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  simp [mkLayer6InitState, KeywordAbility.bushidoValues, KeywordAbility.hasBushido,
    KeywordAbility.bushidoCount]

/-- CR 613.1a,c,f / 702.45a–b: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `bushidoValues`, `bushidoCount`, and `hasBushido` of `bc.keywords` whenever
tracking keywords (invariant under Layer-3 text changes). -/
theorem mkLayer6InitState_faceUp_bushido (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.bushidoValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bushidoValues bc.keywords ∧
    KeywordAbility.bushidoCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bushidoCount bc.keywords ∧
    KeywordAbility.hasBushido
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasBushido bc.keywords := by
  have hvals : KeywordAbility.bushidoValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bushidoValues bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_bushidoValues]
    split
    · rfl
    · exact KeywordAbility.bushidoValues_applyTextChanges oTcs bc.keywords
  have hcnt : KeywordAbility.bushidoCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.bushidoCount bc.keywords := by
    rw [KeywordAbility.bushidoCount_eq_bushidoValues_size,
      KeywordAbility.bushidoCount_eq_bushidoValues_size, hvals]
  refine ⟨hvals, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.bushidoCount_pos_iff, ← KeywordAbility.bushidoCount_pos_iff, hcnt]

/-- CR 613.1f / 702.45a: `"loses all abilities"` (`AbilityRemoval.all`) strips all Bushido
instances, all triggers, and `retainsBase`. -/
theorem applyLayer6Removal_all_no_bushido (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.bushidoValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasBushido (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.bushidoCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  simp [applyLayer6Removal, KeywordAbility.bushidoValues, KeywordAbility.hasBushido,
    KeywordAbility.bushidoCount]

private theorem bushidoVal?_eq_some_iff (k : KeywordAbility) (n : Nat) :
    bushidoVal? k = some n ↔ k = .counted .bushido n := by
  cases k with
  | counted ck m =>
    cases ck with
    | bushido =>
      simp only [bushidoVal?, Option.some.injEq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .bushido) h,
        fun h => (KeywordAbility.counted.inj h).2⟩
    | _ => exact ⟨fun h => by simp [bushidoVal?] at h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => by simp [bushidoVal?] at h, fun h => nomatch h⟩

private theorem filter_bushidoValues_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.bushidoValues (ks.filter p) =
      (KeywordAbility.bushidoValues ks).filter (fun n => p (.counted .bushido n)) := by
  apply Array.ext'
  rw [bushidoValues_eq_toList_filterMap, Array.toList_filter, Array.toList_filter,
    bushidoValues_eq_toList_filterMap]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hbv : bushidoVal? k with
    | none =>
      cases hp : p k <;> simp [hbv, ih]
    | some n =>
      have hk : k = .counted .bushido n := (bushidoVal?_eq_some_iff k n).mp hbv
      subst hk
      cases hp : p (.counted .bushido n) <;> simp [hbv, hp, ih]

/-- CR 613.1f / 702.45a: `"loses indestructible"` leaves Bushido completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_bushido (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.bushidoValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.bushidoValues st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [filter_bushidoValues_eq]
    have htrue : (fun n : Nat => (KeywordAbility.counted .bushido n != Keyword.indestructible)) =
        (fun _ => true) := by
      funext _; rfl
    rw [htrue]
    simp
  · rfl

private theorem bushido_beq_keyword_iff (n : Nat) (k : KeywordAbility) :
    (KeywordAbility.counted .bushido n == k) = true ↔ k = .counted .bushido n := by
  cases k with
  | counted ck m =>
    cases ck with
    | bushido =>
      change (true && (n == m)) = true ↔
        KeywordAbility.counted .bushido m = .counted .bushido n
      rw [Bool.true_and, beq_iff_eq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .bushido) h.symm,
        fun h => (KeywordAbility.counted.inj h).2.symm⟩
    | _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_bushido_iff (ks : Array KeywordAbility) (n : Nat) :
    ks.contains (.counted .bushido n) = true ↔ KeywordAbility.counted .bushido n ∈ ks := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    rw [(bushido_beq_keyword_iff n k).mp hbeq] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨.counted .bushido n, Array.mem_toList_iff.mpr hmem,
      (bushido_beq_keyword_iff n (.counted .bushido n)).mpr rfl⟩

/-- CR 613.1f / 702.45a–b: `"loses [keywords]"` (with `trackKw = true`) removes exactly those
`Bushido n` instances whose `.counted .bushido n` appears in `ks`, preserving all other `Bushido m`
instances (`m ≠ n`) intact. -/
theorem applyLayer6Removal_loseKeywords_bushidoValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.bushidoValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.bushidoValues st.kw).filter (fun n => !ks.contains (.counted .bushido n)) := by
  unfold applyLayer6Removal
  simp only [↓reduceIte]
  rw [filter_bushidoValues_eq]
  congr 1
  funext n
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true, array_contains_bushido_iff]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    have heq : r = .counted .bushido n := by
      cases r with
      | counted ck m =>
        change ((ck == CountedKeyword.bushido) && (m == n)) = true at hmatch
        rw [Bool.and_eq_true, countedKeyword_beq_bushido_iff, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        rfl
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    subst heq
    exact Array.mem_toList_iff.mp hr
  · intro hmem
    refine ⟨.counted .bushido n, Array.mem_toList_iff.mpr hmem, ?_⟩
    change ((CountedKeyword.bushido == CountedKeyword.bushido) && (n == n)) = true
    rw [Bool.and_eq_true, countedKeyword_beq_bushido_iff, beq_iff_eq]
    exact ⟨rfl, rfl⟩

/-- CR 613.1f / 702.45a: `"loses [keywords]"` leaves Bushido completely untouched whenever `ks`
contains no Bushido keyword. -/
theorem applyLayer6Removal_loseKeywords_preserves_bushido (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasBushido ks = false) :
    KeywordAbility.bushidoValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.bushidoValues st.kw := by
  cases trackKw with
  | false => rfl
  | true =>
    rw [applyLayer6Removal_loseKeywords_bushidoValues]
    have hkeep : ∀ n, (!ks.contains (.counted .bushido n)) = true := fun n => by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hmem
      have hhas : KeywordAbility.hasBushido ks = true :=
        (KeywordAbility.hasBushido_iff_exists_mem ks).mpr ⟨n, (array_contains_bushido_iff ks n).mp hmem⟩
      rw [hhas] at hno
      exact Bool.noConfusion hno
    have hfn : (fun n => !ks.contains (.counted .bushido n)) = (fun _ => true) := funext hkeep
    rw [hfn]
    simp

/-- CR 613.1f / 702.45b: Layer-6 ability removals never increase the count of Bushido instances. -/
theorem applyLayer6Removal_bushidoCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.bushidoCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.bushidoCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.bushidoCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_bushidoCount_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_bushidoCount_le st.kw _
    · exact Nat.le_refl _

/-- CR 613.1f / 702.45a: Any Layer-6 entry whose `addKw` contains Bushido grants Bushido to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasBushido_of_addBushido (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasBushido e.addKw = true) :
    KeywordAbility.hasBushido (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasBushido_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.45b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` appends `e.addKw`'s `bushidoValues` cumulatively onto `cur.kw` and adds
their `bushidoCount`s. -/
theorem applyLayer6Entry_bushido_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.bushidoValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.bushidoValues cur.kw ++ KeywordAbility.bushidoValues e.addKw ∧
    KeywordAbility.bushidoCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.bushidoCount cur.kw + KeywordAbility.bushidoCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.bushidoValues_merge cur.kw e.addKw,
      KeywordAbility.bushidoCount_merge cur.kw e.addKw⟩

/-- CR 101.2 / 613.1f / 702.45b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases the count of Bushido instances. -/
theorem finalizeLayer6State_bushidoCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.bushidoCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.bushidoCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.bushidoCount st'.kw ≤ KeywordAbility.bushidoCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_bushidoCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 101.2 / 613.1f / 702.45a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Bushido instance `n` in `st.kw` as a `bushidoTrigger n` in the finalized `triggers`
array (with exact multiplicity from `expandedKeywordTriggers`), while stripping any `Bushido n`
forbidden by `cantHaveKeywords`. -/
theorem finalizeLayer6State_full_bushido_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .bushido n ∈ fin.kw →
      KeywordAbility.bushidoTrigger n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.bushidoTrigger n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_bushido_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.45a–b / 613.1f: In `.full` mode, the number of `bushidoTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.bushidoCount fin.kw` (one separate
`bushidoTrigger n` per finalized `Bushido n` instance). -/
theorem finalizeLayer6State_full_bushidoTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.bushidoCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.bushidoTriggerVal?).size := by
  intro fin
  change KeywordAbility.bushidoCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filterMap
      KeywordAbility.bushidoTriggerVal?).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfmApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filterMap KeywordAbility.bushidoTriggerVal?).size =
        (u.filterMap KeywordAbility.bushidoTriggerVal?).size +
          (v.filterMap KeywordAbility.bushidoTriggerVal?).size := fun u v => by
    have h : (u ++ v).filterMap KeywordAbility.bushidoTriggerVal? =
        u.filterMap KeywordAbility.bushidoTriggerVal? ++
          v.filterMap KeywordAbility.bushidoTriggerVal? := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfmApp]
  rw [expandedKeywordTriggers_filterMap_bushidoTriggerVal?,
    ← KeywordAbility.bushidoCount_eq_bushidoValues_size]
  omega

/-- CR 613.1f / 702.45a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasBushido`. -/
theorem evalLayer6Fast_hasBushido_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasBushido (g.evalLayer6Fast o).kw =
      KeywordAbility.hasBushido (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasBushido (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.45a–b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.bushidoValues`. -/
theorem evalLayer6Fast_bushidoValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoValues (g.evalLayer6Fast o).kw =
      KeywordAbility.bushidoValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.bushidoValues (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.45b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.bushidoCount`. -/
theorem evalLayer6Fast_bushidoCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoCount (g.evalLayer6Fast o).kw =
      KeywordAbility.bushidoCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.bushidoCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.45a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Bushido triggers). -/
theorem triggeredAbilities_eq_evalLayer6_bushido (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.45a: `Game.snapshot g o` records the exact Layer-6 Bushido presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasBushido_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasBushido (g.snapshot o).keywords =
      KeywordAbility.hasBushido (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.45a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Bushido presence. -/
theorem snapshot_hasBushido_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasBushido (g.snapshot o).keywords =
      KeywordAbility.hasBushido (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasBushido_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.45a–b: `Game.snapshot g o` records the exact Layer-6 Bushido values
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_bushidoValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.bushidoValues (g.snapshot o).keywords =
      KeywordAbility.bushidoValues (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.45a–b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Bushido values. -/
theorem snapshot_bushidoValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoValues (g.snapshot o).keywords =
      KeywordAbility.bushidoValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_bushidoValues_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.45b: `Game.snapshot g o` records the exact Layer-6 Bushido
multiplicity of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_bushidoCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.bushidoCount (g.snapshot o).keywords =
      KeywordAbility.bushidoCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.45b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Bushido multiplicity. -/
theorem snapshot_bushidoCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.bushidoCount (g.snapshot o).keywords =
      KeywordAbility.bushidoCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_bushidoCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.45a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_bushido (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
