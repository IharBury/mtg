import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.70 Poisonous AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesPoisonousLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.70 (Poisonous)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.70a** (AST, `CountedKeyword.poisonous` / `ParamKeywordTag.counted .poisonous` canonical
  Oracle name and parsing, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasPoisonous`, exact `KeywordAbility.expand (.counted .poisonous n)` producing
  the sole `"Whenever this creature deals combat damage to a player, that player gets N poison
  counters."` triggered ability `poisonousTrigger n` with zero static/activated/special-action/
  additional-cost/alternative-cost/spell-instruction expansions, `usesLookBack = false` per
  CR 603.10 and `isAttackTrigger = false` per CR 508.3a, `activeZones = #[.battlefield]` per
  CR 113.6, `interveningIf? = none` per CR 603.4, `grouping = .perPlayerInBatch` per CR 603.2c,
  `effect.targets = .none` per CR 115.10a, `isManaAbility = false` per CR 605.1b, Layer-3
  text-change invariance across `KeywordAbility.counted .poisonous n`, `poisonousValues`,
  `poisonousCount`, and `hasPoisonous`, and `EventObject` LKI consistency)
- **CR 702.70b** (cumulative multiplicity of multiple poisonous instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` preserving every identical and distinct
  `.counted .poisonous n` instance additively rather than deduplicating, `KeywordAbility.expandAll`
  and `expandedKeywordTriggers` emitting one `poisonousTrigger n` per `.counted .poisonous n`
  instance—including `Poisonous 0` and mixed keyword arrays—with an exact bijection between
  `poisonousValues ks` and `poisonousTriggerVal?`-extracted triggers in `expandedKeywordTriggers ks`)
- **CR 122.1b** (absence of poisonous keyword counters: `CounterKind.grantedKeyword?_ne_poisonous`,
  `keywordCounterAbilities_poisonousValues_empty`, `keywordCounterAbilities_hasPoisonous_false`, and
  `keywordCounterAbilities_poisonousCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down masking and face-up multiplicity preservation, `applyLayer6Removal` across `.all`,
  `.loseIndestructible`, and selective `.loseKeywords` filtering by exact `Poisonous N`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode trigger expansion, `evalLayer6Fast` vs. `evalLayer6` agreement
  on both keywords and triggers, and `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesPoisonous`, which adds CR 702.70a–b trigger-pattern
matching (`flattenDisjuncts`, `BatchEventMask`, `patternCouldMatchMask`, `matchDamageAndLifePattern`,
`matchAtomicPattern` for `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)` with
`.perPlayerInBatch`), non-combat/zero-damage/non-player/departed-player exclusions, trigger
conditions and CR 603.2d trigger doubling (`triggerConditionHolds`, `extraTriggerCopies`,
`enqueueWaitingTriggers`), stack-object & `buildUnifiedInterpCtx` `.damagedPlayer` binding,
`execPlayer` resolution (`Poisonous 0` no-op, `Poisonous N > 0` living vs. departed player, and
CR 113.7a / 400.7 stack-object independence), `applyPermanentCounterEvent`
poison-counter updates and additive multi-instance accumulation (preserving life totals and other
players' poison), and CR 104.3d / 704.5c / 704.6b / 810.8d / 810.10 poison-loss SBA theorems
(`teamPoison` and `sbaApplyPlayerLosses`).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Poisonous n` keyword ability (CR 702.70a). -/
def poisonous (n : Nat) : KeywordAbility := .counted .poisonous n

end Keyword

namespace KeywordAbility

/-- The CR 702.70a triggered ability expanded from `Poisonous n`:
`"Whenever this creature deals combat damage to a player, that player gets N poison counters."` -/
def poisonousTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
    grouping := .perPlayerInBatch
    effect := {
      body := .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) } }

/-- True when `ks` contains any `Poisonous N` keyword ability (CR 702.70a). -/
def hasPoisonous (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted .poisonous _ => true | _ => false

/-- Individual poisonous values `n` for each `.counted .poisonous n` instance in `ks`, preserving
order and multiplicity (CR 702.70a–b). -/
def poisonousValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .poisonous n => some n | _ => none

/-- Total number of `Poisonous N` instances in `ks` (CR 702.70b: each triggers separately). -/
def poisonousCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .counted .poisonous _ => acc + 1 | _ => acc) 0

/-- Extract `n` when `tr` is the exact CR 702.70a Poisonous trigger `poisonousTrigger n`. -/
def poisonousTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever,
    .damageDealt (.sameAs .this) (.player ⟨.anyPlayer, .any⟩) true false false none none,
    .perPlayerInBatch, none, [.battlefield], .unlimited, [], [],
    .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) =>
    some n
  | _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Poisonous N` keyword ability in Layer 6 (CR 702.70a). -/
def hasPoisonous (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasPoisonous (g.currentKeywords o)

/-- Individual poisonous values for each `.counted .poisonous n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.70a–b). -/
def poisonousValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.poisonousValues (g.currentKeywords o)

/-- Number of `Poisonous N` instances currently on `o` in Layer 6 (CR 702.70b). -/
def poisonousCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.poisonousCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `KeywordAbility.counted .poisonous` -/

private def isPoisonousKw : KeywordAbility → Bool
  | .counted .poisonous _ => true
  | _ => false

private def poisonousVal? : KeywordAbility → Option Nat
  | .counted .poisonous n => some n
  | _ => none

private theorem countedKeyword_beq_poisonous_iff (ck : CountedKeyword) :
    (ck == CountedKeyword.poisonous) = true ↔ ck = .poisonous := by
  cases ck <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem paramKeywordTag_beq_counted_poisonous_iff (pt : ParamKeywordTag) :
    (pt == ParamKeywordTag.counted .poisonous) = true ↔ pt = .counted .poisonous := by
  cases pt with
  | counted ck =>
    change (ck == CountedKeyword.poisonous) = true ↔ ParamKeywordTag.counted ck = .counted .poisonous
    rw [countedKeyword_beq_poisonous_iff]
    exact ⟨fun h => congrArg ParamKeywordTag.counted h, fun h => ParamKeywordTag.counted.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem hasPoisonous_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasPoisonous ks = ks.toList.any isPoisonousKw := by
  unfold KeywordAbility.hasPoisonous
  rw [← Array.any_toList]
  rfl

private theorem list_poisonousCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .counted .poisonous _ => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap poisonousVal?).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | counted ck n =>
      cases ck with
      | poisonous =>
        rw [ih (init + 1)]
        simp [poisonousVal?]
        omega
      | _ =>
        rw [ih init]
        rfl
    | _ =>
      rw [ih init]
      rfl

private theorem poisonousCount_eq_filterMap_length (arr : Array KeywordAbility) :
    KeywordAbility.poisonousCount arr = (arr.toList.filterMap poisonousVal?).length := by
  unfold KeywordAbility.poisonousCount
  rw [← Array.foldl_toList, list_poisonousCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem poisonousValues_eq_toList_filterMap (ks : Array KeywordAbility) :
    (KeywordAbility.poisonousValues ks).toList = ks.toList.filterMap poisonousVal? := by
  unfold KeywordAbility.poisonousValues
  rw [Array.toList_filterMap]
  rfl

private theorem poisonousValues_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.poisonousValues (ks.push k) =
      match k with
      | .counted .poisonous n => (KeywordAbility.poisonousValues ks).push n
      | _ => KeywordAbility.poisonousValues ks := by
  apply Array.ext'
  rw [poisonousValues_eq_toList_filterMap, Array.toList_push, List.filterMap_append]
  cases k with
  | counted ck n =>
    cases ck with
    | poisonous => simp [poisonousVal?, poisonousValues_eq_toList_filterMap]
    | _ => simp [poisonousVal?, poisonousValues_eq_toList_filterMap]
  | _ =>
    simp [poisonousVal?, poisonousValues_eq_toList_filterMap]

private theorem poisonousValues_append (a b : Array KeywordAbility) :
    KeywordAbility.poisonousValues (a ++ b) =
      KeywordAbility.poisonousValues a ++ KeywordAbility.poisonousValues b := by
  apply Array.ext'
  rw [poisonousValues_eq_toList_filterMap, Array.toList_append, Array.toList_append,
    List.filterMap_append, poisonousValues_eq_toList_filterMap, poisonousValues_eq_toList_filterMap]

private theorem list_filterMap_poisonousVal_length_filter_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    ((xs.filter p).filterMap poisonousVal?).length ≤ (xs.filterMap poisonousVal?).length := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hval : poisonousVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega
    | true =>
      simp only [↓reduceIte]
      cases hval : poisonousVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega

private theorem array_filter_poisonousCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.poisonousCount (ks.filter p) ≤ KeywordAbility.poisonousCount ks := by
  rw [poisonousCount_eq_filterMap_length, poisonousCount_eq_filterMap_length, Array.toList_filter]
  exact list_filterMap_poisonousVal_length_filter_le ks.toList p

/-! ### 1. CR 702.70a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.70a: Canonical Oracle text name of `CountedKeyword.poisonous`. -/
theorem poisonous_oracleName : CountedKeyword.poisonous.oracleName = "poisonous" := rfl

/-- CR 702.70a: `CountedKeyword.poisonous` belongs to `CountedKeyword.all`. -/
theorem poisonous_mem_all : CountedKeyword.poisonous ∈ CountedKeyword.all := by
  simp [CountedKeyword.all]

/-- CR 702.70a: `CountedKeyword.ofOracle?` parses `"poisonous"` to `some .poisonous`. -/
theorem poisonous_ofOracle? : CountedKeyword.ofOracle? "poisonous" = some .poisonous := rfl

/-- CR 702.70b: Multiple instances of poisonous are cumulative (`CountedKeyword.isCumulative = true`). -/
theorem poisonous_isCumulative : CountedKeyword.poisonous.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.70a: Canonical Oracle text name of `ParamKeywordTag.counted .poisonous`. -/
theorem counted_poisonous_oracleName :
    (ParamKeywordTag.counted .poisonous).oracleName = "poisonous" := rfl

/-- CR 702.70a: `ParamKeywordTag.ofOracle?` parses `"poisonous"` to `some (.counted .poisonous)`. -/
theorem counted_poisonous_ofOracle? :
    ParamKeywordTag.ofOracle? "poisonous" = some (.counted .poisonous) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "poisonous".trimAscii.copy = "poisonous" :=
    trimAscii_copy_eq_self_of_no_ws "poisonous" (by decide)
  have hlow : "poisonous".map Char.toLower = "poisonous" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.70a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Poisonous"` to
`some (.counted .poisonous)`. -/
theorem counted_poisonous_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Poisonous" = some (.counted .poisonous) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Poisonous".trimAscii.copy = "Poisonous" :=
    trimAscii_copy_eq_self_of_no_ws "Poisonous" (by decide)
  have hlow : "Poisonous".map Char.toLower = "poisonous" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.70a: Layer-3 text-changing effects leave `CountedKeyword.poisonous`
unchanged. -/
theorem applyTextChanges_countedKeyword_poisonous (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.poisonous = CountedKeyword.poisonous := rfl

/-- CR 612.2 / 613.1c / 702.70a: Layer-3 text-changing effects leave `KeywordAbility.counted .poisonous n`
completely unchanged. -/
theorem applyTextChanges_poisonous (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .poisonous n) =
      KeywordAbility.counted .poisonous n := by
  change (if tcs.isEmpty then KeywordAbility.counted .poisonous n
          else KeywordAbility.counted .poisonous n) = KeywordAbility.counted .poisonous n
  split <;> rfl

private theorem applyTextChanges_keywordAbility_poisonousVal? (tcs : Array TextChange)
    (k : KeywordAbility) :
    poisonousVal? (HasTextChange.applyTextChanges tcs k) = poisonousVal? k := by
  by_cases hemp : tcs.isEmpty = true
  · change poisonousVal? (if tcs.isEmpty then k else _) = poisonousVal? k
    simp [hemp]
  · cases k with
    | counted ck n =>
      cases ck with
      | poisonous => rw [applyTextChanges_poisonous]
      | _ =>
        change poisonousVal? (if tcs.isEmpty then _ else KeywordAbility.counted _ _) = none
        simp [hemp, poisonousVal?]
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
      change poisonousVal? (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- CR 612.2 / 613.1c / 702.70a: Empty Layer-3 text changes leave
`KeywordAbility.poisonousTrigger n` unchanged. -/
theorem applyTextChanges_empty_poisonousTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.poisonousTrigger n) =
      KeywordAbility.poisonousTrigger n := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.70b: Multiple instances of poisonous on the same creature trigger separately. -/
theorem poisonous_isCumulative (n : Nat) :
    (KeywordAbility.counted .poisonous n).isCumulative = true := rfl

/-- CR 702.70a: Keyword-tag matching for `Poisonous N` (`"with poisonous"` / `"without poisonous"`). -/
theorem matchesTag_poisonous (n : Nat) :
    (KeywordAbility.counted .poisonous n).matchesTag (.param (.counted .poisonous)) = true := rfl

/-- CR 702.70a: `Poisonous N` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_poisonous_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .poisonous n).matchesTag (.simple sk) = false := rfl

/-- CR 702.70a: `Poisonous N` matches a parameterized tag `.param pt` iff
`pt = .counted .poisonous`. -/
theorem matchesTag_poisonous_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .poisonous n).matchesTag (.param pt) = true ↔
      pt = .counted .poisonous := by
  cases pt with
  | counted ck =>
    change (CountedKeyword.poisonous == ck) = true ↔
      ParamKeywordTag.counted ck = .counted .poisonous
    cases ck <;>
      first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.70a: A `KeywordAbility` matches `.param (.counted .poisonous)` iff it is
`.counted .poisonous n` for some `n : Nat`. -/
theorem matchesTag_eq_param_poisonous_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .poisonous)) = true ↔ ∃ n, kw = .counted .poisonous n := by
  cases kw with
  | counted ck n =>
    change (ck == CountedKeyword.poisonous) = true ↔
      ∃ m, KeywordAbility.counted ck n = .counted .poisonous m
    rw [countedKeyword_beq_poisonous_iff]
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

/-- CR 702.70a: `KeywordAbility.hasTag ks (.param (.counted .poisonous))` agrees identically with
`KeywordAbility.hasPoisonous ks`. -/
theorem hasTag_poisonous_eq_hasPoisonous (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .poisonous)) = KeywordAbility.hasPoisonous ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag
  rw [hasPoisonous_eq_any_list, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hmt⟩
    rcases (matchesTag_eq_param_poisonous_iff k).mp hmt with ⟨n, rfl⟩
    exact ⟨.counted .poisonous n, hk, rfl⟩
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | poisonous => exact ⟨.counted .poisonous n, hk, rfl⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his

/-- CR 702.70a: `Poisonous N` expands purely to its combat-damage-to-a-player triggered ability
(`poisonousTrigger n`) giving the damaged player `N` poison counters, with no static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_poisonous_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities = #[poisonousTrigger n] ∧
    (KeywordAbility.expand (.counted .poisonous n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .poisonous n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.70a / 603.10 / 508.3a: Poisonous's combat-damage trigger pattern is neither a
look-back trigger (`usesLookBack = false`, CR 603.10) nor an attack trigger
(`isAttackTrigger = false`, CR 508.3a). -/
theorem expand_poisonous_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  simp [KeywordAbility.expand, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.70a / 113.6 / 115.10a / 603.2c / 603.4 / 605.1b:
Structural contract of `poisonousTrigger n`: a battlefield-only, non-targeting, non-mana,
unconditional (`interveningIf? = none`), unlimited, `.perPlayerInBatch` `"Whenever"` triggered
ability with pattern `.damageDealt (.sameAs .this) (.player .any) (combatOnly := true)` whose body
gives `.triggerPlayer .damagedPlayer` `n` `.poison` counters. -/
theorem poisonousTrigger_fields (n : Nat) :
    (poisonousTrigger n).word = .whenever ∧
    (poisonousTrigger n).pattern =
      .damageDealt (.sameAs .this) (.player .any) (combatOnly := true) ∧
    (poisonousTrigger n).grouping = .perPlayerInBatch ∧
    (poisonousTrigger n).interveningIf? = none ∧
    (poisonousTrigger n).activeZones = #[.battlefield] ∧
    (poisonousTrigger n).limit = .unlimited ∧
    (poisonousTrigger n).effect.targets = .none ∧
    (poisonousTrigger n).effect.body =
      .player (.giveCounters (.triggerPlayer .damagedPlayer) .poison (.const (Int.ofNat n))) ∧
    (poisonousTrigger n).onceEachTurn = false ∧
    (poisonousTrigger n).onceEver = false ∧
    (poisonousTrigger n).optionalOnceEachTurn = false ∧
    (poisonousTrigger n).isManaAbility = false ∧
    (poisonousTrigger n).isManaSpentCastScry = false := by
  have hmana : (poisonousTrigger n).isManaAbility = false := by
    simp [poisonousTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `poisonousTriggerVal?` recovers `some n` from `poisonousTrigger n`. -/
theorem poisonousTriggerVal?_poisonousTrigger (n : Nat) :
    poisonousTriggerVal? (poisonousTrigger n) = some n := rfl

/-- `poisonousTriggerVal? tr = some n` iff `tr = poisonousTrigger n`. -/
theorem poisonousTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    poisonousTriggerVal? tr = some n ↔ tr = poisonousTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩⟩
    unfold poisonousTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i k hzones hslots hcross
      injection h with hnk
      subst hnk
      have hz : zones = #[.battlefield] := Array.ext' hzones
      have hs : slots = #[] := Array.ext' hslots
      have hc : cross = #[] := Array.ext' hcross
      rw [hz, hs, hc]
      rfl
    · exact nomatch h
  · rintro rfl
    exact poisonousTriggerVal?_poisonousTrigger n

/-- `poisonousTrigger` is injective in `n` (distinct `Poisonous n` and `Poisonous m` produce
distinct triggered abilities). -/
theorem poisonousTrigger_injective {n m : Nat}
    (h : poisonousTrigger n = poisonousTrigger m) : n = m := by
  have h1 := congrArg poisonousTriggerVal? h
  simp [poisonousTriggerVal?_poisonousTrigger] at h1
  exact h1

/-- CR 612.2 / 613.1c / 702.70a–b: Layer-3 text-changing effects preserve `poisonousValues`
identically across any keyword array. -/
theorem poisonousValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.poisonousValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.poisonousValues ks := by
  change KeywordAbility.poisonousValues
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · apply Array.ext'
    rw [poisonousValues_eq_toList_filterMap, poisonousValues_eq_toList_filterMap,
      Array.toList_map, List.filterMap_map]
    congr 1
    funext k
    exact HasTextChange.applyTextChanges_keywordAbility_poisonousVal? tcs k

/-- CR 612.2 / 613.1c / 702.70b: Layer-3 text-changing effects preserve `poisonousCount`
identically. -/
theorem poisonousCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.poisonousCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.poisonousCount ks := by
  rw [poisonousCount_eq_filterMap_length, poisonousCount_eq_filterMap_length,
    ← poisonousValues_eq_toList_filterMap, ← poisonousValues_eq_toList_filterMap,
    poisonousValues_applyTextChanges]

/-- CR 612.2 / 613.1c / 702.70a: Layer-3 text-changing effects neither add nor remove Poisonous. -/
theorem hasPoisonous_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasPoisonous (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasPoisonous ks := by
  apply Bool.eq_iff_iff.mpr
  rw [hasPoisonous_eq_any_list, hasPoisonous_eq_any_list]
  have hiff : ∀ arr : Array KeywordAbility,
      arr.toList.any isPoisonousKw = true ↔ 0 < (KeywordAbility.poisonousValues arr).size := by
    intro arr
    rw [List.any_eq_true, ← Array.length_toList, poisonousValues_eq_toList_filterMap,
      List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨k, hk, his⟩
      cases k with
      | counted ck n =>
        cases ck with
        | poisonous => exact ⟨n, List.mem_filterMap.mpr ⟨.counted .poisonous n, hk, rfl⟩⟩
        | _ => exact Bool.noConfusion his
      | _ => exact Bool.noConfusion his
    · rintro ⟨n, hn⟩
      rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
      cases k with
      | counted ck m =>
        cases ck with
        | poisonous => exact ⟨.counted .poisonous m, hk, rfl⟩
        | _ => simp [poisonousVal?] at hval
      | _ => simp [poisonousVal?] at hval
  rw [hiff, hiff, poisonousValues_applyTextChanges]

/-! ### 2. CR 702.70b — Cumulativity & Multiplicity Preservation -/

/-- CR 702.70b: `poisonousCount ks` equals `(poisonousValues ks).size`. -/
theorem poisonousCount_eq_poisonousValues_size (ks : Array KeywordAbility) :
    KeywordAbility.poisonousCount ks = (KeywordAbility.poisonousValues ks).size := by
  rw [poisonousCount_eq_filterMap_length, ← poisonousValues_eq_toList_filterMap, Array.length_toList]

/-- CR 702.70a: `hasPoisonous ks = true` iff `ks` contains `.counted .poisonous n` for some `n`. -/
theorem hasPoisonous_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasPoisonous ks = true ↔ ∃ n, KeywordAbility.counted .poisonous n ∈ ks := by
  rw [hasPoisonous_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | poisonous => exact ⟨n, Array.mem_toList_iff.mp hk⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his
  · rintro ⟨n, hn⟩
    exact ⟨.counted .poisonous n, Array.mem_toList_iff.mpr hn, rfl⟩

/-- `0 < poisonousCount ks` iff `hasPoisonous ks = true`. -/
theorem poisonousCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.poisonousCount ks ↔ KeywordAbility.hasPoisonous ks = true := by
  rw [poisonousCount_eq_filterMap_length, List.length_pos_iff_exists_mem, hasPoisonous_iff_exists_mem]
  constructor
  · rintro ⟨n, hn⟩
    rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
    cases k with
    | counted ck m =>
      cases ck with
      | poisonous => exact ⟨m, Array.mem_toList_iff.mp hk⟩
      | _ => simp [poisonousVal?] at hval
    | _ => simp [poisonousVal?] at hval
  · rintro ⟨n, hn⟩
    exact ⟨n, List.mem_filterMap.mpr ⟨.counted .poisonous n, Array.mem_toList_iff.mpr hn, rfl⟩⟩

/-- CR 702.70b / 113.2c: Adding `.counted .poisonous n` always pushes a new entry (never
deduplicating against existing Poisonous instances). -/
theorem add_poisonous (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .poisonous n) = ks.push (.counted .poisonous n) := rfl

/-- CR 702.70b: Adding `.counted .poisonous n` appends `n` to `poisonousValues`. -/
theorem poisonousValues_add_poisonous (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.poisonousValues (KeywordAbility.add ks (.counted .poisonous n)) =
      (KeywordAbility.poisonousValues ks).push n := by
  rw [add_poisonous, poisonousValues_push]

/-- CR 702.70b: Adding any keyword `k` appends `n` to `poisonousValues` iff
`k = .counted .poisonous n`, and leaves `poisonousValues` unchanged otherwise. -/
theorem poisonousValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.poisonousValues (KeywordAbility.add ks k) =
      match k with
      | .counted .poisonous n => (KeywordAbility.poisonousValues ks).push n
      | _ => KeywordAbility.poisonousValues ks := by
  cases k with
  | counted ck n =>
    cases ck with
    | poisonous => exact poisonousValues_add_poisonous ks n
    | _ =>
      unfold KeywordAbility.add
      split
      · rw [poisonousValues_push]
      · rfl
  | _ =>
    unfold KeywordAbility.add
    split
    · rw [poisonousValues_push]
    · rfl

/-- CR 702.70b: Adding `.counted .poisonous n` strictly increments `poisonousCount` by `1`. -/
theorem poisonousCount_add_poisonous (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.poisonousCount (KeywordAbility.add ks (.counted .poisonous n)) =
      KeywordAbility.poisonousCount ks + 1 := by
  rw [poisonousCount_eq_poisonousValues_size, poisonousCount_eq_poisonousValues_size,
    poisonousValues_add_poisonous, Array.size_push]

/-- CR 702.70b: Adding any keyword `k` increments `poisonousCount` by `1` iff `k` is a Poisonous
instance, and preserves it otherwise. -/
theorem poisonousCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.poisonousCount (KeywordAbility.add ks k) =
      KeywordAbility.poisonousCount ks + match k with | .counted .poisonous _ => 1 | _ => 0 := by
  rw [poisonousCount_eq_poisonousValues_size, poisonousCount_eq_poisonousValues_size,
    poisonousValues_add]
  cases k with
  | counted ck n => cases ck <;> simp
  | _ => simp

/-- CR 702.70b: Merging two poisonous instances retains both entries (even for identical `n`). -/
theorem merge_poisonous_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .poisonous n] #[.counted .poisonous m] =
      #[.counted .poisonous n, .counted .poisonous m] := rfl

/-- CR 702.70b: Merging `a` and `b` concatenates their `poisonousValues` in order. -/
theorem poisonousValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.poisonousValues (KeywordAbility.merge a b) =
      KeywordAbility.poisonousValues a ++ KeywordAbility.poisonousValues b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.poisonousValues (xs.foldl add acc) =
        KeywordAbility.poisonousValues acc ++ (xs.filterMap poisonousVal?).toArray by
    have h := this b.toList a
    rw [← poisonousValues_eq_toList_filterMap] at h
    simpa using h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, poisonousValues_add]
    cases k with
    | counted ck n =>
      cases ck with
      | poisonous =>
        apply Array.ext'
        simp [poisonousVal?]
      | _ => rfl
    | _ => rfl

/-- Merging two keyword arrays has Poisonous iff either input array has Poisonous. -/
theorem merge_hasPoisonous_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasPoisonous (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasPoisonous a = true ∨ KeywordAbility.hasPoisonous b = true := by
  rw [← poisonousCount_pos_iff, ← poisonousCount_pos_iff, ← poisonousCount_pos_iff,
    poisonousCount_eq_poisonousValues_size, poisonousCount_eq_poisonousValues_size,
    poisonousCount_eq_poisonousValues_size, poisonousValues_merge, Array.size_append]
  omega

/-- CR 702.70b: Merging `a` and `b` adds their Poisonous counts exactly. -/
theorem poisonousCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.poisonousCount (KeywordAbility.merge a b) =
      KeywordAbility.poisonousCount a + KeywordAbility.poisonousCount b := by
  rw [poisonousCount_eq_poisonousValues_size, poisonousCount_eq_poisonousValues_size,
    poisonousCount_eq_poisonousValues_size, poisonousValues_merge, Array.size_append]

/-- CR 702.70b: Merging an array of keyword arrays via `KeywordAbility.mergeAll` adds their
Poisonous counts across every input array. -/
theorem poisonousCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.poisonousCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.poisonousCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.poisonousCount (xs.foldl merge acc) =
        xs.foldl (fun n ks => n + KeywordAbility.poisonousCount ks)
          (KeywordAbility.poisonousCount acc) by
    have h := this kss.toList #[]
    simpa [KeywordAbility.poisonousCount] using h
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, poisonousCount_merge]

private theorem mergeAll_triggeredAbilities_foldl_po (xs : List ExpandedKeyword)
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

private theorem expandAll_push_triggeredAbilities_po (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    (KeywordAbility.expandAll (ks.push k)).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities ++
        (KeywordAbility.expand k).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_push, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- `KeywordAbility.expandAll (a ++ b)` concatenates the `triggeredAbilities` of `expandAll a`
and `expandAll b`. -/
theorem expandAll_append_triggeredAbilities_po (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_triggeredAbilities_foldl_po (b.map expand).toList _

/-- CR 702.70a–b: Pushing `.counted .poisonous n` onto `ks` appends `poisonousTrigger n` onto
`(KeywordAbility.expandAll ks).triggeredAbilities`. -/
theorem expandAll_push_poisonous_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .poisonous n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (poisonousTrigger n) := by
  rw [expandAll_push_triggeredAbilities_po, (expand_poisonous_triggered n).1]
  simp

/-- CR 702.70a–b: Expanding `k` identical instances of `.counted .poisonous n` produces `k` separate
copies of `poisonousTrigger n`. -/
theorem expandAll_replicate_poisonous_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .poisonous n))).triggeredAbilities =
      Array.replicate k (poisonousTrigger n) := by
  induction k with
  | zero =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_poisonous_triggeredAbilities, ih, Array.replicate_succ]

/-- CR 702.70a–b: Expanding any array of Poisonous instances `ns.map (.counted .poisonous)`
(identical or distinct values, including `Poisonous 0`) produces exactly `ns.map poisonousTrigger`. -/
theorem expandAll_map_poisonous_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .poisonous))).triggeredAbilities =
      ns.map poisonousTrigger := by
  suffices ∀ (xs : List Nat),
      (KeywordAbility.expandAll (xs.toArray.map (KeywordAbility.counted .poisonous))).triggeredAbilities =
        xs.toArray.map poisonousTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandAll_append_triggeredAbilities_po, ih, Array.map_append]
    congr 1
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.merge,
      ExpandedKeyword.empty, (expand_poisonous_triggered n).1]

end KeywordAbility

namespace EventObject

/-- CR 702.70a / 113.7a: An `EventObject` snapshot has Poisonous iff its recorded `keywords`
contains `.counted .poisonous n` for some `n`. -/
theorem hasPoisonous_iff_mem (eo : EventObject) :
    KeywordAbility.hasPoisonous eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .poisonous n ∈ eo.keywords :=
  KeywordAbility.hasPoisonous_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Poisonous Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grant Poisonous. -/
theorem grantedKeyword?_ne_poisonous (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .poisonous n) := by
  cases ck <;> simp [CounterKind.grantedKeyword?]

end CounterKind

namespace Game

private theorem poisonousValues_replicate_nonPoisonous (m : Nat) (kw : KeywordAbility)
    (hnon : ∀ n, kw ≠ .counted .poisonous n) :
    KeywordAbility.poisonousValues (Array.replicate m kw) = #[] := by
  induction m with
  | zero => simp [KeywordAbility.poisonousValues]
  | succ k ih =>
    rw [Array.replicate_succ, poisonousValues_push]
    cases kw with
    | counted ck n =>
      cases ck with
      | poisonous => exact absurd rfl (hnon n)
      | _ => exact ih
    | _ => exact ih

private theorem keywordCounterAbilities_poisonousValues_aux (o : GameObject) :
    KeywordAbility.poisonousValues (Game.keywordCounterAbilities o) = #[] := by
  unfold Game.keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.poisonousValues]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoPo : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ n, p.2 ≠ .counted .poisonous n := by
      intro p hp n heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact CounterKind.grantedKeyword?_ne_poisonous k n (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ n, p.2 ≠ .counted .poisonous n) →
        KeywordAbility.poisonousValues acc = #[] →
        KeywordAbility.poisonousValues
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoPo rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.poisonousValues_merge, hacc, Array.empty_append]
        have hkw : ∀ n, kw ≠ .counted .poisonous n := hall (k, kw) List.mem_cons_self
        split
        · exact poisonousValues_replicate_nonPoisonous _ kw hkw
        · exact poisonousValues_replicate_nonPoisonous 1 kw hkw
      · exact hacc

/-- CR 122.1b: `Game.keywordCounterAbilities o` never contains any Poisonous value. -/
theorem keywordCounterAbilities_poisonousValues_empty (o : GameObject) :
    KeywordAbility.poisonousValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_poisonousValues_aux o

/-- CR 122.1b: `Game.keywordCounterAbilities o` never grants Poisonous (`hasPoisonous = false`). -/
theorem keywordCounterAbilities_hasPoisonous_false (o : GameObject) :
    KeywordAbility.hasPoisonous (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.poisonousCount_pos_iff _).mpr h
  rw [KeywordAbility.poisonousCount_eq_poisonousValues_size,
    keywordCounterAbilities_poisonousValues_empty] at hpos
  simp at hpos

/-- CR 122.1b: `Game.keywordCounterAbilities o` contributes `0` Poisonous instances. -/
theorem keywordCounterAbilities_poisonousCount_zero (o : GameObject) :
    KeywordAbility.poisonousCount (Game.keywordCounterAbilities o) = 0 := by
  rw [KeywordAbility.poisonousCount_eq_poisonousValues_size,
    keywordCounterAbilities_poisonousValues_empty]
  rfl

/-! ### 4. CR 702.70a–b / CR 101.2 / CR 113.2c / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 702.178b / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / 702.70a / 702.178b: `keywordFunctionsInZone` classifies `Poisonous N` as
battlefield-only (so `Max speed —` off-battlefield self-grants never grant Poisonous outside the
battlefield). -/
theorem keywordFunctionsInZone_poisonous (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .poisonous n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.70a: `expandedKeywordTriggers` expands a single `Poisonous N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_poisonous_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities := rfl

/-- CR 702.70b: `expandedKeywordTriggers` preserves multiplicity for multiple `Poisonous`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_poisonous_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .poisonous n, .counted .poisonous m] =
      (KeywordAbility.expand (.counted .poisonous n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .poisonous m)).triggeredAbilities := rfl

private def expandKwTrigStepPo (acc : Array TriggeredAbility) (k : KeywordAbility) :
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

private theorem expandedKeywordTriggers_eq_foldl_po (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepPo #[] := rfl

private theorem expandKwTrigStepPo_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepPo (a ++ b) k = a ++ expandKwTrigStepPo b k := by
  unfold expandKwTrigStepPo
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_po (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepPo acc = acc ++ xs.foldl expandKwTrigStepPo #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepPo #[] k)]
    have hstep : expandKwTrigStepPo acc k = acc ++ expandKwTrigStepPo #[] k := by
      simpa using expandKwTrigStepPo_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_po (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_po, expandedKeywordTriggers_eq_foldl_po,
    expandedKeywordTriggers_eq_foldl_po, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_po b.toList _

/-- CR 702.70a–b: Pushing `.counted .poisonous n` onto `ks` appends `poisonousTrigger n` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_poisonous (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .poisonous n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.poisonousTrigger n) := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_po,
    expandedKeywordTriggers_poisonous_singleton]
  simp [KeywordAbility.expand, KeywordAbility.poisonousTrigger]

/-- CR 702.70b: `expandedKeywordTriggers` on `k` identical instances of `Poisonous n` produces
`k` copies of `poisonousTrigger n`. -/
theorem expandedKeywordTriggers_poisonous_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .poisonous n)) =
      Array.replicate k (KeywordAbility.poisonousTrigger n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_poisonous, ih, Array.replicate_succ]

/-- CR 702.70a–b: `expandedKeywordTriggers` on any array of Poisonous instances
`ns.map (.counted .poisonous)` produces exactly `ns.map poisonousTrigger` (preserving order,
multiplicity, mixed values, and `Poisonous 0`). -/
theorem expandedKeywordTriggers_poisonous_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .poisonous)) =
      ns.map KeywordAbility.poisonousTrigger := by
  suffices ∀ (xs : List Nat),
      expandedKeywordTriggers (xs.toArray.map (KeywordAbility.counted .poisonous)) =
        xs.toArray.map KeywordAbility.poisonousTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil => simp [expandedKeywordTriggers]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandedKeywordTriggers_append_po, ih, Array.map_append]
    congr 1
    simp [expandedKeywordTriggers, KeywordAbility.expand, KeywordAbility.poisonousTrigger]

private theorem expand_nonPoisonous_poisonousTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .poisonous n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.poisonousTriggerVal? =
      #[] := by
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
    | poisonous => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

private theorem expandKwTrigStepPo_empty_nonPoisonous (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .poisonous n) :
    (expandKwTrigStepPo #[] k).filterMap KeywordAbility.poisonousTriggerVal? = #[] := by
  have h : expandKwTrigStepPo #[] k = #[] ∨
      expandKwTrigStepPo #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStepPo
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonPoisonous_poisonousTriggerVal?_empty k hnon

/-- CR 702.70a–b: Across ANY keyword array `ks` (containing Poisonous alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `poisonousTriggerVal?` recovers the exact
`KeywordAbility.poisonousValues ks` array in order and multiplicity. -/
theorem expandedKeywordTriggers_filterMap_poisonousTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.poisonousTriggerVal? =
      KeywordAbility.poisonousValues ks := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filterMap KeywordAbility.poisonousTriggerVal? =
        KeywordAbility.poisonousValues xs.toArray by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_po, poisonousValues_append]
    have hfmApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filterMap KeywordAbility.poisonousTriggerVal? =
          u.filterMap KeywordAbility.poisonousTriggerVal? ++
            v.filterMap KeywordAbility.poisonousTriggerVal? := fun u v => by
      apply Array.ext'
      simp
    rw [hfmApp, ih]
    congr 1
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStepPo #[] k := by
      rw [expandedKeywordTriggers_eq_foldl_po]
      rfl
    rw [hsingle]
    by_cases hpo : ∃ n, k = .counted .poisonous n
    · rcases hpo with ⟨n, rfl⟩
      have h1 : expandKwTrigStepPo #[] (.counted .poisonous n) =
          #[KeywordAbility.poisonousTrigger n] := rfl
      rw [h1]
      apply Array.ext'
      simp [KeywordAbility.poisonousTriggerVal?_poisonousTrigger, KeywordAbility.poisonousValues]
    · have hnon : ∀ n, k ≠ .counted .poisonous n := fun n heq => hpo ⟨n, heq⟩
      have hv : KeywordAbility.poisonousValues #[k] = #[] := by
        have h := poisonousValues_push #[] k
        cases k with
        | counted ck n =>
          cases ck with
          | poisonous => exact absurd rfl (hnon n)
          | _ => exact h
        | _ => exact h
      rw [hv]
      exact expandKwTrigStepPo_empty_nonPoisonous k hnon

/-- CR 702.70a: If `KeywordAbility.counted .poisonous n ∈ ks`, then
`poisonousTrigger n ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_poisonous_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .poisonous n ∈ ks) :
    KeywordAbility.poisonousTrigger n ∈ expandedKeywordTriggers ks := by
  have hval : n ∈ KeywordAbility.poisonousValues ks := by
    rw [← Array.mem_toList_iff, poisonousValues_eq_toList_filterMap]
    exact List.mem_filterMap.mpr ⟨.counted .poisonous n, Array.mem_toList_iff.mpr hmem, rfl⟩
  rw [← expandedKeywordTriggers_filterMap_poisonousTriggerVal?, ← Array.mem_toList_iff,
    Array.toList_filterMap] at hval
  rcases List.mem_filterMap.mp hval with ⟨tr, htr, htv⟩
  rw [(KeywordAbility.poisonousTriggerVal?_eq_some_iff tr n).mp htv] at htr
  exact Array.mem_toList_iff.mp htr

/-- `resolveProtectionKeywords` preserves the exact `poisonousValues` of `ks` (only resolving
source-bound `.protection` and `.hexproof` variants). -/
theorem resolveProtectionKeywords_poisonousValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.poisonousValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.poisonousValues ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.poisonousValues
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
        KeywordAbility.poisonousValues acc ++ (xs.filterMap poisonousVal?).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.poisonousValues #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← poisonousValues_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.poisonousValues
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.poisonousValues a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [poisonousValues_push]
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [poisonousValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [poisonousValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [poisonousValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [poisonousValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [poisonousValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [poisonousValues_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [poisonousValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [poisonousValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [poisonousValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [poisonousValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [poisonousValues_push]; rfl)
    · cases k with
      | counted ck n =>
        cases ck with
        | poisonous =>
          rw [poisonousValues_push]
          apply Array.ext'
          simp [poisonousVal?]
        | _ =>
          rw [poisonousValues_push]
          rfl
      | _ =>
        rw [poisonousValues_push]
        rfl

/-- `resolveProtectionKeywords` preserves `KeywordAbility.poisonousCount`. -/
theorem resolveProtectionKeywords_poisonousCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.poisonousCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.poisonousCount ks := by
  rw [KeywordAbility.poisonousCount_eq_poisonousValues_size,
    KeywordAbility.poisonousCount_eq_poisonousValues_size,
    resolveProtectionKeywords_poisonousValues src ks dropUnchosen cmdId?]

/-- `resolveProtectionKeywords` preserves `KeywordAbility.hasPoisonous`. -/
theorem resolveProtectionKeywords_hasPoisonous (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasPoisonous (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasPoisonous ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.poisonousCount_pos_iff, ← KeywordAbility.poisonousCount_pos_iff,
    resolveProtectionKeywords_poisonousCount src ks dropUnchosen cmdId?]

/-- CR 113.7a / 702.70a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`poisonousValues` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_poisonousValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.poisonousValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.poisonousValues o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_poisonousValues o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.70a: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Poisonous (face-down masking hides printed Poisonous and no keyword counter grants it). -/
theorem baseKeywordsWithCounters_faceDown_poisonousValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.poisonousValues (g.baseKeywordsWithCounters o) = #[] := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_poisonousValues_empty o

/-- CR 708.2a / 122.1b / 702.70a: A face-down non-LKI object's `baseKeywordsWithCounters` has
`hasPoisonous = false` and `poisonousCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_no_poisonous (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasPoisonous (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.poisonousCount (g.baseKeywordsWithCounters o) = 0 := by
  have hempty := baseKeywordsWithCounters_faceDown_poisonousValues_empty g o hlki hfd
  have hcnt : KeywordAbility.poisonousCount (g.baseKeywordsWithCounters o) = 0 := by
    rw [KeywordAbility.poisonousCount_eq_poisonousValues_size, hempty]; rfl
  refine ⟨?_, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.poisonousCount_pos_iff _).mpr h
  omega

/-- CR 613.1a,c / 122.1b / 702.70a–b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `poisonousValues` of its Layer-1 base card `(g.baseCard o).keywords`
(invariant under Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_poisonousValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.poisonousValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.poisonousValues (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.poisonousValues_merge, resolveProtectionKeywords_poisonousValues,
    keywordCounterAbilities_poisonousValues_empty, Array.append_empty]
  split
  · rfl
  · exact KeywordAbility.poisonousValues_applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords

/-- CR 613.1a,c / 122.1b / 702.70b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves `poisonousCount` and `hasPoisonous` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_poisonousCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.poisonousCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.poisonousCount (g.baseCard o).keywords ∧
    KeywordAbility.hasPoisonous (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasPoisonous (g.baseCard o).keywords := by
  have hvals := baseKeywordsWithCounters_faceUp_poisonousValues g o hlki hfd
  have hcnt : KeywordAbility.poisonousCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.poisonousCount (g.baseCard o).keywords := by
    rw [KeywordAbility.poisonousCount_eq_poisonousValues_size,
      KeywordAbility.poisonousCount_eq_poisonousValues_size, hvals]
  refine ⟨hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.poisonousCount_pos_iff, ← KeywordAbility.poisonousCount_pos_iff, hcnt]

/-- CR 113.7a / 702.70a–b: On an LKI snapshot, `Game.poisonousValues` evaluates directly to
`KeywordAbility.poisonousValues o.printed.keywords`. -/
theorem poisonousValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.poisonousValues o = KeywordAbility.poisonousValues o.printed.keywords := by
  unfold poisonousValues currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_poisonousValues o o.printed.keywords false

/-- CR 113.7a / 702.70a–b: On an LKI snapshot, `Game.hasPoisonous` and `Game.poisonousCount`
evaluate directly to `o.printed.keywords`. -/
theorem hasPoisonous_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasPoisonous o = KeywordAbility.hasPoisonous o.printed.keywords ∧
    g.poisonousCount o = KeywordAbility.poisonousCount o.printed.keywords := by
  have hcnt : g.poisonousCount o = KeywordAbility.poisonousCount o.printed.keywords := by
    unfold poisonousCount
    rw [KeywordAbility.poisonousCount_eq_poisonousValues_size,
      KeywordAbility.poisonousCount_eq_poisonousValues_size]
    exact congrArg Array.size (poisonousValues_lkiSnapshot g o hlki)
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasPoisonous
  rw [← KeywordAbility.poisonousCount_pos_iff, ← KeywordAbility.poisonousCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 113.7a / 702.70a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `poisonousValues`. -/
theorem poisonousValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.poisonousValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.poisonousValues eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  rw [poisonousValues_lkiSnapshot g _ hlki]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hpush : ∀ ks, KeywordAbility.poisonousValues
      (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
       then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.poisonousValues ks := fun ks => by
    split
    · rw [poisonousValues_push]
    · rfl
  split
  · have hch : KeywordAbility.poisonousValues #[Keyword.changeling] = #[] := rfl
    rw [hpush, KeywordAbility.poisonousValues_merge, hch, Array.append_empty]
  · exact hpush eo.keywords

/-- CR 113.7a / 702.70a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `hasPoisonous` and `poisonousCount`. -/
theorem hasPoisonous_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasPoisonous (lkiEventObjectAsGameObject eo) = KeywordAbility.hasPoisonous eo.keywords ∧
    g.poisonousCount (lkiEventObjectAsGameObject eo) = KeywordAbility.poisonousCount eo.keywords := by
  have hvals := poisonousValues_lkiEventObjectAsGameObject g eo
  have hcnt : g.poisonousCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.poisonousCount eo.keywords := by
    unfold poisonousCount
    rw [KeywordAbility.poisonousCount_eq_poisonousValues_size,
      KeywordAbility.poisonousCount_eq_poisonousValues_size]
    exact congrArg Array.size hvals
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasPoisonous
  rw [← KeywordAbility.poisonousCount_pos_iff, ← KeywordAbility.poisonousCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed Poisonous (`poisonousValues = #[]`,
`hasPoisonous = false`, `poisonousCount = 0`) and `retainsBase = false`. -/
theorem mkLayer6InitState_masked_no_poisonous (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.poisonousValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasPoisonous
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.poisonousCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  simp [mkLayer6InitState, KeywordAbility.poisonousValues, KeywordAbility.hasPoisonous,
    KeywordAbility.poisonousCount]

/-- CR 613.1a,c,f / 702.70a–b: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `poisonousValues`, `poisonousCount`, and `hasPoisonous` of `bc.keywords`
whenever tracking keywords (invariant under Layer-3 text changes). -/
theorem mkLayer6InitState_faceUp_poisonous (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.poisonousValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.poisonousValues bc.keywords ∧
    KeywordAbility.poisonousCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.poisonousCount bc.keywords ∧
    KeywordAbility.hasPoisonous
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasPoisonous bc.keywords := by
  have hvals : KeywordAbility.poisonousValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.poisonousValues bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_poisonousValues]
    split
    · rfl
    · exact KeywordAbility.poisonousValues_applyTextChanges oTcs bc.keywords
  have hcnt : KeywordAbility.poisonousCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.poisonousCount bc.keywords := by
    rw [KeywordAbility.poisonousCount_eq_poisonousValues_size,
      KeywordAbility.poisonousCount_eq_poisonousValues_size, hvals]
  refine ⟨hvals, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.poisonousCount_pos_iff, ← KeywordAbility.poisonousCount_pos_iff, hcnt]

/-- CR 613.1f / 702.70a: `"loses all abilities"` (`AbilityRemoval.all`) strips all Poisonous
instances, all triggers, and `retainsBase`. -/
theorem applyLayer6Removal_all_no_poisonous (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.poisonousValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasPoisonous (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.poisonousCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  simp [applyLayer6Removal, KeywordAbility.poisonousValues, KeywordAbility.hasPoisonous,
    KeywordAbility.poisonousCount]

private theorem poisonousVal?_eq_some_iff (k : KeywordAbility) (n : Nat) :
    poisonousVal? k = some n ↔ k = .counted .poisonous n := by
  cases k with
  | counted ck m =>
    cases ck with
    | poisonous =>
      simp only [poisonousVal?, Option.some.injEq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .poisonous) h,
        fun h => (KeywordAbility.counted.inj h).2⟩
    | _ => exact ⟨fun h => by simp [poisonousVal?] at h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => by simp [poisonousVal?] at h, fun h => nomatch h⟩

private theorem filter_poisonousValues_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.poisonousValues (ks.filter p) =
      (KeywordAbility.poisonousValues ks).filter (fun n => p (.counted .poisonous n)) := by
  apply Array.ext'
  rw [poisonousValues_eq_toList_filterMap, Array.toList_filter, Array.toList_filter,
    poisonousValues_eq_toList_filterMap]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hpv : poisonousVal? k with
    | none =>
      cases hp : p k <;> simp [hpv, ih]
    | some n =>
      have hk : k = .counted .poisonous n := (poisonousVal?_eq_some_iff k n).mp hpv
      subst hk
      cases hp : p (.counted .poisonous n) <;> simp [hpv, hp, ih]

/-- CR 613.1f / 702.70a: `"loses indestructible"` leaves Poisonous completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_poisonous (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.poisonousValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.poisonousValues st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [filter_poisonousValues_eq]
    have htrue : (fun n : Nat => (KeywordAbility.counted .poisonous n != Keyword.indestructible)) =
        (fun _ => true) := by
      funext _; rfl
    rw [htrue]
    simp
  · rfl

private theorem poisonous_beq_keyword_iff (n : Nat) (k : KeywordAbility) :
    (KeywordAbility.counted .poisonous n == k) = true ↔ k = .counted .poisonous n := by
  cases k with
  | counted ck m =>
    cases ck with
    | poisonous =>
      change (true && (n == m)) = true ↔
        KeywordAbility.counted .poisonous m = .counted .poisonous n
      rw [Bool.true_and, beq_iff_eq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .poisonous) h.symm,
        fun h => (KeywordAbility.counted.inj h).2.symm⟩
    | _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_poisonous_iff (ks : Array KeywordAbility) (n : Nat) :
    ks.contains (.counted .poisonous n) = true ↔ KeywordAbility.counted .poisonous n ∈ ks := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    rw [(poisonous_beq_keyword_iff n k).mp hbeq] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨.counted .poisonous n, Array.mem_toList_iff.mpr hmem,
      (poisonous_beq_keyword_iff n (.counted .poisonous n)).mpr rfl⟩

/-- CR 613.1f / 702.70a–b: `"loses [keywords]"` (with `trackKw = true`) removes exactly those
`Poisonous n` instances whose `.counted .poisonous n` appears in `ks`, preserving all other
`Poisonous m` instances (`m ≠ n`) intact. -/
theorem applyLayer6Removal_loseKeywords_poisonousValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.poisonousValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.poisonousValues st.kw).filter
        (fun n => !ks.contains (.counted .poisonous n)) := by
  unfold applyLayer6Removal
  simp only [↓reduceIte]
  rw [filter_poisonousValues_eq]
  congr 1
  funext n
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true, array_contains_poisonous_iff]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    have heq : r = .counted .poisonous n := by
      cases r with
      | counted ck m =>
        change ((ck == CountedKeyword.poisonous) && (m == n)) = true at hmatch
        rw [Bool.and_eq_true, countedKeyword_beq_poisonous_iff, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        rfl
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    subst heq
    exact Array.mem_toList_iff.mp hr
  · intro hmem
    refine ⟨.counted .poisonous n, Array.mem_toList_iff.mpr hmem, ?_⟩
    change ((CountedKeyword.poisonous == CountedKeyword.poisonous) && (n == n)) = true
    rw [Bool.and_eq_true, countedKeyword_beq_poisonous_iff, beq_iff_eq]
    exact ⟨rfl, rfl⟩

/-- CR 613.1f / 702.70a: `"loses [keywords]"` leaves Poisonous completely untouched whenever `ks`
contains no Poisonous keyword. -/
theorem applyLayer6Removal_loseKeywords_preserves_poisonous (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasPoisonous ks = false) :
    KeywordAbility.poisonousValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.poisonousValues st.kw := by
  cases trackKw with
  | false => rfl
  | true =>
    rw [applyLayer6Removal_loseKeywords_poisonousValues]
    have hkeep : ∀ n, (!ks.contains (.counted .poisonous n)) = true := fun n => by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hmem
      have hhas : KeywordAbility.hasPoisonous ks = true :=
        (KeywordAbility.hasPoisonous_iff_exists_mem ks).mpr
          ⟨n, (array_contains_poisonous_iff ks n).mp hmem⟩
      rw [hhas] at hno
      exact Bool.noConfusion hno
    have hfn : (fun n => !ks.contains (.counted .poisonous n)) = (fun _ => true) := funext hkeep
    rw [hfn]
    simp

/-- CR 613.1f / 702.70b: Layer-6 ability removals never increase the count of Poisonous instances. -/
theorem applyLayer6Removal_poisonousCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.poisonousCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.poisonousCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.poisonousCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_poisonousCount_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_poisonousCount_le st.kw _
    · exact Nat.le_refl _

/-- CR 613.1f / 702.70a: Any Layer-6 entry whose `addKw` contains Poisonous grants Poisonous to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasPoisonous_of_addPoisonous (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasPoisonous e.addKw = true) :
    KeywordAbility.hasPoisonous (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasPoisonous_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.70b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` appends `e.addKw`'s `poisonousValues` cumulatively onto `cur.kw` and adds
their `poisonousCount`s. -/
theorem applyLayer6Entry_poisonous_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.poisonousValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.poisonousValues cur.kw ++ KeywordAbility.poisonousValues e.addKw ∧
    KeywordAbility.poisonousCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.poisonousCount cur.kw + KeywordAbility.poisonousCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.poisonousValues_merge cur.kw e.addKw,
      KeywordAbility.poisonousCount_merge cur.kw e.addKw⟩

/-- CR 101.2 / 613.1f / 702.70b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases the count of Poisonous instances. -/
theorem finalizeLayer6State_poisonousCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.poisonousCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.poisonousCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.poisonousCount st'.kw ≤ KeywordAbility.poisonousCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_poisonousCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 101.2 / 613.1f / 702.70a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Poisonous instance `n` in `st.kw` as a `poisonousTrigger n` in the finalized `triggers`
array (with exact multiplicity from `expandedKeywordTriggers`), while stripping any `Poisonous n`
forbidden by `cantHaveKeywords`. -/
theorem finalizeLayer6State_full_poisonous_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .poisonous n ∈ fin.kw →
      KeywordAbility.poisonousTrigger n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.poisonousTrigger n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_poisonous_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.70a–b / 613.1f: In `.full` mode, the number of `poisonousTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.poisonousCount fin.kw` (one separate
`poisonousTrigger n` per finalized `Poisonous n` instance). -/
theorem finalizeLayer6State_full_poisonousTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.poisonousCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.poisonousTriggerVal?).size := by
  intro fin
  change KeywordAbility.poisonousCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filterMap
      KeywordAbility.poisonousTriggerVal?).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfmApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filterMap KeywordAbility.poisonousTriggerVal?).size =
        (u.filterMap KeywordAbility.poisonousTriggerVal?).size +
          (v.filterMap KeywordAbility.poisonousTriggerVal?).size := fun u v => by
    have h : (u ++ v).filterMap KeywordAbility.poisonousTriggerVal? =
        u.filterMap KeywordAbility.poisonousTriggerVal? ++
          v.filterMap KeywordAbility.poisonousTriggerVal? := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfmApp]
  rw [expandedKeywordTriggers_filterMap_poisonousTriggerVal?,
    ← KeywordAbility.poisonousCount_eq_poisonousValues_size]
  omega

/-- CR 613.1f / 702.70a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasPoisonous`. -/
theorem evalLayer6Fast_hasPoisonous_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasPoisonous (g.evalLayer6Fast o).kw =
      KeywordAbility.hasPoisonous (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasPoisonous (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.70a–b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.poisonousValues`. -/
theorem evalLayer6Fast_poisonousValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousValues (g.evalLayer6Fast o).kw =
      KeywordAbility.poisonousValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.poisonousValues (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.70b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.poisonousCount`. -/
theorem evalLayer6Fast_poisonousCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousCount (g.evalLayer6Fast o).kw =
      KeywordAbility.poisonousCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.poisonousCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.70a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Poisonous triggers). -/
theorem triggeredAbilities_eq_evalLayer6_poisonous (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.70a: `Game.snapshot g o` records the exact Layer-6 Poisonous presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasPoisonous_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasPoisonous (g.snapshot o).keywords =
      KeywordAbility.hasPoisonous (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.70a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Poisonous presence. -/
theorem snapshot_hasPoisonous_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasPoisonous (g.snapshot o).keywords =
      KeywordAbility.hasPoisonous (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasPoisonous_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.70a–b: `Game.snapshot g o` records the exact Layer-6 Poisonous values
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_poisonousValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.poisonousValues (g.snapshot o).keywords =
      KeywordAbility.poisonousValues (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.70a–b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Poisonous values. -/
theorem snapshot_poisonousValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousValues (g.snapshot o).keywords =
      KeywordAbility.poisonousValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_poisonousValues_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.70b: `Game.snapshot g o` records the exact Layer-6 Poisonous
multiplicity of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_poisonousCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.poisonousCount (g.snapshot o).keywords =
      KeywordAbility.poisonousCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.70b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Poisonous multiplicity. -/
theorem snapshot_poisonousCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.poisonousCount (g.snapshot o).keywords =
      KeywordAbility.poisonousCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_poisonousCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.70a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_poisonous (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
