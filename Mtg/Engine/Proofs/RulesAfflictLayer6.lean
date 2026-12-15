import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.130 Afflict AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesAfflictLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.130 (Afflict)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.130a** (AST, `CountedKeyword.afflict` / `ParamKeywordTag.counted .afflict` canonical
  Oracle name and parsing, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasAfflict`, exact `KeywordAbility.expand (.counted .afflict n)` producing
  the sole `"Whenever this creature becomes blocked, defending player loses N life."`
  triggered ability `afflictTrigger n` with zero static/activated/special-action/
  additional-cost/alternative-cost/spell-instruction expansions, `usesLookBack = false` per
  CR 603.10 and `isAttackTrigger = false` per CR 508.3a / 509.3c, `activeZones = #[.battlefield]`
  per CR 113.6, `interveningIf? = none` per CR 603.4, `grouping = .perOccurrence` per CR 603.2c,
  `effect.targets = .none` per CR 115.10a, `isManaAbility = false` per CR 605.1b, Layer-3
  text-change invariance across `KeywordAbility.counted .afflict n`, `afflictValues`,
  `afflictCount`, and `hasAfflict`, and `EventObject` LKI consistency)
- **CR 702.130b** (cumulative multiplicity of multiple afflict instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` preserving every identical and distinct
  `.counted .afflict n` instance additively rather than deduplicating, `KeywordAbility.expandAll`
  and `expandedKeywordTriggers` emitting one `afflictTrigger n` per `.counted .afflict n`
  instance—including `Afflict 0` and mixed keyword arrays—with an exact bijection between
  `afflictValues ks` and `afflictTriggerVal?`-extracted triggers in `expandedKeywordTriggers ks`)
- **CR 122.1b** (absence of afflict keyword counters: `CounterKind.grantedKeyword?_ne_afflict`,
  `keywordCounterAbilities_afflictValues_empty`, `keywordCounterAbilities_hasAfflict_false`, and
  `keywordCounterAbilities_afflictCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down masking and face-up multiplicity preservation, `applyLayer6Removal` across `.all`,
  `.loseIndestructible`, and selective `.loseKeywords` filtering by exact `Afflict N`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode trigger expansion, `evalLayer6Fast` vs. `evalLayer6` agreement
  on both keywords and triggers, and `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesAfflict`, which adds CR 702.130a–b trigger-pattern
matching (`flattenDisjuncts`, `BatchEventMask`, `patternCouldMatchMask`, `matchCombatPattern`,
`matchAtomicPattern` for `.becomesBlocked (.sameAs .this)`), non-block/already-blocked/attack
exclusions (CR 506.4 / 508.1m / 508.3a / 508.4 / 509.1h / 509.3c), trigger conditions and
CR 603.2d trigger doubling (`triggerConditionHolds`, `extraTriggerCopies`,
`enqueueWaitingTriggers`), Declare Blockers state reducers and phased-out exclusion
(CR 110.1 / 506.4 / 509.1h / 702.26b), defending-player resolution across players, planeswalkers,
battles, and departed/removed attackers (CR 113.7a / 310.9d / 400.7 / 506.2 / 506.4c / 508.5 /
608.2h / 800.4a), `execLife` & `Game.loseLife` resolution (`Afflict 0` no-op, living vs. departed
defending player, CR 119.3 / 120.3 non-damage life loss, CR 101.2 / 119.8 `"can't lose life"`
and CR 101.2 `"life total can't change"` guards, and CR 614.1a life-loss replacements),
`applyLifeEvent` / `applyChange` exact life subtraction and multi-instance accumulation (including
Two-Headed Giant shared team life and teammate life-loss prohibition per CR 810.9 / 810.9h), and
CR 104.3b / 119.6 / 704.5a / 704.6a / 810.8a,c zero-or-less-life SBA loss theorems
(`sbaApplyPlayerLosses`).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Afflict n` keyword ability (CR 702.130a). -/
def afflict (n : Nat) : KeywordAbility := .counted .afflict n

end Keyword

namespace KeywordAbility

/-- The CR 702.130a triggered ability expanded from `Afflict n`:
`"Whenever this creature becomes blocked, defending player loses N life."` -/
def afflictTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .becomesBlocked (.sameAs .this)
    effect := {
      body := .life (.lose .defendingPlayer (.const (Int.ofNat n))) } }

/-- True when `ks` contains any `Afflict N` keyword ability (CR 702.130a). -/
def hasAfflict (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted .afflict _ => true | _ => false

/-- Individual afflict values `n` for each `.counted .afflict n` instance in `ks`, preserving
order and multiplicity (CR 702.130a–b). -/
def afflictValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .afflict n => some n | _ => none

/-- Total number of `Afflict N` instances in `ks` (CR 702.130b: each triggers separately). -/
def afflictCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .counted .afflict _ => acc + 1 | _ => acc) 0

/-- Extract `n` when `tr` is the exact CR 702.130a Afflict trigger `afflictTrigger n`. -/
def afflictTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever, .becomesBlocked (.sameAs .this) 1, .perOccurrence, none, [.battlefield],
    .unlimited, [], [], .life (.lose .defendingPlayer (.const (Int.ofNat n))) =>
    some n
  | _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Afflict N` keyword ability in Layer 6 (CR 702.130a). -/
def hasAfflict (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasAfflict (g.currentKeywords o)

/-- Individual afflict values for each `.counted .afflict n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.130a–b). -/
def afflictValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.afflictValues (g.currentKeywords o)

/-- Number of `Afflict N` instances currently on `o` in Layer 6 (CR 702.130b). -/
def afflictCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.afflictCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `KeywordAbility.counted .afflict` -/

private def isAfflictKw : KeywordAbility → Bool
  | .counted .afflict _ => true
  | _ => false

private def afflictVal? : KeywordAbility → Option Nat
  | .counted .afflict n => some n
  | _ => none

private theorem countedKeyword_beq_afflict_iff (ck : CountedKeyword) :
    (ck == CountedKeyword.afflict) = true ↔ ck = .afflict := by
  cases ck <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem paramKeywordTag_beq_counted_afflict_iff (pt : ParamKeywordTag) :
    (pt == ParamKeywordTag.counted .afflict) = true ↔ pt = .counted .afflict := by
  cases pt with
  | counted ck =>
    change (ck == CountedKeyword.afflict) = true ↔ ParamKeywordTag.counted ck = .counted .afflict
    rw [countedKeyword_beq_afflict_iff]
    exact ⟨fun h => congrArg ParamKeywordTag.counted h, fun h => ParamKeywordTag.counted.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem hasAfflict_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasAfflict ks = ks.toList.any isAfflictKw := by
  unfold KeywordAbility.hasAfflict
  rw [← Array.any_toList]
  rfl

private theorem list_afflictCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .counted .afflict _ => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap afflictVal?).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | counted ck n =>
      cases ck with
      | afflict =>
        rw [ih (init + 1)]
        simp [afflictVal?]
        omega
      | _ =>
        rw [ih init]
        rfl
    | _ =>
      rw [ih init]
      rfl

private theorem afflictCount_eq_filterMap_length (arr : Array KeywordAbility) :
    KeywordAbility.afflictCount arr = (arr.toList.filterMap afflictVal?).length := by
  unfold KeywordAbility.afflictCount
  rw [← Array.foldl_toList, list_afflictCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem afflictValues_eq_toList_filterMap (ks : Array KeywordAbility) :
    (KeywordAbility.afflictValues ks).toList = ks.toList.filterMap afflictVal? := by
  unfold KeywordAbility.afflictValues
  rw [Array.toList_filterMap]
  rfl

private theorem afflictValues_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.afflictValues (ks.push k) =
      match k with
      | .counted .afflict n => (KeywordAbility.afflictValues ks).push n
      | _ => KeywordAbility.afflictValues ks := by
  apply Array.ext'
  rw [afflictValues_eq_toList_filterMap, Array.toList_push, List.filterMap_append]
  cases k with
  | counted ck n =>
    cases ck with
    | afflict => simp [afflictVal?, afflictValues_eq_toList_filterMap]
    | _ => simp [afflictVal?, afflictValues_eq_toList_filterMap]
  | _ =>
    simp [afflictVal?, afflictValues_eq_toList_filterMap]

private theorem afflictValues_append (a b : Array KeywordAbility) :
    KeywordAbility.afflictValues (a ++ b) =
      KeywordAbility.afflictValues a ++ KeywordAbility.afflictValues b := by
  apply Array.ext'
  rw [afflictValues_eq_toList_filterMap, Array.toList_append, Array.toList_append,
    List.filterMap_append, afflictValues_eq_toList_filterMap, afflictValues_eq_toList_filterMap]

private theorem list_filterMap_afflictVal_length_filter_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    ((xs.filter p).filterMap afflictVal?).length ≤ (xs.filterMap afflictVal?).length := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hval : afflictVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega
    | true =>
      simp only [↓reduceIte]
      cases hval : afflictVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega

private theorem array_filter_afflictCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.afflictCount (ks.filter p) ≤ KeywordAbility.afflictCount ks := by
  rw [afflictCount_eq_filterMap_length, afflictCount_eq_filterMap_length, Array.toList_filter]
  exact list_filterMap_afflictVal_length_filter_le ks.toList p

/-! ### 1. CR 702.130a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.130a: Canonical Oracle text name of `CountedKeyword.afflict`. -/
theorem afflict_oracleName : CountedKeyword.afflict.oracleName = "afflict" := rfl

/-- CR 702.130a: `CountedKeyword.afflict` belongs to `CountedKeyword.all`. -/
theorem afflict_mem_all : CountedKeyword.afflict ∈ CountedKeyword.all := by
  simp [CountedKeyword.all]

/-- CR 702.130a: `CountedKeyword.ofOracle?` parses `"afflict"` to `some .afflict`. -/
theorem afflict_ofOracle? : CountedKeyword.ofOracle? "afflict" = some .afflict := rfl

/-- CR 702.130b: Multiple instances of afflict are cumulative (`CountedKeyword.isCumulative = true`). -/
theorem afflict_isCumulative : CountedKeyword.afflict.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.130a: Canonical Oracle text name of `ParamKeywordTag.counted .afflict`. -/
theorem counted_afflict_oracleName :
    (ParamKeywordTag.counted .afflict).oracleName = "afflict" := rfl

/-- CR 702.130a: `ParamKeywordTag.ofOracle?` parses `"afflict"` to `some (.counted .afflict)`. -/
theorem counted_afflict_ofOracle? :
    ParamKeywordTag.ofOracle? "afflict" = some (.counted .afflict) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "afflict".trimAscii.copy = "afflict" :=
    trimAscii_copy_eq_self_of_no_ws "afflict" (by decide)
  have hlow : "afflict".map Char.toLower = "afflict" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.130a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Afflict"` to
`some (.counted .afflict)`. -/
theorem counted_afflict_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Afflict" = some (.counted .afflict) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Afflict".trimAscii.copy = "Afflict" :=
    trimAscii_copy_eq_self_of_no_ws "Afflict" (by decide)
  have hlow : "Afflict".map Char.toLower = "afflict" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.130a: Layer-3 text-changing effects leave `CountedKeyword.afflict`
unchanged. -/
theorem applyTextChanges_countedKeyword_afflict (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.afflict = CountedKeyword.afflict := rfl

/-- CR 612.2 / 613.1c / 702.130a: Layer-3 text-changing effects leave `KeywordAbility.counted .afflict n`
completely unchanged. -/
theorem applyTextChanges_afflict (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .afflict n) =
      KeywordAbility.counted .afflict n := by
  change (if tcs.isEmpty then KeywordAbility.counted .afflict n
          else KeywordAbility.counted .afflict n) = KeywordAbility.counted .afflict n
  split <;> rfl

private theorem applyTextChanges_keywordAbility_afflictVal? (tcs : Array TextChange)
    (k : KeywordAbility) :
    afflictVal? (HasTextChange.applyTextChanges tcs k) = afflictVal? k := by
  by_cases hemp : tcs.isEmpty = true
  · change afflictVal? (if tcs.isEmpty then k else _) = afflictVal? k
    simp [hemp]
  · cases k with
    | counted ck n =>
      cases ck with
      | afflict => rw [applyTextChanges_afflict]
      | _ =>
        change afflictVal? (if tcs.isEmpty then _ else KeywordAbility.counted _ _) = none
        simp [hemp, afflictVal?]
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
      change afflictVal? (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- CR 612.2 / 613.1c / 702.130a: Empty Layer-3 text changes leave
`KeywordAbility.afflictTrigger n` unchanged. -/
theorem applyTextChanges_empty_afflictTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.afflictTrigger n) =
      KeywordAbility.afflictTrigger n := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.130b: Multiple instances of afflict on the same creature trigger separately. -/
theorem afflict_isCumulative (n : Nat) :
    (KeywordAbility.counted .afflict n).isCumulative = true := rfl

/-- CR 702.130a: Keyword-tag matching for `Afflict N` (`"with afflict"` / `"without afflict"`). -/
theorem matchesTag_afflict (n : Nat) :
    (KeywordAbility.counted .afflict n).matchesTag (.param (.counted .afflict)) = true := rfl

/-- CR 702.130a: `Afflict N` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_afflict_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .afflict n).matchesTag (.simple sk) = false := rfl

/-- CR 702.130a: `Afflict N` matches a parameterized tag `.param pt` iff
`pt = .counted .afflict`. -/
theorem matchesTag_afflict_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .afflict n).matchesTag (.param pt) = true ↔
      pt = .counted .afflict := by
  cases pt with
  | counted ck =>
    change (CountedKeyword.afflict == ck) = true ↔
      ParamKeywordTag.counted ck = .counted .afflict
    cases ck <;>
      first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.130a: A `KeywordAbility` matches `.param (.counted .afflict)` iff it is
`.counted .afflict n` for some `n : Nat`. -/
theorem matchesTag_eq_param_afflict_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .afflict)) = true ↔ ∃ n, kw = .counted .afflict n := by
  cases kw with
  | counted ck n =>
    change (ck == CountedKeyword.afflict) = true ↔
      ∃ m, KeywordAbility.counted ck n = .counted .afflict m
    rw [countedKeyword_beq_afflict_iff]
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

/-- CR 702.130a: `KeywordAbility.hasTag ks (.param (.counted .afflict))` agrees identically with
`KeywordAbility.hasAfflict ks`. -/
theorem hasTag_afflict_eq_hasAfflict (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .afflict)) = KeywordAbility.hasAfflict ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag
  rw [hasAfflict_eq_any_list, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hmt⟩
    rcases (matchesTag_eq_param_afflict_iff k).mp hmt with ⟨n, rfl⟩
    exact ⟨.counted .afflict n, hk, rfl⟩
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | afflict => exact ⟨.counted .afflict n, hk, rfl⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his

/-- CR 702.130a: `Afflict N` expands purely to its `"becomes blocked"` defending-player life-loss
triggered ability (`afflictTrigger n`), with no static, activated, special-action,
additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_afflict_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities = #[afflictTrigger n] ∧
    (KeywordAbility.expand (.counted .afflict n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .afflict n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.130a / 508.3a / 509.3c / 603.10: Afflict's `"becomes blocked"` trigger pattern is
neither a look-back trigger (`usesLookBack = false`, CR 603.10) nor an attack trigger
(`isAttackTrigger = false`, CR 508.3a / 509.3c). -/
theorem expand_afflict_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .afflict n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  simp [KeywordAbility.expand, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.130a / 113.6 / 115.10a / 509.3c / 603.2c / 603.4 / 605.1b:
Structural contract of `afflictTrigger n`: a battlefield-only, non-targeting, non-mana,
unconditional (`interveningIf? = none`), unlimited, `.perOccurrence` `"Whenever"` triggered
ability with pattern `.becomesBlocked (.sameAs .this)` whose body causes `.defendingPlayer`
to lose `n` life. -/
theorem afflictTrigger_fields (n : Nat) :
    (afflictTrigger n).word = .whenever ∧
    (afflictTrigger n).pattern = .becomesBlocked (.sameAs .this) ∧
    (afflictTrigger n).grouping = .perOccurrence ∧
    (afflictTrigger n).interveningIf? = none ∧
    (afflictTrigger n).activeZones = #[.battlefield] ∧
    (afflictTrigger n).limit = .unlimited ∧
    (afflictTrigger n).effect.targets = .none ∧
    (afflictTrigger n).effect.body =
      .life (.lose .defendingPlayer (.const (Int.ofNat n))) ∧
    (afflictTrigger n).onceEachTurn = false ∧
    (afflictTrigger n).onceEver = false ∧
    (afflictTrigger n).optionalOnceEachTurn = false ∧
    (afflictTrigger n).isManaAbility = false ∧
    (afflictTrigger n).isManaSpentCastScry = false := by
  have hmana : (afflictTrigger n).isManaAbility = false := by
    simp [afflictTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `afflictTriggerVal?` recovers `some n` from `afflictTrigger n`. -/
theorem afflictTriggerVal?_afflictTrigger (n : Nat) :
    afflictTriggerVal? (afflictTrigger n) = some n := rfl

/-- `afflictTriggerVal? tr = some n` iff `tr = afflictTrigger n`. -/
theorem afflictTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    afflictTriggerVal? tr = some n ↔ tr = afflictTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩⟩
    unfold afflictTriggerVal? at h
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
    exact afflictTriggerVal?_afflictTrigger n

/-- `afflictTrigger` is injective in `n` (distinct `Afflict n` and `Afflict m` produce
distinct triggered abilities). -/
theorem afflictTrigger_injective {n m : Nat}
    (h : afflictTrigger n = afflictTrigger m) : n = m := by
  have h1 := congrArg afflictTriggerVal? h
  simp [afflictTriggerVal?_afflictTrigger] at h1
  exact h1

/-- CR 612.2 / 613.1c / 702.130a–b: Layer-3 text-changing effects preserve `afflictValues`
identically across any keyword array. -/
theorem afflictValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.afflictValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.afflictValues ks := by
  change KeywordAbility.afflictValues
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · apply Array.ext'
    rw [afflictValues_eq_toList_filterMap, afflictValues_eq_toList_filterMap,
      Array.toList_map, List.filterMap_map]
    congr 1
    funext k
    exact HasTextChange.applyTextChanges_keywordAbility_afflictVal? tcs k

/-- CR 612.2 / 613.1c / 702.130b: Layer-3 text-changing effects preserve `afflictCount`
identically. -/
theorem afflictCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.afflictCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.afflictCount ks := by
  rw [afflictCount_eq_filterMap_length, afflictCount_eq_filterMap_length,
    ← afflictValues_eq_toList_filterMap, ← afflictValues_eq_toList_filterMap,
    afflictValues_applyTextChanges]

/-- CR 612.2 / 613.1c / 702.130a: Layer-3 text-changing effects neither add nor remove Afflict. -/
theorem hasAfflict_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasAfflict (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasAfflict ks := by
  apply Bool.eq_iff_iff.mpr
  rw [hasAfflict_eq_any_list, hasAfflict_eq_any_list]
  have hiff : ∀ arr : Array KeywordAbility,
      arr.toList.any isAfflictKw = true ↔ 0 < (KeywordAbility.afflictValues arr).size := by
    intro arr
    rw [List.any_eq_true, ← Array.length_toList, afflictValues_eq_toList_filterMap,
      List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨k, hk, his⟩
      cases k with
      | counted ck n =>
        cases ck with
        | afflict => exact ⟨n, List.mem_filterMap.mpr ⟨.counted .afflict n, hk, rfl⟩⟩
        | _ => exact Bool.noConfusion his
      | _ => exact Bool.noConfusion his
    · rintro ⟨n, hn⟩
      rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
      cases k with
      | counted ck m =>
        cases ck with
        | afflict => exact ⟨.counted .afflict m, hk, rfl⟩
        | _ => simp [afflictVal?] at hval
      | _ => simp [afflictVal?] at hval
  rw [hiff, hiff, afflictValues_applyTextChanges]

/-! ### 2. CR 702.130b — Cumulativity & Multiplicity Preservation -/

/-- CR 702.130b: `afflictCount ks` equals `(afflictValues ks).size`. -/
theorem afflictCount_eq_afflictValues_size (ks : Array KeywordAbility) :
    KeywordAbility.afflictCount ks = (KeywordAbility.afflictValues ks).size := by
  rw [afflictCount_eq_filterMap_length, ← afflictValues_eq_toList_filterMap, Array.length_toList]

/-- CR 702.130a: `hasAfflict ks = true` iff `ks` contains `.counted .afflict n` for some `n`. -/
theorem hasAfflict_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasAfflict ks = true ↔ ∃ n, KeywordAbility.counted .afflict n ∈ ks := by
  rw [hasAfflict_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | afflict => exact ⟨n, Array.mem_toList_iff.mp hk⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his
  · rintro ⟨n, hn⟩
    exact ⟨.counted .afflict n, Array.mem_toList_iff.mpr hn, rfl⟩

/-- `0 < afflictCount ks` iff `hasAfflict ks = true`. -/
theorem afflictCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.afflictCount ks ↔ KeywordAbility.hasAfflict ks = true := by
  rw [afflictCount_eq_filterMap_length, List.length_pos_iff_exists_mem, hasAfflict_iff_exists_mem]
  constructor
  · rintro ⟨n, hn⟩
    rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
    cases k with
    | counted ck m =>
      cases ck with
      | afflict => exact ⟨m, Array.mem_toList_iff.mp hk⟩
      | _ => simp [afflictVal?] at hval
    | _ => simp [afflictVal?] at hval
  · rintro ⟨n, hn⟩
    exact ⟨n, List.mem_filterMap.mpr ⟨.counted .afflict n, Array.mem_toList_iff.mpr hn, rfl⟩⟩

/-- CR 702.130b / 113.2c: Adding `.counted .afflict n` always pushes a new entry (never
deduplicating against existing Afflict instances). -/
theorem add_afflict (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .afflict n) = ks.push (.counted .afflict n) := rfl

/-- CR 702.130b: Adding `.counted .afflict n` appends `n` to `afflictValues`. -/
theorem afflictValues_add_afflict (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.afflictValues (KeywordAbility.add ks (.counted .afflict n)) =
      (KeywordAbility.afflictValues ks).push n := by
  rw [add_afflict, afflictValues_push]

/-- CR 702.130b: Adding any keyword `k` appends `n` to `afflictValues` iff
`k = .counted .afflict n`, and leaves `afflictValues` unchanged otherwise. -/
theorem afflictValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.afflictValues (KeywordAbility.add ks k) =
      match k with
      | .counted .afflict n => (KeywordAbility.afflictValues ks).push n
      | _ => KeywordAbility.afflictValues ks := by
  cases k with
  | counted ck n =>
    cases ck with
    | afflict => exact afflictValues_add_afflict ks n
    | _ =>
      unfold KeywordAbility.add
      split
      · rw [afflictValues_push]
      · rfl
  | _ =>
    unfold KeywordAbility.add
    split
    · rw [afflictValues_push]
    · rfl

/-- CR 702.130b: Adding `.counted .afflict n` strictly increments `afflictCount` by `1`. -/
theorem afflictCount_add_afflict (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.afflictCount (KeywordAbility.add ks (.counted .afflict n)) =
      KeywordAbility.afflictCount ks + 1 := by
  rw [afflictCount_eq_afflictValues_size, afflictCount_eq_afflictValues_size,
    afflictValues_add_afflict, Array.size_push]

/-- CR 702.130b: Adding any keyword `k` increments `afflictCount` by `1` iff `k` is an Afflict
instance, and preserves it otherwise. -/
theorem afflictCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.afflictCount (KeywordAbility.add ks k) =
      KeywordAbility.afflictCount ks + match k with | .counted .afflict _ => 1 | _ => 0 := by
  rw [afflictCount_eq_afflictValues_size, afflictCount_eq_afflictValues_size,
    afflictValues_add]
  cases k with
  | counted ck n => cases ck <;> simp
  | _ => simp

/-- CR 702.130b: Merging two afflict instances retains both entries (even for identical `n`). -/
theorem merge_afflict_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .afflict n] #[.counted .afflict m] =
      #[.counted .afflict n, .counted .afflict m] := rfl

/-- CR 702.130b: Merging `a` and `b` concatenates their `afflictValues` in order. -/
theorem afflictValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.afflictValues (KeywordAbility.merge a b) =
      KeywordAbility.afflictValues a ++ KeywordAbility.afflictValues b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.afflictValues (xs.foldl add acc) =
        KeywordAbility.afflictValues acc ++ (xs.filterMap afflictVal?).toArray by
    have h := this b.toList a
    rw [← afflictValues_eq_toList_filterMap] at h
    simpa using h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, afflictValues_add]
    cases k with
    | counted ck n =>
      cases ck with
      | afflict =>
        apply Array.ext'
        simp [afflictVal?]
      | _ => rfl
    | _ => rfl

/-- Merging two keyword arrays has Afflict iff either input array has Afflict. -/
theorem merge_hasAfflict_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasAfflict (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasAfflict a = true ∨ KeywordAbility.hasAfflict b = true := by
  rw [← afflictCount_pos_iff, ← afflictCount_pos_iff, ← afflictCount_pos_iff,
    afflictCount_eq_afflictValues_size, afflictCount_eq_afflictValues_size,
    afflictCount_eq_afflictValues_size, afflictValues_merge, Array.size_append]
  omega

/-- CR 702.130b: Merging `a` and `b` adds their Afflict counts exactly. -/
theorem afflictCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.afflictCount (KeywordAbility.merge a b) =
      KeywordAbility.afflictCount a + KeywordAbility.afflictCount b := by
  rw [afflictCount_eq_afflictValues_size, afflictCount_eq_afflictValues_size,
    afflictCount_eq_afflictValues_size, afflictValues_merge, Array.size_append]

/-- CR 702.130b: Merging an array of keyword arrays via `KeywordAbility.mergeAll` adds their
Afflict counts across every input array. -/
theorem afflictCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.afflictCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.afflictCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.afflictCount (xs.foldl merge acc) =
        xs.foldl (fun n ks => n + KeywordAbility.afflictCount ks)
          (KeywordAbility.afflictCount acc) by
    have h := this kss.toList #[]
    simpa [KeywordAbility.afflictCount] using h
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, afflictCount_merge]

private theorem mergeAll_triggeredAbilities_foldl_af (xs : List ExpandedKeyword)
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

private theorem expandAll_push_triggeredAbilities_af (ks : Array KeywordAbility)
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
theorem expandAll_append_triggeredAbilities_af (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_triggeredAbilities_foldl_af (b.map expand).toList _

/-- CR 702.130a–b: Pushing `.counted .afflict n` onto `ks` appends `afflictTrigger n` onto
`(KeywordAbility.expandAll ks).triggeredAbilities`. -/
theorem expandAll_push_afflict_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .afflict n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (afflictTrigger n) := by
  rw [expandAll_push_triggeredAbilities_af, (expand_afflict_triggered n).1]
  simp

/-- CR 702.130a–b: Expanding `k` identical instances of `.counted .afflict n` produces `k` separate
copies of `afflictTrigger n`. -/
theorem expandAll_replicate_afflict_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .afflict n))).triggeredAbilities =
      Array.replicate k (afflictTrigger n) := by
  induction k with
  | zero =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_afflict_triggeredAbilities, ih, Array.replicate_succ]

/-- CR 702.130a–b: Expanding any array of Afflict instances `ns.map (.counted .afflict)`
(identical or distinct values, including `Afflict 0`) produces exactly `ns.map afflictTrigger`. -/
theorem expandAll_map_afflict_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .afflict))).triggeredAbilities =
      ns.map afflictTrigger := by
  suffices ∀ (xs : List Nat),
      (KeywordAbility.expandAll (xs.toArray.map (KeywordAbility.counted .afflict))).triggeredAbilities =
        xs.toArray.map afflictTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandAll_append_triggeredAbilities_af, ih, Array.map_append]
    congr 1
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.merge,
      ExpandedKeyword.empty, (expand_afflict_triggered n).1]

end KeywordAbility

namespace EventObject

/-- CR 702.130a / 113.7a: An `EventObject` snapshot has Afflict iff its recorded `keywords`
contains `.counted .afflict n` for some `n`. -/
theorem hasAfflict_iff_mem (eo : EventObject) :
    KeywordAbility.hasAfflict eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .afflict n ∈ eo.keywords :=
  KeywordAbility.hasAfflict_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Afflict Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grant Afflict. -/
theorem grantedKeyword?_ne_afflict (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .afflict n) := by
  cases ck <;> simp [CounterKind.grantedKeyword?]

end CounterKind

namespace Game

private theorem afflictValues_replicate_nonAfflict (m : Nat) (kw : KeywordAbility)
    (hnon : ∀ n, kw ≠ .counted .afflict n) :
    KeywordAbility.afflictValues (Array.replicate m kw) = #[] := by
  induction m with
  | zero => simp [KeywordAbility.afflictValues]
  | succ k ih =>
    rw [Array.replicate_succ, afflictValues_push]
    cases kw with
    | counted ck n =>
      cases ck with
      | afflict => exact absurd rfl (hnon n)
      | _ => exact ih
    | _ => exact ih

private theorem keywordCounterAbilities_afflictValues_aux (o : GameObject) :
    KeywordAbility.afflictValues (Game.keywordCounterAbilities o) = #[] := by
  unfold Game.keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.afflictValues]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoAf : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ n, p.2 ≠ .counted .afflict n := by
      intro p hp n heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact CounterKind.grantedKeyword?_ne_afflict k n (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ n, p.2 ≠ .counted .afflict n) →
        KeywordAbility.afflictValues acc = #[] →
        KeywordAbility.afflictValues
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoAf rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.afflictValues_merge, hacc, Array.empty_append]
        have hkw : ∀ n, kw ≠ .counted .afflict n := hall (k, kw) List.mem_cons_self
        split
        · exact afflictValues_replicate_nonAfflict _ kw hkw
        · exact afflictValues_replicate_nonAfflict 1 kw hkw
      · exact hacc

/-- CR 122.1b: `Game.keywordCounterAbilities o` never contains any Afflict value. -/
theorem keywordCounterAbilities_afflictValues_empty (o : GameObject) :
    KeywordAbility.afflictValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_afflictValues_aux o

/-- CR 122.1b: `Game.keywordCounterAbilities o` never grants Afflict (`hasAfflict = false`). -/
theorem keywordCounterAbilities_hasAfflict_false (o : GameObject) :
    KeywordAbility.hasAfflict (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.afflictCount_pos_iff _).mpr h
  rw [KeywordAbility.afflictCount_eq_afflictValues_size,
    keywordCounterAbilities_afflictValues_empty] at hpos
  simp at hpos

/-- CR 122.1b: `Game.keywordCounterAbilities o` contributes `0` Afflict instances. -/
theorem keywordCounterAbilities_afflictCount_zero (o : GameObject) :
    KeywordAbility.afflictCount (Game.keywordCounterAbilities o) = 0 := by
  rw [KeywordAbility.afflictCount_eq_afflictValues_size,
    keywordCounterAbilities_afflictValues_empty]
  rfl

/-! ### 4. CR 702.130a–b / CR 101.2 / CR 113.2c / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 702.178b / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / 702.130a / 702.178b: `keywordFunctionsInZone` classifies `Afflict N` as
battlefield-only (so `Max speed —` off-battlefield self-grants never grant Afflict outside the
battlefield). -/
theorem keywordFunctionsInZone_afflict (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .afflict n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.130a: `expandedKeywordTriggers` expands a single `Afflict N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_afflict_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .afflict n] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities := rfl

/-- CR 702.130b: `expandedKeywordTriggers` preserves multiplicity for multiple `Afflict`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_afflict_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .afflict n, .counted .afflict m] =
      (KeywordAbility.expand (.counted .afflict n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .afflict m)).triggeredAbilities := rfl

private def expandKwTrigStepAf (acc : Array TriggeredAbility) (k : KeywordAbility) :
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

private theorem expandedKeywordTriggers_eq_foldl_af (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepAf #[] := rfl

private theorem expandKwTrigStepAf_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepAf (a ++ b) k = a ++ expandKwTrigStepAf b k := by
  unfold expandKwTrigStepAf
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_af (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepAf acc = acc ++ xs.foldl expandKwTrigStepAf #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepAf #[] k)]
    have hstep : expandKwTrigStepAf acc k = acc ++ expandKwTrigStepAf #[] k := by
      simpa using expandKwTrigStepAf_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_af (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_af, expandedKeywordTriggers_eq_foldl_af,
    expandedKeywordTriggers_eq_foldl_af, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_af b.toList _

/-- CR 702.130a–b: Pushing `.counted .afflict n` onto `ks` appends `afflictTrigger n` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_afflict (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .afflict n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.afflictTrigger n) := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_af,
    expandedKeywordTriggers_afflict_singleton]
  simp [KeywordAbility.expand, KeywordAbility.afflictTrigger]

/-- CR 702.130b: `expandedKeywordTriggers` on `k` identical instances of `Afflict n` produces
`k` copies of `afflictTrigger n`. -/
theorem expandedKeywordTriggers_afflict_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .afflict n)) =
      Array.replicate k (KeywordAbility.afflictTrigger n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_afflict, ih, Array.replicate_succ]

/-- CR 702.130a–b: `expandedKeywordTriggers` on any array of Afflict instances
`ns.map (.counted .afflict)` produces exactly `ns.map afflictTrigger` (preserving order,
multiplicity, mixed values, and `Afflict 0`). -/
theorem expandedKeywordTriggers_afflict_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .afflict)) =
      ns.map KeywordAbility.afflictTrigger := by
  suffices ∀ (xs : List Nat),
      expandedKeywordTriggers (xs.toArray.map (KeywordAbility.counted .afflict)) =
        xs.toArray.map KeywordAbility.afflictTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil => simp [expandedKeywordTriggers]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandedKeywordTriggers_append_af, ih, Array.map_append]
    congr 1
    simp [expandedKeywordTriggers, KeywordAbility.expand, KeywordAbility.afflictTrigger]

private theorem expand_nonAfflict_afflictTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .afflict n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.afflictTriggerVal? =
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
    | afflict => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

private theorem expandKwTrigStepAf_empty_nonAfflict (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .afflict n) :
    (expandKwTrigStepAf #[] k).filterMap KeywordAbility.afflictTriggerVal? = #[] := by
  have h : expandKwTrigStepAf #[] k = #[] ∨
      expandKwTrigStepAf #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStepAf
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonAfflict_afflictTriggerVal?_empty k hnon

/-- CR 702.130a–b: Across ANY keyword array `ks` (containing Afflict alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `afflictTriggerVal?` recovers the exact
`KeywordAbility.afflictValues ks` array in order and multiplicity. -/
theorem expandedKeywordTriggers_filterMap_afflictTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.afflictTriggerVal? =
      KeywordAbility.afflictValues ks := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filterMap KeywordAbility.afflictTriggerVal? =
        KeywordAbility.afflictValues xs.toArray by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_af, afflictValues_append]
    have hfmApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filterMap KeywordAbility.afflictTriggerVal? =
          u.filterMap KeywordAbility.afflictTriggerVal? ++
            v.filterMap KeywordAbility.afflictTriggerVal? := fun u v => by
      apply Array.ext'
      simp
    rw [hfmApp, ih]
    congr 1
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStepAf #[] k := by
      rw [expandedKeywordTriggers_eq_foldl_af]
      rfl
    rw [hsingle]
    by_cases haf : ∃ n, k = .counted .afflict n
    · rcases haf with ⟨n, rfl⟩
      have h1 : expandKwTrigStepAf #[] (.counted .afflict n) =
          #[KeywordAbility.afflictTrigger n] := rfl
      rw [h1]
      apply Array.ext'
      simp [KeywordAbility.afflictTriggerVal?_afflictTrigger, KeywordAbility.afflictValues]
    · have hnon : ∀ n, k ≠ .counted .afflict n := fun n heq => haf ⟨n, heq⟩
      have hv : KeywordAbility.afflictValues #[k] = #[] := by
        have h := afflictValues_push #[] k
        cases k with
        | counted ck n =>
          cases ck with
          | afflict => exact absurd rfl (hnon n)
          | _ => exact h
        | _ => exact h
      rw [hv]
      exact expandKwTrigStepAf_empty_nonAfflict k hnon

/-- CR 702.130a: If `KeywordAbility.counted .afflict n ∈ ks`, then
`afflictTrigger n ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_afflict_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .afflict n ∈ ks) :
    KeywordAbility.afflictTrigger n ∈ expandedKeywordTriggers ks := by
  have hval : n ∈ KeywordAbility.afflictValues ks := by
    rw [← Array.mem_toList_iff, afflictValues_eq_toList_filterMap]
    exact List.mem_filterMap.mpr ⟨.counted .afflict n, Array.mem_toList_iff.mpr hmem, rfl⟩
  rw [← expandedKeywordTriggers_filterMap_afflictTriggerVal?, ← Array.mem_toList_iff,
    Array.toList_filterMap] at hval
  rcases List.mem_filterMap.mp hval with ⟨tr, htr, htv⟩
  rw [(KeywordAbility.afflictTriggerVal?_eq_some_iff tr n).mp htv] at htr
  exact Array.mem_toList_iff.mp htr

/-- `resolveProtectionKeywords` preserves the exact `afflictValues` of `ks` (only resolving
source-bound `.protection` and `.hexproof` variants). -/
theorem resolveProtectionKeywords_afflictValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.afflictValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.afflictValues ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.afflictValues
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
        KeywordAbility.afflictValues acc ++ (xs.filterMap afflictVal?).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.afflictValues #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← afflictValues_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.afflictValues
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.afflictValues a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [afflictValues_push]
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [afflictValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [afflictValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [afflictValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [afflictValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [afflictValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [afflictValues_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [afflictValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [afflictValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [afflictValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [afflictValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [afflictValues_push]; rfl)
    · cases k with
      | counted ck n =>
        cases ck with
        | afflict =>
          rw [afflictValues_push]
          apply Array.ext'
          simp [afflictVal?]
        | _ =>
          rw [afflictValues_push]
          rfl
      | _ =>
        rw [afflictValues_push]
        rfl

/-- `resolveProtectionKeywords` preserves `KeywordAbility.afflictCount`. -/
theorem resolveProtectionKeywords_afflictCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.afflictCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.afflictCount ks := by
  rw [KeywordAbility.afflictCount_eq_afflictValues_size,
    KeywordAbility.afflictCount_eq_afflictValues_size,
    resolveProtectionKeywords_afflictValues src ks dropUnchosen cmdId?]

/-- `resolveProtectionKeywords` preserves `KeywordAbility.hasAfflict`. -/
theorem resolveProtectionKeywords_hasAfflict (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasAfflict (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasAfflict ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.afflictCount_pos_iff, ← KeywordAbility.afflictCount_pos_iff,
    resolveProtectionKeywords_afflictCount src ks dropUnchosen cmdId?]

/-- CR 113.7a / 702.130a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`afflictValues` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_afflictValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.afflictValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.afflictValues o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_afflictValues o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.130a: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Afflict (face-down masking hides printed Afflict and no keyword counter grants it). -/
theorem baseKeywordsWithCounters_faceDown_afflictValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.afflictValues (g.baseKeywordsWithCounters o) = #[] := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_afflictValues_empty o

/-- CR 708.2a / 122.1b / 702.130a: A face-down non-LKI object's `baseKeywordsWithCounters` has
`hasAfflict = false` and `afflictCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_no_afflict (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasAfflict (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.afflictCount (g.baseKeywordsWithCounters o) = 0 := by
  have hempty := baseKeywordsWithCounters_faceDown_afflictValues_empty g o hlki hfd
  have hcnt : KeywordAbility.afflictCount (g.baseKeywordsWithCounters o) = 0 := by
    rw [KeywordAbility.afflictCount_eq_afflictValues_size, hempty]; rfl
  refine ⟨?_, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.afflictCount_pos_iff _).mpr h
  omega

/-- CR 613.1a,c / 122.1b / 702.130a–b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `afflictValues` of its Layer-1 base card `(g.baseCard o).keywords`
(invariant under Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_afflictValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.afflictValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.afflictValues (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.afflictValues_merge, resolveProtectionKeywords_afflictValues,
    keywordCounterAbilities_afflictValues_empty, Array.append_empty]
  split
  · rfl
  · exact KeywordAbility.afflictValues_applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords

/-- CR 613.1a,c / 122.1b / 702.130b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves `afflictCount` and `hasAfflict` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_afflictCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.afflictCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.afflictCount (g.baseCard o).keywords ∧
    KeywordAbility.hasAfflict (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasAfflict (g.baseCard o).keywords := by
  have hvals := baseKeywordsWithCounters_faceUp_afflictValues g o hlki hfd
  have hcnt : KeywordAbility.afflictCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.afflictCount (g.baseCard o).keywords := by
    rw [KeywordAbility.afflictCount_eq_afflictValues_size,
      KeywordAbility.afflictCount_eq_afflictValues_size, hvals]
  refine ⟨hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.afflictCount_pos_iff, ← KeywordAbility.afflictCount_pos_iff, hcnt]

/-- CR 113.7a / 702.130a–b: On an LKI snapshot, `Game.afflictValues` evaluates directly to
`KeywordAbility.afflictValues o.printed.keywords`. -/
theorem afflictValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.afflictValues o = KeywordAbility.afflictValues o.printed.keywords := by
  unfold afflictValues currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_afflictValues o o.printed.keywords false

/-- CR 113.7a / 702.130a–b: On an LKI snapshot, `Game.hasAfflict` and `Game.afflictCount`
evaluate directly to `o.printed.keywords`. -/
theorem hasAfflict_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasAfflict o = KeywordAbility.hasAfflict o.printed.keywords ∧
    g.afflictCount o = KeywordAbility.afflictCount o.printed.keywords := by
  have hcnt : g.afflictCount o = KeywordAbility.afflictCount o.printed.keywords := by
    unfold afflictCount
    rw [KeywordAbility.afflictCount_eq_afflictValues_size,
      KeywordAbility.afflictCount_eq_afflictValues_size]
    exact congrArg Array.size (afflictValues_lkiSnapshot g o hlki)
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasAfflict
  rw [← KeywordAbility.afflictCount_pos_iff, ← KeywordAbility.afflictCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 113.7a / 702.130a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `afflictValues`. -/
theorem afflictValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.afflictValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.afflictValues eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  rw [afflictValues_lkiSnapshot g _ hlki]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hpush : ∀ ks, KeywordAbility.afflictValues
      (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
       then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.afflictValues ks := fun ks => by
    split
    · rw [afflictValues_push]
    · rfl
  split
  · have hch : KeywordAbility.afflictValues #[Keyword.changeling] = #[] := rfl
    rw [hpush, KeywordAbility.afflictValues_merge, hch, Array.append_empty]
  · exact hpush eo.keywords

/-- CR 113.7a / 702.130a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `hasAfflict` and `afflictCount`. -/
theorem hasAfflict_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasAfflict (lkiEventObjectAsGameObject eo) = KeywordAbility.hasAfflict eo.keywords ∧
    g.afflictCount (lkiEventObjectAsGameObject eo) = KeywordAbility.afflictCount eo.keywords := by
  have hvals := afflictValues_lkiEventObjectAsGameObject g eo
  have hcnt : g.afflictCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.afflictCount eo.keywords := by
    unfold afflictCount
    rw [KeywordAbility.afflictCount_eq_afflictValues_size,
      KeywordAbility.afflictCount_eq_afflictValues_size]
    exact congrArg Array.size hvals
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasAfflict
  rw [← KeywordAbility.afflictCount_pos_iff, ← KeywordAbility.afflictCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed Afflict (`afflictValues = #[]`,
`hasAfflict = false`, `afflictCount = 0`) and `retainsBase = false`. -/
theorem mkLayer6InitState_masked_no_afflict (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.afflictValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasAfflict
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.afflictCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  simp [mkLayer6InitState, KeywordAbility.afflictValues, KeywordAbility.hasAfflict,
    KeywordAbility.afflictCount]

/-- CR 613.1a,c,f / 702.130a–b: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `afflictValues`, `afflictCount`, and `hasAfflict` of `bc.keywords`
whenever tracking keywords (invariant under Layer-3 text changes). -/
theorem mkLayer6InitState_faceUp_afflict (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.afflictValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afflictValues bc.keywords ∧
    KeywordAbility.afflictCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afflictCount bc.keywords ∧
    KeywordAbility.hasAfflict
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasAfflict bc.keywords := by
  have hvals : KeywordAbility.afflictValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afflictValues bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_afflictValues]
    split
    · rfl
    · exact KeywordAbility.afflictValues_applyTextChanges oTcs bc.keywords
  have hcnt : KeywordAbility.afflictCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.afflictCount bc.keywords := by
    rw [KeywordAbility.afflictCount_eq_afflictValues_size,
      KeywordAbility.afflictCount_eq_afflictValues_size, hvals]
  refine ⟨hvals, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.afflictCount_pos_iff, ← KeywordAbility.afflictCount_pos_iff, hcnt]

/-- CR 613.1f / 702.130a: `"loses all abilities"` (`AbilityRemoval.all`) strips all Afflict
instances, all triggers, and `retainsBase`. -/
theorem applyLayer6Removal_all_no_afflict (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.afflictValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasAfflict (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.afflictCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  simp [applyLayer6Removal, KeywordAbility.afflictValues, KeywordAbility.hasAfflict,
    KeywordAbility.afflictCount]

private theorem afflictVal?_eq_some_iff (k : KeywordAbility) (n : Nat) :
    afflictVal? k = some n ↔ k = .counted .afflict n := by
  cases k with
  | counted ck m =>
    cases ck with
    | afflict =>
      simp only [afflictVal?, Option.some.injEq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .afflict) h,
        fun h => (KeywordAbility.counted.inj h).2⟩
    | _ => exact ⟨fun h => by simp [afflictVal?] at h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => by simp [afflictVal?] at h, fun h => nomatch h⟩

private theorem filter_afflictValues_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.afflictValues (ks.filter p) =
      (KeywordAbility.afflictValues ks).filter (fun n => p (.counted .afflict n)) := by
  apply Array.ext'
  rw [afflictValues_eq_toList_filterMap, Array.toList_filter, Array.toList_filter,
    afflictValues_eq_toList_filterMap]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hav : afflictVal? k with
    | none =>
      cases hp : p k <;> simp [hav, ih]
    | some n =>
      have hk : k = .counted .afflict n := (afflictVal?_eq_some_iff k n).mp hav
      subst hk
      cases hp : p (.counted .afflict n) <;> simp [hav, hp, ih]

/-- CR 613.1f / 702.130a: `"loses indestructible"` leaves Afflict completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_afflict (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.afflictValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.afflictValues st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [filter_afflictValues_eq]
    have htrue : (fun n : Nat => (KeywordAbility.counted .afflict n != Keyword.indestructible)) =
        (fun _ => true) := by
      funext _; rfl
    rw [htrue]
    simp
  · rfl

private theorem afflict_beq_keyword_iff (n : Nat) (k : KeywordAbility) :
    (KeywordAbility.counted .afflict n == k) = true ↔ k = .counted .afflict n := by
  cases k with
  | counted ck m =>
    cases ck with
    | afflict =>
      change (true && (n == m)) = true ↔
        KeywordAbility.counted .afflict m = .counted .afflict n
      rw [Bool.true_and, beq_iff_eq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .afflict) h.symm,
        fun h => (KeywordAbility.counted.inj h).2.symm⟩
    | _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_afflict_iff (ks : Array KeywordAbility) (n : Nat) :
    ks.contains (.counted .afflict n) = true ↔ KeywordAbility.counted .afflict n ∈ ks := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    rw [(afflict_beq_keyword_iff n k).mp hbeq] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨.counted .afflict n, Array.mem_toList_iff.mpr hmem,
      (afflict_beq_keyword_iff n (.counted .afflict n)).mpr rfl⟩

/-- CR 613.1f / 702.130a–b: `"loses [keywords]"` (with `trackKw = true`) removes exactly those
`Afflict n` instances whose `.counted .afflict n` appears in `ks`, preserving all other
`Afflict m` instances (`m ≠ n`) intact. -/
theorem applyLayer6Removal_loseKeywords_afflictValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.afflictValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.afflictValues st.kw).filter
        (fun n => !ks.contains (.counted .afflict n)) := by
  unfold applyLayer6Removal
  simp only [↓reduceIte]
  rw [filter_afflictValues_eq]
  congr 1
  funext n
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true, array_contains_afflict_iff]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    have heq : r = .counted .afflict n := by
      cases r with
      | counted ck m =>
        change ((ck == CountedKeyword.afflict) && (m == n)) = true at hmatch
        rw [Bool.and_eq_true, countedKeyword_beq_afflict_iff, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        rfl
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    subst heq
    exact Array.mem_toList_iff.mp hr
  · intro hmem
    refine ⟨.counted .afflict n, Array.mem_toList_iff.mpr hmem, ?_⟩
    change ((CountedKeyword.afflict == CountedKeyword.afflict) && (n == n)) = true
    rw [Bool.and_eq_true, countedKeyword_beq_afflict_iff, beq_iff_eq]
    exact ⟨rfl, rfl⟩

/-- CR 613.1f / 702.130a: `"loses [keywords]"` leaves Afflict completely untouched whenever `ks`
contains no Afflict keyword. -/
theorem applyLayer6Removal_loseKeywords_preserves_afflict (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasAfflict ks = false) :
    KeywordAbility.afflictValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.afflictValues st.kw := by
  cases trackKw with
  | false => rfl
  | true =>
    rw [applyLayer6Removal_loseKeywords_afflictValues]
    have hkeep : ∀ n, (!ks.contains (.counted .afflict n)) = true := fun n => by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hmem
      have hhas : KeywordAbility.hasAfflict ks = true :=
        (KeywordAbility.hasAfflict_iff_exists_mem ks).mpr
          ⟨n, (array_contains_afflict_iff ks n).mp hmem⟩
      rw [hhas] at hno
      exact Bool.noConfusion hno
    have hfn : (fun n => !ks.contains (.counted .afflict n)) = (fun _ => true) := funext hkeep
    rw [hfn]
    simp

/-- CR 613.1f / 702.130b: Layer-6 ability removals never increase the count of Afflict instances. -/
theorem applyLayer6Removal_afflictCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.afflictCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.afflictCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.afflictCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_afflictCount_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_afflictCount_le st.kw _
    · exact Nat.le_refl _

/-- CR 613.1f / 702.130a: Any Layer-6 entry whose `addKw` contains Afflict grants Afflict to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasAfflict_of_addAfflict (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasAfflict e.addKw = true) :
    KeywordAbility.hasAfflict (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasAfflict_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.130b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` appends `e.addKw`'s `afflictValues` cumulatively onto `cur.kw` and adds
their `afflictCount`s. -/
theorem applyLayer6Entry_afflict_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.afflictValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.afflictValues cur.kw ++ KeywordAbility.afflictValues e.addKw ∧
    KeywordAbility.afflictCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.afflictCount cur.kw + KeywordAbility.afflictCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.afflictValues_merge cur.kw e.addKw,
      KeywordAbility.afflictCount_merge cur.kw e.addKw⟩

/-- CR 101.2 / 613.1f / 702.130b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases the count of Afflict instances. -/
theorem finalizeLayer6State_afflictCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.afflictCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.afflictCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.afflictCount st'.kw ≤ KeywordAbility.afflictCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_afflictCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 101.2 / 613.1f / 702.130a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Afflict instance `n` in `st.kw` as an `afflictTrigger n` in the finalized `triggers`
array (with exact multiplicity from `expandedKeywordTriggers`), while stripping any `Afflict n`
forbidden by `cantHaveKeywords`. -/
theorem finalizeLayer6State_full_afflict_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .afflict n ∈ fin.kw →
      KeywordAbility.afflictTrigger n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.afflictTrigger n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_afflict_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.130a–b / 613.1f: In `.full` mode, the number of `afflictTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.afflictCount fin.kw` (one separate
`afflictTrigger n` per finalized `Afflict n` instance). -/
theorem finalizeLayer6State_full_afflictTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.afflictCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.afflictTriggerVal?).size := by
  intro fin
  change KeywordAbility.afflictCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filterMap
      KeywordAbility.afflictTriggerVal?).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfmApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filterMap KeywordAbility.afflictTriggerVal?).size =
        (u.filterMap KeywordAbility.afflictTriggerVal?).size +
          (v.filterMap KeywordAbility.afflictTriggerVal?).size := fun u v => by
    have h : (u ++ v).filterMap KeywordAbility.afflictTriggerVal? =
        u.filterMap KeywordAbility.afflictTriggerVal? ++
          v.filterMap KeywordAbility.afflictTriggerVal? := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfmApp]
  rw [expandedKeywordTriggers_filterMap_afflictTriggerVal?,
    ← KeywordAbility.afflictCount_eq_afflictValues_size]
  omega

/-- CR 613.1f / 702.130a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasAfflict`. -/
theorem evalLayer6Fast_hasAfflict_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAfflict (g.evalLayer6Fast o).kw =
      KeywordAbility.hasAfflict (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasAfflict (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.130a–b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.afflictValues`. -/
theorem evalLayer6Fast_afflictValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictValues (g.evalLayer6Fast o).kw =
      KeywordAbility.afflictValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.afflictValues (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.130b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.afflictCount`. -/
theorem evalLayer6Fast_afflictCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictCount (g.evalLayer6Fast o).kw =
      KeywordAbility.afflictCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.afflictCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.130a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Afflict triggers). -/
theorem triggeredAbilities_eq_evalLayer6_afflict (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.130a: `Game.snapshot g o` records the exact Layer-6 Afflict presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasAfflict_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasAfflict (g.snapshot o).keywords =
      KeywordAbility.hasAfflict (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.130a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Afflict presence. -/
theorem snapshot_hasAfflict_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasAfflict (g.snapshot o).keywords =
      KeywordAbility.hasAfflict (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasAfflict_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.130a–b: `Game.snapshot g o` records the exact Layer-6 Afflict values
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_afflictValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.afflictValues (g.snapshot o).keywords =
      KeywordAbility.afflictValues (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.130a–b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Afflict values. -/
theorem snapshot_afflictValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictValues (g.snapshot o).keywords =
      KeywordAbility.afflictValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_afflictValues_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.130b: `Game.snapshot g o` records the exact Layer-6 Afflict
multiplicity of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_afflictCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.afflictCount (g.snapshot o).keywords =
      KeywordAbility.afflictCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.130b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Afflict multiplicity. -/
theorem snapshot_afflictCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.afflictCount (g.snapshot o).keywords =
      KeywordAbility.afflictCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_afflictCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.130a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_afflict (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
