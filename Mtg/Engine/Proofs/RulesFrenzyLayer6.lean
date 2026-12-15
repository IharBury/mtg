import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.68 Frenzy AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesFrenzyLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.68 (Frenzy)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.68a** (AST, `CountedKeyword.frenzy` / `ParamKeywordTag.counted .frenzy` canonical
  Oracle name and parsing, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasFrenzy`, exact `KeywordAbility.expand (.counted .frenzy n)` producing the
  sole `"Whenever this creature attacks and isn't blocked, it gets +N/+0 until end of turn"`
  triggered ability `frenzyTrigger n` with zero static/activated/special-action/additional-cost/
  alternative-cost/spell-instruction expansions, `usesLookBack = false` and
  `isAttackTrigger = false` per CR 508.3f / 509.3g / 603.10, `activeZones = #[.battlefield]`
  per CR 113.6, `interveningIf? = none` per CR 603.4, `effect.targets = .none` per CR 115.10a,
  Layer-3 text-change invariance across `KeywordAbility.counted .frenzy n`, `frenzyTrigger n`,
  `frenzyValues`, `frenzyCount`, and `hasFrenzy`, and `EventObject` LKI consistency)
- **CR 702.68b** (cumulative multiplicity of multiple frenzy instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` preserving every identical and distinct
  `.counted .frenzy n` instance additively rather than deduplicating, `KeywordAbility.expandAll`
  and `expandedKeywordTriggers` emitting one `frenzyTrigger n` per `.counted .frenzy n`
  instance—including `Frenzy 0` and mixed keyword arrays—with an exact bijection between
  `frenzyValues ks` and `frenzyTriggerVal?`-extracted triggers in `expandedKeywordTriggers ks`)
- **CR 122.1b** (absence of frenzy keyword counters: `CounterKind.grantedKeyword?_ne_frenzy`,
  `keywordCounterAbilities_frenzyValues_empty`, `keywordCounterAbilities_hasFrenzy_false`, and
  `keywordCounterAbilities_frenzyCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down masking and face-up multiplicity preservation, `applyLayer6Removal` across `.all`,
  `.loseIndestructible`, and selective `.loseKeywords` filtering by exact `Frenzy N`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode trigger expansion, `evalLayer6Fast` vs. `evalLayer6` agreement
  on both keywords and triggers, and `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesFrenzy`, which adds CR 702.68a–b trigger-pattern
matching (`BatchEventMask`, `patternCouldMatchMask`, `matchCombatPattern`, `matchAtomicPattern`),
non-attack-trigger exclusion, trigger conditions, and CR 603.2d trigger doubling
(`triggerConditionHolds`, `extraTriggerCopies`, `enqueueWaitingTriggers`), Declare Blockers
`remainedUnblocked` emission (CR 509.1h / 509.3g), trigger-resolution effect
installation (`execInstallEffect`, `pumpPermanent`, CR 113.7a / 400.7 / 611.2c / 702.26b),
Layer 7c `+N/+0` power-only P/T evaluation and Layer 7d P/T-switch interaction (`pumpOf`,
`snapshotPT`, CR 613.4c–d), and CR 514.2 cleanup expiry.
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Frenzy n` keyword ability (CR 702.68a). -/
def frenzy (n : Nat) : KeywordAbility := .counted .frenzy n

end Keyword

namespace KeywordAbility

/-- The CR 702.68a triggered ability expanded from `Frenzy n`:
`"Whenever this creature attacks and isn't blocked, it gets +N/+0 until end of turn."` -/
def frenzyTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .attackersUnblocked (.sameAs .this) .any
    effect := { body := Instruction.pumpFixed .this (Int.ofNat n) 0 } }

/-- True when `ks` contains any `Frenzy N` keyword ability (CR 702.68a). -/
def hasFrenzy (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted .frenzy _ => true | _ => false

/-- Individual frenzy values `n` for each `.counted .frenzy n` instance in `ks`, preserving
order and multiplicity (CR 702.68a–b). -/
def frenzyValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .frenzy n => some n | _ => none

/-- Total number of `Frenzy N` instances in `ks` (CR 702.68b: each triggers separately). -/
def frenzyCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .counted .frenzy _ => acc + 1 | _ => acc) 0

/-- Extract `n` when `tr` is the exact CR 702.68a Frenzy trigger `frenzyTrigger n`. -/
def frenzyTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever, .attackersUnblocked (.sameAs .this) .any, .perOccurrence, none,
    [.battlefield], .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn .this
      (.modifyPT (.const (Int.ofNat n)) (.const 0))) => some n
  | _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Frenzy N` keyword ability in Layer 6 (CR 702.68a). -/
def hasFrenzy (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasFrenzy (g.currentKeywords o)

/-- Individual frenzy values for each `.counted .frenzy n` instance currently on `o` in Layer 6,
preserving order and multiplicity (CR 702.68a–b). -/
def frenzyValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.frenzyValues (g.currentKeywords o)

/-- Number of `Frenzy N` instances currently on `o` in Layer 6 (CR 702.68b). -/
def frenzyCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.frenzyCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `KeywordAbility.counted .frenzy` -/

private def isFrenzyKw : KeywordAbility → Bool
  | .counted .frenzy _ => true
  | _ => false

private def frenzyVal? : KeywordAbility → Option Nat
  | .counted .frenzy n => some n
  | _ => none

private theorem countedKeyword_beq_frenzy_iff (ck : CountedKeyword) :
    (ck == CountedKeyword.frenzy) = true ↔ ck = .frenzy := by
  cases ck <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem paramKeywordTag_beq_counted_frenzy_iff (pt : ParamKeywordTag) :
    (pt == ParamKeywordTag.counted .frenzy) = true ↔ pt = .counted .frenzy := by
  cases pt with
  | counted ck =>
    change (ck == CountedKeyword.frenzy) = true ↔ ParamKeywordTag.counted ck = .counted .frenzy
    rw [countedKeyword_beq_frenzy_iff]
    exact ⟨fun h => congrArg ParamKeywordTag.counted h, fun h => ParamKeywordTag.counted.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem hasFrenzy_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasFrenzy ks = ks.toList.any isFrenzyKw := by
  unfold KeywordAbility.hasFrenzy
  rw [← Array.any_toList]
  rfl

private theorem list_frenzyCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .counted .frenzy _ => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap frenzyVal?).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | counted ck n =>
      cases ck with
      | frenzy =>
        rw [ih (init + 1)]
        simp [frenzyVal?]
        omega
      | _ =>
        rw [ih init]
        rfl
    | _ =>
      rw [ih init]
      rfl

private theorem frenzyCount_eq_filterMap_length (arr : Array KeywordAbility) :
    KeywordAbility.frenzyCount arr = (arr.toList.filterMap frenzyVal?).length := by
  unfold KeywordAbility.frenzyCount
  rw [← Array.foldl_toList, list_frenzyCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem frenzyValues_eq_toList_filterMap (ks : Array KeywordAbility) :
    (KeywordAbility.frenzyValues ks).toList = ks.toList.filterMap frenzyVal? := by
  unfold KeywordAbility.frenzyValues
  rw [Array.toList_filterMap]
  rfl

private theorem frenzyValues_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.frenzyValues (ks.push k) =
      match k with
      | .counted .frenzy n => (KeywordAbility.frenzyValues ks).push n
      | _ => KeywordAbility.frenzyValues ks := by
  apply Array.ext'
  rw [frenzyValues_eq_toList_filterMap, Array.toList_push, List.filterMap_append]
  cases k with
  | counted ck n =>
    cases ck with
    | frenzy => simp [frenzyVal?, frenzyValues_eq_toList_filterMap]
    | _ => simp [frenzyVal?, frenzyValues_eq_toList_filterMap]
  | _ =>
    simp [frenzyVal?, frenzyValues_eq_toList_filterMap]

private theorem frenzyValues_append (a b : Array KeywordAbility) :
    KeywordAbility.frenzyValues (a ++ b) =
      KeywordAbility.frenzyValues a ++ KeywordAbility.frenzyValues b := by
  apply Array.ext'
  rw [frenzyValues_eq_toList_filterMap, Array.toList_append, Array.toList_append,
    List.filterMap_append, frenzyValues_eq_toList_filterMap, frenzyValues_eq_toList_filterMap]

private theorem list_filterMap_frenzyVal_length_filter_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    ((xs.filter p).filterMap frenzyVal?).length ≤ (xs.filterMap frenzyVal?).length := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hval : frenzyVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega
    | true =>
      simp only [↓reduceIte]
      cases hval : frenzyVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega

private theorem array_filter_frenzyCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.frenzyCount (ks.filter p) ≤ KeywordAbility.frenzyCount ks := by
  rw [frenzyCount_eq_filterMap_length, frenzyCount_eq_filterMap_length, Array.toList_filter]
  exact list_filterMap_frenzyVal_length_filter_le ks.toList p

/-! ### 1. CR 702.68a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.68a: Canonical Oracle text name of `CountedKeyword.frenzy`. -/
theorem frenzy_oracleName : CountedKeyword.frenzy.oracleName = "frenzy" := rfl

/-- CR 702.68a: `CountedKeyword.frenzy` belongs to `CountedKeyword.all`. -/
theorem frenzy_mem_all : CountedKeyword.frenzy ∈ CountedKeyword.all := by
  simp [CountedKeyword.all]

/-- CR 702.68a: `CountedKeyword.ofOracle?` parses `"frenzy"` to `some .frenzy`. -/
theorem frenzy_ofOracle? : CountedKeyword.ofOracle? "frenzy" = some .frenzy := rfl

/-- CR 702.68b: Multiple instances of frenzy are cumulative (`CountedKeyword.isCumulative = true`). -/
theorem frenzy_isCumulative : CountedKeyword.frenzy.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.68a: Canonical Oracle text name of `ParamKeywordTag.counted .frenzy`. -/
theorem counted_frenzy_oracleName :
    (ParamKeywordTag.counted .frenzy).oracleName = "frenzy" := rfl

/-- CR 702.68a: `ParamKeywordTag.ofOracle?` parses `"frenzy"` to `some (.counted .frenzy)`. -/
theorem counted_frenzy_ofOracle? :
    ParamKeywordTag.ofOracle? "frenzy" = some (.counted .frenzy) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "frenzy".trimAscii.copy = "frenzy" :=
    trimAscii_copy_eq_self_of_no_ws "frenzy" (by decide)
  have hlow : "frenzy".map Char.toLower = "frenzy" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.68a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Frenzy"` to
`some (.counted .frenzy)`. -/
theorem counted_frenzy_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Frenzy" = some (.counted .frenzy) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Frenzy".trimAscii.copy = "Frenzy" :=
    trimAscii_copy_eq_self_of_no_ws "Frenzy" (by decide)
  have hlow : "Frenzy".map Char.toLower = "frenzy" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.68a: Layer-3 text-changing effects leave `CountedKeyword.frenzy`
unchanged. -/
theorem applyTextChanges_countedKeyword_frenzy (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.frenzy = CountedKeyword.frenzy := rfl

/-- CR 612.2 / 613.1c / 702.68a: Layer-3 text-changing effects leave `KeywordAbility.counted .frenzy n`
completely unchanged. -/
theorem applyTextChanges_frenzy (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .frenzy n) =
      KeywordAbility.counted .frenzy n := by
  change (if tcs.isEmpty then KeywordAbility.counted .frenzy n
          else KeywordAbility.counted .frenzy n) = KeywordAbility.counted .frenzy n
  split <;> rfl

private theorem applyTextChanges_keywordAbility_frenzyVal? (tcs : Array TextChange)
    (k : KeywordAbility) :
    frenzyVal? (HasTextChange.applyTextChanges tcs k) = frenzyVal? k := by
  by_cases hemp : tcs.isEmpty = true
  · change frenzyVal? (if tcs.isEmpty then k else _) = frenzyVal? k
    simp [hemp]
  · cases k with
    | counted ck n =>
      cases ck with
      | frenzy => rw [applyTextChanges_frenzy]
      | _ =>
        change frenzyVal? (if tcs.isEmpty then _ else KeywordAbility.counted _ _) = none
        simp [hemp, frenzyVal?]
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
      change frenzyVal? (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- CR 612.2 / 613.1c / 702.68a: Empty Layer-3 text changes leave `KeywordAbility.frenzyTrigger n`
unchanged. -/
theorem applyTextChanges_empty_frenzyTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.frenzyTrigger n) =
      KeywordAbility.frenzyTrigger n := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.68b: Multiple instances of frenzy on the same creature trigger separately. -/
theorem frenzy_isCumulative (n : Nat) :
    (KeywordAbility.counted .frenzy n).isCumulative = true := rfl

/-- CR 702.68a: Keyword-tag matching for `Frenzy N` (`"with frenzy"` / `"without frenzy"`). -/
theorem matchesTag_frenzy (n : Nat) :
    (KeywordAbility.counted .frenzy n).matchesTag (.param (.counted .frenzy)) = true := rfl

/-- CR 702.68a: `Frenzy N` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_frenzy_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .frenzy n).matchesTag (.simple sk) = false := rfl

/-- CR 702.68a: `Frenzy N` matches a parameterized tag `.param pt` iff `pt = .counted .frenzy`. -/
theorem matchesTag_frenzy_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .frenzy n).matchesTag (.param pt) = true ↔ pt = .counted .frenzy := by
  cases pt with
  | counted ck =>
    change (CountedKeyword.frenzy == ck) = true ↔ ParamKeywordTag.counted ck = .counted .frenzy
    cases ck <;>
      first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.68a: A `KeywordAbility` matches `.param (.counted .frenzy)` iff it is `.counted .frenzy n`
for some `n : Nat`. -/
theorem matchesTag_eq_param_frenzy_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .frenzy)) = true ↔ ∃ n, kw = .counted .frenzy n := by
  cases kw with
  | counted ck n =>
    change (ck == CountedKeyword.frenzy) = true ↔ ∃ m, KeywordAbility.counted ck n = .counted .frenzy m
    rw [countedKeyword_beq_frenzy_iff]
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

/-- CR 702.68a: `KeywordAbility.hasTag ks (.param (.counted .frenzy))` agrees identically with
`KeywordAbility.hasFrenzy ks`. -/
theorem hasTag_frenzy_eq_hasFrenzy (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .frenzy)) = KeywordAbility.hasFrenzy ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag
  rw [hasFrenzy_eq_any_list, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hmt⟩
    rcases (matchesTag_eq_param_frenzy_iff k).mp hmt with ⟨n, rfl⟩
    exact ⟨.counted .frenzy n, hk, rfl⟩
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | frenzy => exact ⟨.counted .frenzy n, hk, rfl⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his

/-- CR 702.68a: `Frenzy N` expands purely to its `"attacks and isn't blocked"` `+N/+0`
until-end-of-turn triggered ability (`frenzyTrigger n`), with no static, activated,
special-action, additional-cost, alternative-cost, or spell-instruction components. -/
theorem expand_frenzy_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities = #[frenzyTrigger n] ∧
    (KeywordAbility.expand (.counted .frenzy n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .frenzy n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.68a / 508.3f / 509.3g / 603.10: Frenzy's `"attacks and isn't blocked"` trigger pattern
is neither a look-back trigger nor an attack trigger. -/
theorem expand_frenzy_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  simp [KeywordAbility.expand, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.68a / 113.6 / 115.10a / 508.3f / 509.3g / 603.4 / 611.2 / 613.4c / 514.2:
Structural contract of `frenzyTrigger n`: a battlefield-only, non-targeting, non-mana,
unconditional (`interveningIf? = none`), unlimited, `.perOccurrence` `"Whenever"` triggered
ability with pattern `.attackersUnblocked (.sameAs .this) .any` whose body installs
`+N/+0` until end of turn on `.this`. -/
theorem frenzyTrigger_fields (n : Nat) :
    (frenzyTrigger n).word = .whenever ∧
    (frenzyTrigger n).pattern = .attackersUnblocked (.sameAs .this) .any ∧
    (frenzyTrigger n).grouping = .perOccurrence ∧
    (frenzyTrigger n).interveningIf? = none ∧
    (frenzyTrigger n).activeZones = #[.battlefield] ∧
    (frenzyTrigger n).limit = .unlimited ∧
    (frenzyTrigger n).effect.targets = .none ∧
    (frenzyTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (.const (Int.ofNat n)) (.const 0))) ∧
    (frenzyTrigger n).onceEachTurn = false ∧
    (frenzyTrigger n).onceEver = false ∧
    (frenzyTrigger n).optionalOnceEachTurn = false ∧
    (frenzyTrigger n).isManaAbility = false ∧
    (frenzyTrigger n).isManaSpentCastScry = false := by
  have hmana : (frenzyTrigger n).isManaAbility = false := by
    simp [frenzyTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `frenzyTriggerVal?` recovers `some n` from `frenzyTrigger n`. -/
theorem frenzyTriggerVal?_frenzyTrigger (n : Nat) :
    frenzyTriggerVal? (frenzyTrigger n) = some n := rfl

/-- `frenzyTriggerVal? tr = some n` iff `tr = frenzyTrigger n`. -/
theorem frenzyTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    frenzyTriggerVal? tr = some n ↔ tr = frenzyTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩⟩
    unfold frenzyTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i m hzones hslots hcross
      injection h with hnm
      subst hnm
      have hz : zones = #[.battlefield] := Array.ext' hzones
      have hs : slots = #[] := Array.ext' hslots
      have hc : cross = #[] := Array.ext' hcross
      rw [hz, hs, hc]
      rfl
    · exact nomatch h
  · rintro rfl
    rfl

/-- `frenzyTrigger` is injective in `n` (distinct `Frenzy n` and `Frenzy m` produce distinct
triggered abilities). -/
theorem frenzyTrigger_injective {n m : Nat} (h : frenzyTrigger n = frenzyTrigger m) : n = m := by
  have h1 := congrArg frenzyTriggerVal? h
  simp [frenzyTriggerVal?_frenzyTrigger] at h1
  exact h1

/-- CR 612.2 / 613.1c / 702.68a–b: Layer-3 text-changing effects preserve `frenzyValues`
identically across any keyword array. -/
theorem frenzyValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.frenzyValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.frenzyValues ks := by
  change KeywordAbility.frenzyValues
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · apply Array.ext'
    rw [frenzyValues_eq_toList_filterMap, frenzyValues_eq_toList_filterMap,
      Array.toList_map, List.filterMap_map]
    congr 1
    funext k
    exact HasTextChange.applyTextChanges_keywordAbility_frenzyVal? tcs k

/-- CR 612.2 / 613.1c / 702.68b: Layer-3 text-changing effects preserve `frenzyCount` identically. -/
theorem frenzyCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.frenzyCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.frenzyCount ks := by
  rw [frenzyCount_eq_filterMap_length, frenzyCount_eq_filterMap_length,
    ← frenzyValues_eq_toList_filterMap, ← frenzyValues_eq_toList_filterMap,
    frenzyValues_applyTextChanges]

/-- CR 612.2 / 613.1c / 702.68a: Layer-3 text-changing effects neither add nor remove Frenzy. -/
theorem hasFrenzy_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasFrenzy (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasFrenzy ks := by
  apply Bool.eq_iff_iff.mpr
  rw [hasFrenzy_eq_any_list, hasFrenzy_eq_any_list]
  have hiff : ∀ arr : Array KeywordAbility,
      arr.toList.any isFrenzyKw = true ↔ 0 < (KeywordAbility.frenzyValues arr).size := by
    intro arr
    rw [List.any_eq_true, ← Array.length_toList, frenzyValues_eq_toList_filterMap,
      List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨k, hk, his⟩
      cases k with
      | counted ck n =>
        cases ck with
        | frenzy => exact ⟨n, List.mem_filterMap.mpr ⟨.counted .frenzy n, hk, rfl⟩⟩
        | _ => exact Bool.noConfusion his
      | _ => exact Bool.noConfusion his
    · rintro ⟨n, hn⟩
      rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
      cases k with
      | counted ck m =>
        cases ck with
        | frenzy => exact ⟨.counted .frenzy m, hk, rfl⟩
        | _ => simp [frenzyVal?] at hval
      | _ => simp [frenzyVal?] at hval
  rw [hiff, hiff, frenzyValues_applyTextChanges]

/-! ### 2. CR 702.68b — Cumulativity & Multiplicity Preservation -/

/-- CR 702.68b: `frenzyCount ks` equals `(frenzyValues ks).size`. -/
theorem frenzyCount_eq_frenzyValues_size (ks : Array KeywordAbility) :
    KeywordAbility.frenzyCount ks = (KeywordAbility.frenzyValues ks).size := by
  rw [frenzyCount_eq_filterMap_length, ← frenzyValues_eq_toList_filterMap, Array.length_toList]

/-- CR 702.68a: `hasFrenzy ks = true` iff `ks` contains `.counted .frenzy n` for some `n`. -/
theorem hasFrenzy_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasFrenzy ks = true ↔ ∃ n, KeywordAbility.counted .frenzy n ∈ ks := by
  rw [hasFrenzy_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | frenzy => exact ⟨n, Array.mem_toList_iff.mp hk⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his
  · rintro ⟨n, hn⟩
    exact ⟨.counted .frenzy n, Array.mem_toList_iff.mpr hn, rfl⟩

/-- `0 < frenzyCount ks` iff `hasFrenzy ks = true`. -/
theorem frenzyCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.frenzyCount ks ↔ KeywordAbility.hasFrenzy ks = true := by
  rw [frenzyCount_eq_filterMap_length, List.length_pos_iff_exists_mem, hasFrenzy_iff_exists_mem]
  constructor
  · rintro ⟨n, hn⟩
    rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
    cases k with
    | counted ck m =>
      cases ck with
      | frenzy => exact ⟨m, Array.mem_toList_iff.mp hk⟩
      | _ => simp [frenzyVal?] at hval
    | _ => simp [frenzyVal?] at hval
  · rintro ⟨n, hn⟩
    exact ⟨n, List.mem_filterMap.mpr ⟨.counted .frenzy n, Array.mem_toList_iff.mpr hn, rfl⟩⟩

/-- CR 702.68b / 113.2c: Adding `.counted .frenzy n` always pushes a new entry (never
deduplicating against existing Frenzy instances). -/
theorem add_frenzy (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .frenzy n) = ks.push (.counted .frenzy n) := rfl

/-- CR 702.68b: Adding `.counted .frenzy n` appends `n` to `frenzyValues`. -/
theorem frenzyValues_add_frenzy (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.frenzyValues (KeywordAbility.add ks (.counted .frenzy n)) =
      (KeywordAbility.frenzyValues ks).push n := by
  rw [add_frenzy, frenzyValues_push]

/-- CR 702.68b: Adding any keyword `k` appends `n` to `frenzyValues` iff `k = .counted .frenzy n`,
and leaves `frenzyValues` unchanged otherwise. -/
theorem frenzyValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.frenzyValues (KeywordAbility.add ks k) =
      match k with
      | .counted .frenzy n => (KeywordAbility.frenzyValues ks).push n
      | _ => KeywordAbility.frenzyValues ks := by
  cases k with
  | counted ck n =>
    cases ck with
    | frenzy => exact frenzyValues_add_frenzy ks n
    | _ =>
      unfold KeywordAbility.add
      split
      · rw [frenzyValues_push]
      · rfl
  | _ =>
    unfold KeywordAbility.add
    split
    · rw [frenzyValues_push]
    · rfl

/-- CR 702.68b: Adding `.counted .frenzy n` strictly increments `frenzyCount` by `1`. -/
theorem frenzyCount_add_frenzy (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.frenzyCount (KeywordAbility.add ks (.counted .frenzy n)) =
      KeywordAbility.frenzyCount ks + 1 := by
  rw [frenzyCount_eq_frenzyValues_size, frenzyCount_eq_frenzyValues_size,
    frenzyValues_add_frenzy, Array.size_push]

/-- CR 702.68b: Adding any keyword `k` increments `frenzyCount` by `1` iff `k` is a Frenzy
instance, and preserves it otherwise. -/
theorem frenzyCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.frenzyCount (KeywordAbility.add ks k) =
      KeywordAbility.frenzyCount ks + match k with | .counted .frenzy _ => 1 | _ => 0 := by
  rw [frenzyCount_eq_frenzyValues_size, frenzyCount_eq_frenzyValues_size, frenzyValues_add]
  cases k with
  | counted ck n => cases ck <;> simp
  | _ => simp

/-- CR 702.68b: Merging two frenzy instances retains both entries (even for identical `n`). -/
theorem merge_frenzy_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .frenzy n] #[.counted .frenzy m] =
      #[.counted .frenzy n, .counted .frenzy m] := rfl

/-- CR 702.68b: Merging `a` and `b` concatenates their `frenzyValues` in order. -/
theorem frenzyValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.frenzyValues (KeywordAbility.merge a b) =
      KeywordAbility.frenzyValues a ++ KeywordAbility.frenzyValues b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.frenzyValues (xs.foldl add acc) =
        KeywordAbility.frenzyValues acc ++ (xs.filterMap frenzyVal?).toArray by
    have h := this b.toList a
    rw [← frenzyValues_eq_toList_filterMap] at h
    simpa using h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, frenzyValues_add]
    cases k with
    | counted ck n =>
      cases ck with
      | frenzy =>
        apply Array.ext'
        simp [frenzyVal?]
      | _ => rfl
    | _ => rfl

/-- Merging two keyword arrays has Frenzy iff either input array has Frenzy. -/
theorem merge_hasFrenzy_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasFrenzy (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasFrenzy a = true ∨ KeywordAbility.hasFrenzy b = true := by
  rw [← frenzyCount_pos_iff, ← frenzyCount_pos_iff, ← frenzyCount_pos_iff,
    frenzyCount_eq_frenzyValues_size, frenzyCount_eq_frenzyValues_size,
    frenzyCount_eq_frenzyValues_size, frenzyValues_merge, Array.size_append]
  omega

/-- CR 702.68b: Merging `a` and `b` adds their Frenzy counts exactly. -/
theorem frenzyCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.frenzyCount (KeywordAbility.merge a b) =
      KeywordAbility.frenzyCount a + KeywordAbility.frenzyCount b := by
  rw [frenzyCount_eq_frenzyValues_size, frenzyCount_eq_frenzyValues_size,
    frenzyCount_eq_frenzyValues_size, frenzyValues_merge, Array.size_append]

/-- CR 702.68b: Merging an array of keyword arrays via `KeywordAbility.mergeAll` adds their
Frenzy counts across every input array. -/
theorem frenzyCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.frenzyCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.frenzyCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.frenzyCount (xs.foldl merge acc) =
        xs.foldl (fun n ks => n + KeywordAbility.frenzyCount ks)
          (KeywordAbility.frenzyCount acc) by
    have h := this kss.toList #[]
    simpa [KeywordAbility.frenzyCount] using h
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, frenzyCount_merge]

private theorem mergeAll_triggeredAbilities_foldl_fr (xs : List ExpandedKeyword)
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

private theorem expandAll_push_triggeredAbilities_fr (ks : Array KeywordAbility)
    (k : KeywordAbility) :
    (KeywordAbility.expandAll (ks.push k)).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities ++ (KeywordAbility.expand k).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_push, ← Array.foldl_toList, ← Array.foldl_toList, Array.toList_push,
    List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- `KeywordAbility.expandAll (a ++ b)` concatenates the `triggeredAbilities` of `expandAll a`
and `expandAll b`. -/
theorem expandAll_append_triggeredAbilities_fr (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_triggeredAbilities_foldl_fr (b.map expand).toList _

/-- CR 702.68a–b: Pushing `.counted .frenzy n` onto `ks` appends `frenzyTrigger n` onto
`(KeywordAbility.expandAll ks).triggeredAbilities`. -/
theorem expandAll_push_frenzy_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .frenzy n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (frenzyTrigger n) := by
  rw [expandAll_push_triggeredAbilities_fr, (expand_frenzy_triggered n).1]
  simp

/-- CR 702.68a–b: Expanding `k` identical instances of `.counted .frenzy n` produces `k` separate
copies of `frenzyTrigger n`. -/
theorem expandAll_replicate_frenzy_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .frenzy n))).triggeredAbilities =
      Array.replicate k (frenzyTrigger n) := by
  induction k with
  | zero =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_frenzy_triggeredAbilities, ih, Array.replicate_succ]

/-- CR 702.68a–b: Expanding any array of Frenzy instances `ns.map (.counted .frenzy)` (identical
or distinct values, including `Frenzy 0`) produces exactly `ns.map frenzyTrigger`. -/
theorem expandAll_map_frenzy_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .frenzy))).triggeredAbilities =
      ns.map frenzyTrigger := by
  suffices ∀ (xs : List Nat),
      (KeywordAbility.expandAll (xs.toArray.map (KeywordAbility.counted .frenzy))).triggeredAbilities =
        xs.toArray.map frenzyTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandAll_append_triggeredAbilities_fr, ih, Array.map_append]
    congr 1
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.merge,
      ExpandedKeyword.empty, (expand_frenzy_triggered n).1]

end KeywordAbility

namespace EventObject

/-- CR 702.68a / 113.7a: An `EventObject` snapshot has Frenzy iff its recorded `keywords`
contains `.counted .frenzy n` for some `n`. -/
theorem hasFrenzy_iff_mem (eo : EventObject) :
    KeywordAbility.hasFrenzy eo.keywords = true ↔ ∃ n, KeywordAbility.counted .frenzy n ∈ eo.keywords :=
  KeywordAbility.hasFrenzy_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Frenzy Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grant Frenzy. -/
theorem grantedKeyword?_ne_frenzy (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .frenzy n) := by
  cases ck <;> simp [CounterKind.grantedKeyword?]

end CounterKind

namespace Game

private theorem frenzyValues_replicate_nonFrenzy (m : Nat) (kw : KeywordAbility)
    (hnon : ∀ n, kw ≠ .counted .frenzy n) :
    KeywordAbility.frenzyValues (Array.replicate m kw) = #[] := by
  induction m with
  | zero => simp [KeywordAbility.frenzyValues]
  | succ k ih =>
    rw [Array.replicate_succ, frenzyValues_push]
    cases kw with
    | counted ck n =>
      cases ck with
      | frenzy => exact absurd rfl (hnon n)
      | _ => exact ih
    | _ => exact ih

private theorem keywordCounterAbilities_frenzyValues_aux (o : GameObject) :
    KeywordAbility.frenzyValues (Game.keywordCounterAbilities o) = #[] := by
  unfold Game.keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.frenzyValues]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoFr : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ n, p.2 ≠ .counted .frenzy n := by
      intro p hp n heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact CounterKind.grantedKeyword?_ne_frenzy k n (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ n, p.2 ≠ .counted .frenzy n) →
        KeywordAbility.frenzyValues acc = #[] →
        KeywordAbility.frenzyValues
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoFr rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.frenzyValues_merge, hacc, Array.empty_append]
        have hkw : ∀ n, kw ≠ .counted .frenzy n := hall (k, kw) List.mem_cons_self
        split
        · exact frenzyValues_replicate_nonFrenzy _ kw hkw
        · exact frenzyValues_replicate_nonFrenzy 1 kw hkw
      · exact hacc

/-- CR 122.1b: `Game.keywordCounterAbilities o` never contains any Frenzy value. -/
theorem keywordCounterAbilities_frenzyValues_empty (o : GameObject) :
    KeywordAbility.frenzyValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_frenzyValues_aux o

/-- CR 122.1b: `Game.keywordCounterAbilities o` never grants Frenzy (`hasFrenzy = false`). -/
theorem keywordCounterAbilities_hasFrenzy_false (o : GameObject) :
    KeywordAbility.hasFrenzy (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.frenzyCount_pos_iff _).mpr h
  rw [KeywordAbility.frenzyCount_eq_frenzyValues_size,
    keywordCounterAbilities_frenzyValues_empty] at hpos
  simp at hpos

/-- CR 122.1b: `Game.keywordCounterAbilities o` contributes `0` Frenzy instances. -/
theorem keywordCounterAbilities_frenzyCount_zero (o : GameObject) :
    KeywordAbility.frenzyCount (Game.keywordCounterAbilities o) = 0 := by
  rw [KeywordAbility.frenzyCount_eq_frenzyValues_size,
    keywordCounterAbilities_frenzyValues_empty]
  rfl

/-! ### 4. CR 702.68a–b / CR 101.2 / CR 113.2c / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 702.178b / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / 702.68a / 702.178b: `keywordFunctionsInZone` classifies `Frenzy N` as
battlefield-only (so `Max speed —` off-battlefield self-grants never grant Frenzy outside the
battlefield). -/
theorem keywordFunctionsInZone_frenzy (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .frenzy n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.68a: `expandedKeywordTriggers` expands a single `Frenzy N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_frenzy_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities := rfl

/-- CR 702.68b: `expandedKeywordTriggers` preserves multiplicity for multiple `Frenzy`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_frenzy_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .frenzy n, .counted .frenzy m] =
      (KeywordAbility.expand (.counted .frenzy n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .frenzy m)).triggeredAbilities := rfl

private def expandKwTrigStep (acc : Array TriggeredAbility) (k : KeywordAbility) :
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

private theorem expandedKeywordTriggers_eq_foldl (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStep #[] := rfl

private theorem expandKwTrigStep_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStep (a ++ b) k = a ++ expandKwTrigStep b k := by
  unfold expandKwTrigStep
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStep acc = acc ++ xs.foldl expandKwTrigStep #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStep #[] k)]
    have hstep : expandKwTrigStep acc k = acc ++ expandKwTrigStep #[] k := by
      simpa using expandKwTrigStep_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl, expandedKeywordTriggers_eq_foldl,
    expandedKeywordTriggers_eq_foldl, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift b.toList _

/-- CR 702.68a–b: Pushing `.counted .frenzy n` onto `ks` appends `frenzyTrigger n` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_frenzy (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .frenzy n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.frenzyTrigger n) := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append, expandedKeywordTriggers_frenzy_singleton]
  simp [KeywordAbility.expand, KeywordAbility.frenzyTrigger]

/-- CR 702.68b: `expandedKeywordTriggers` on `k` identical instances of `Frenzy n` produces
`k` copies of `frenzyTrigger n`. -/
theorem expandedKeywordTriggers_frenzy_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .frenzy n)) =
      Array.replicate k (KeywordAbility.frenzyTrigger n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_frenzy, ih, Array.replicate_succ]

/-- CR 702.68a–b: `expandedKeywordTriggers` on any array of Frenzy instances
`ns.map (.counted .frenzy)` produces exactly `ns.map frenzyTrigger` (preserving order,
multiplicity, mixed values, and `Frenzy 0`). -/
theorem expandedKeywordTriggers_frenzy_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .frenzy)) =
      ns.map KeywordAbility.frenzyTrigger := by
  suffices ∀ (xs : List Nat),
      expandedKeywordTriggers (xs.toArray.map (KeywordAbility.counted .frenzy)) =
        xs.toArray.map KeywordAbility.frenzyTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil => simp [expandedKeywordTriggers]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandedKeywordTriggers_append, ih, Array.map_append]
    congr 1
    simp [expandedKeywordTriggers, KeywordAbility.expand, KeywordAbility.frenzyTrigger]

private theorem expand_nonFrenzy_frenzyTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .frenzy n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.frenzyTriggerVal? = #[] := by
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
    | frenzy => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | _ => rfl

private theorem expandKwTrigStep_empty_nonFrenzy (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .frenzy n) :
    (expandKwTrigStep #[] k).filterMap KeywordAbility.frenzyTriggerVal? = #[] := by
  have h : expandKwTrigStep #[] k = #[] ∨
      expandKwTrigStep #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStep
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonFrenzy_frenzyTriggerVal?_empty k hnon

/-- CR 702.68a–b: Across ANY keyword array `ks` (containing Frenzy alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `frenzyTriggerVal?` recovers the exact
`KeywordAbility.frenzyValues ks` array in order and multiplicity. -/
theorem expandedKeywordTriggers_filterMap_frenzyTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.frenzyTriggerVal? =
      KeywordAbility.frenzyValues ks := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filterMap KeywordAbility.frenzyTriggerVal? =
        KeywordAbility.frenzyValues xs.toArray by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append, frenzyValues_append]
    have hfmApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filterMap KeywordAbility.frenzyTriggerVal? =
          u.filterMap KeywordAbility.frenzyTriggerVal? ++
            v.filterMap KeywordAbility.frenzyTriggerVal? := fun u v => by
      apply Array.ext'
      simp
    rw [hfmApp, ih]
    congr 1
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStep #[] k := by
      rw [expandedKeywordTriggers_eq_foldl]
      rfl
    rw [hsingle]
    by_cases hfr : ∃ n, k = .counted .frenzy n
    · rcases hfr with ⟨n, rfl⟩
      rfl
    · have hnon : ∀ n, k ≠ .counted .frenzy n := fun n heq => hfr ⟨n, heq⟩
      have hv : KeywordAbility.frenzyValues #[k] = #[] := by
        have h := frenzyValues_push #[] k
        cases k with
        | counted ck n =>
          cases ck with
          | frenzy => exact absurd rfl (hnon n)
          | _ => exact h
        | _ => exact h
      rw [hv]
      exact expandKwTrigStep_empty_nonFrenzy k hnon

/-- CR 702.68a: If `KeywordAbility.counted .frenzy n ∈ ks`, then `frenzyTrigger n ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_frenzy_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .frenzy n ∈ ks) :
    KeywordAbility.frenzyTrigger n ∈ expandedKeywordTriggers ks := by
  have hval : n ∈ KeywordAbility.frenzyValues ks := by
    rw [← Array.mem_toList_iff, frenzyValues_eq_toList_filterMap]
    exact List.mem_filterMap.mpr ⟨.counted .frenzy n, Array.mem_toList_iff.mpr hmem, rfl⟩
  rw [← expandedKeywordTriggers_filterMap_frenzyTriggerVal?, ← Array.mem_toList_iff,
    Array.toList_filterMap] at hval
  rcases List.mem_filterMap.mp hval with ⟨tr, htr, htv⟩
  rw [(KeywordAbility.frenzyTriggerVal?_eq_some_iff tr n).mp htv] at htr
  exact Array.mem_toList_iff.mp htr

/-- `resolveProtectionKeywords` preserves the exact `frenzyValues` of `ks` (only resolving
source-bound `.protection` and `.hexproof` variants). -/
theorem resolveProtectionKeywords_frenzyValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.frenzyValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.frenzyValues ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.frenzyValues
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
        KeywordAbility.frenzyValues acc ++ (xs.filterMap frenzyVal?).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.frenzyValues #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← frenzyValues_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.frenzyValues
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.frenzyValues a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [frenzyValues_push]
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [frenzyValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [frenzyValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [frenzyValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [frenzyValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [frenzyValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [frenzyValues_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [frenzyValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [frenzyValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [frenzyValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [frenzyValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [frenzyValues_push]; rfl)
    · cases k with
      | counted ck n =>
        cases ck with
        | frenzy =>
          rw [frenzyValues_push]
          apply Array.ext'
          simp [frenzyVal?]
        | _ =>
          rw [frenzyValues_push]
          rfl
      | _ =>
        rw [frenzyValues_push]
        rfl

/-- `resolveProtectionKeywords` preserves `KeywordAbility.frenzyCount`. -/
theorem resolveProtectionKeywords_frenzyCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.frenzyCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.frenzyCount ks := by
  rw [KeywordAbility.frenzyCount_eq_frenzyValues_size,
    KeywordAbility.frenzyCount_eq_frenzyValues_size,
    resolveProtectionKeywords_frenzyValues src ks dropUnchosen cmdId?]

/-- `resolveProtectionKeywords` preserves `KeywordAbility.hasFrenzy`. -/
theorem resolveProtectionKeywords_hasFrenzy (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasFrenzy (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasFrenzy ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.frenzyCount_pos_iff, ← KeywordAbility.frenzyCount_pos_iff,
    resolveProtectionKeywords_frenzyCount src ks dropUnchosen cmdId?]

/-- CR 113.7a / 702.68a–b: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`frenzyValues` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_frenzyValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.frenzyValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.frenzyValues o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_frenzyValues o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.68a: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Frenzy (face-down masking hides printed Frenzy and no keyword counter grants it). -/
theorem baseKeywordsWithCounters_faceDown_frenzyValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.frenzyValues (g.baseKeywordsWithCounters o) = #[] := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_frenzyValues_empty o

/-- CR 708.2a / 122.1b / 702.68a: A face-down non-LKI object's `baseKeywordsWithCounters` has
`hasFrenzy = false` and `frenzyCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_no_frenzy (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasFrenzy (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.frenzyCount (g.baseKeywordsWithCounters o) = 0 := by
  have hempty := baseKeywordsWithCounters_faceDown_frenzyValues_empty g o hlki hfd
  have hcnt : KeywordAbility.frenzyCount (g.baseKeywordsWithCounters o) = 0 := by
    rw [KeywordAbility.frenzyCount_eq_frenzyValues_size, hempty]; rfl
  refine ⟨?_, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.frenzyCount_pos_iff _).mpr h
  omega

/-- CR 613.1a,c / 122.1b / 702.68a–b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `frenzyValues` of its Layer-1 base card `(g.baseCard o).keywords`
(invariant under Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_frenzyValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.frenzyValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.frenzyValues (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.frenzyValues_merge, resolveProtectionKeywords_frenzyValues,
    keywordCounterAbilities_frenzyValues_empty, Array.append_empty]
  split
  · rfl
  · exact KeywordAbility.frenzyValues_applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords

/-- CR 613.1a,c / 122.1b / 702.68b: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves `frenzyCount` and `hasFrenzy` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_frenzyCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.frenzyCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.frenzyCount (g.baseCard o).keywords ∧
    KeywordAbility.hasFrenzy (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasFrenzy (g.baseCard o).keywords := by
  have hvals := baseKeywordsWithCounters_faceUp_frenzyValues g o hlki hfd
  have hcnt : KeywordAbility.frenzyCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.frenzyCount (g.baseCard o).keywords := by
    rw [KeywordAbility.frenzyCount_eq_frenzyValues_size,
      KeywordAbility.frenzyCount_eq_frenzyValues_size, hvals]
  refine ⟨hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.frenzyCount_pos_iff, ← KeywordAbility.frenzyCount_pos_iff, hcnt]

/-- CR 113.7a / 702.68a–b: On an LKI snapshot, `Game.frenzyValues` evaluates directly to
`KeywordAbility.frenzyValues o.printed.keywords`. -/
theorem frenzyValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.frenzyValues o = KeywordAbility.frenzyValues o.printed.keywords := by
  unfold frenzyValues currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_frenzyValues o o.printed.keywords false

/-- CR 113.7a / 702.68a–b: On an LKI snapshot, `Game.hasFrenzy` and `Game.frenzyCount` evaluate
directly to `o.printed.keywords`. -/
theorem hasFrenzy_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasFrenzy o = KeywordAbility.hasFrenzy o.printed.keywords ∧
    g.frenzyCount o = KeywordAbility.frenzyCount o.printed.keywords := by
  have hcnt : g.frenzyCount o = KeywordAbility.frenzyCount o.printed.keywords := by
    unfold frenzyCount
    rw [KeywordAbility.frenzyCount_eq_frenzyValues_size,
      KeywordAbility.frenzyCount_eq_frenzyValues_size]
    exact congrArg Array.size (frenzyValues_lkiSnapshot g o hlki)
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasFrenzy
  rw [← KeywordAbility.frenzyCount_pos_iff, ← KeywordAbility.frenzyCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 113.7a / 702.68a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `frenzyValues`, `hasFrenzy`, and `frenzyCount`. -/
theorem frenzyValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.frenzyValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.frenzyValues eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  rw [frenzyValues_lkiSnapshot g _ hlki]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hpush : ∀ ks, KeywordAbility.frenzyValues
      (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
       then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.frenzyValues ks := fun ks => by
    split
    · rw [frenzyValues_push]
    · rfl
  split
  · have hch : KeywordAbility.frenzyValues #[Keyword.changeling] = #[] := rfl
    rw [hpush, KeywordAbility.frenzyValues_merge, hch, Array.append_empty]
  · exact hpush eo.keywords

/-- CR 113.7a / 702.68a–b: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `hasFrenzy` and `frenzyCount`. -/
theorem hasFrenzy_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasFrenzy (lkiEventObjectAsGameObject eo) = KeywordAbility.hasFrenzy eo.keywords ∧
    g.frenzyCount (lkiEventObjectAsGameObject eo) = KeywordAbility.frenzyCount eo.keywords := by
  have hvals := frenzyValues_lkiEventObjectAsGameObject g eo
  have hcnt : g.frenzyCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.frenzyCount eo.keywords := by
    unfold frenzyCount
    rw [KeywordAbility.frenzyCount_eq_frenzyValues_size,
      KeywordAbility.frenzyCount_eq_frenzyValues_size]
    exact congrArg Array.size hvals
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasFrenzy
  rw [← KeywordAbility.frenzyCount_pos_iff, ← KeywordAbility.frenzyCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed Frenzy (`frenzyValues = #[]`,
`hasFrenzy = false`, `frenzyCount = 0`) and `retainsBase = false`. -/
theorem mkLayer6InitState_masked_no_frenzy (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.frenzyValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasFrenzy
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.frenzyCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  simp [mkLayer6InitState, KeywordAbility.frenzyValues, KeywordAbility.hasFrenzy,
    KeywordAbility.frenzyCount]

/-- CR 613.1a,c,f / 702.68a–b: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `frenzyValues`, `frenzyCount`, and `hasFrenzy` of `bc.keywords` whenever
tracking keywords (invariant under Layer-3 text changes). -/
theorem mkLayer6InitState_faceUp_frenzy (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.frenzyValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.frenzyValues bc.keywords ∧
    KeywordAbility.frenzyCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.frenzyCount bc.keywords ∧
    KeywordAbility.hasFrenzy
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasFrenzy bc.keywords := by
  have hvals : KeywordAbility.frenzyValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.frenzyValues bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_frenzyValues]
    split
    · rfl
    · exact KeywordAbility.frenzyValues_applyTextChanges oTcs bc.keywords
  have hcnt : KeywordAbility.frenzyCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.frenzyCount bc.keywords := by
    rw [KeywordAbility.frenzyCount_eq_frenzyValues_size,
      KeywordAbility.frenzyCount_eq_frenzyValues_size, hvals]
  refine ⟨hvals, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.frenzyCount_pos_iff, ← KeywordAbility.frenzyCount_pos_iff, hcnt]

/-- CR 613.1f / 702.68a: `"loses all abilities"` (`AbilityRemoval.all`) strips all Frenzy
instances, all triggers, and `retainsBase`. -/
theorem applyLayer6Removal_all_no_frenzy (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.frenzyValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasFrenzy (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.frenzyCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  simp [applyLayer6Removal, KeywordAbility.frenzyValues, KeywordAbility.hasFrenzy,
    KeywordAbility.frenzyCount]

private theorem frenzyVal?_eq_some_iff (k : KeywordAbility) (n : Nat) :
    frenzyVal? k = some n ↔ k = .counted .frenzy n := by
  cases k with
  | counted ck m =>
    cases ck with
    | frenzy =>
      simp only [frenzyVal?, Option.some.injEq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .frenzy) h,
        fun h => (KeywordAbility.counted.inj h).2⟩
    | _ => exact ⟨fun h => by simp [frenzyVal?] at h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => by simp [frenzyVal?] at h, fun h => nomatch h⟩

private theorem filter_frenzyValues_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.frenzyValues (ks.filter p) =
      (KeywordAbility.frenzyValues ks).filter (fun n => p (.counted .frenzy n)) := by
  apply Array.ext'
  rw [frenzyValues_eq_toList_filterMap, Array.toList_filter, Array.toList_filter,
    frenzyValues_eq_toList_filterMap]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hfv : frenzyVal? k with
    | none =>
      cases hp : p k <;> simp [hfv, ih]
    | some n =>
      have hk : k = .counted .frenzy n := (frenzyVal?_eq_some_iff k n).mp hfv
      subst hk
      cases hp : p (.counted .frenzy n) <;> simp [hfv, hp, ih]

/-- CR 613.1f / 702.68a: `"loses indestructible"` leaves Frenzy completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_frenzy (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.frenzyValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.frenzyValues st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [filter_frenzyValues_eq]
    have htrue : (fun n : Nat => (KeywordAbility.counted .frenzy n != Keyword.indestructible)) =
        (fun _ => true) := by
      funext _; rfl
    rw [htrue]
    simp
  · rfl

private theorem frenzy_beq_keyword_iff (n : Nat) (k : KeywordAbility) :
    (KeywordAbility.counted .frenzy n == k) = true ↔ k = .counted .frenzy n := by
  cases k with
  | counted ck m =>
    cases ck with
    | frenzy =>
      change (true && (n == m)) = true ↔
        KeywordAbility.counted .frenzy m = .counted .frenzy n
      rw [Bool.true_and, beq_iff_eq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .frenzy) h.symm,
        fun h => (KeywordAbility.counted.inj h).2.symm⟩
    | _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_frenzy_iff (ks : Array KeywordAbility) (n : Nat) :
    ks.contains (.counted .frenzy n) = true ↔ KeywordAbility.counted .frenzy n ∈ ks := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    rw [(frenzy_beq_keyword_iff n k).mp hbeq] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨.counted .frenzy n, Array.mem_toList_iff.mpr hmem,
      (frenzy_beq_keyword_iff n (.counted .frenzy n)).mpr rfl⟩

/-- CR 613.1f / 702.68a–b: `"loses [keywords]"` (with `trackKw = true`) removes exactly those
`Frenzy n` instances whose `.counted .frenzy n` appears in `ks`, preserving all other `Frenzy m`
instances (`m ≠ n`) intact. -/
theorem applyLayer6Removal_loseKeywords_frenzyValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.frenzyValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.frenzyValues st.kw).filter (fun n => !ks.contains (.counted .frenzy n)) := by
  unfold applyLayer6Removal
  simp only [↓reduceIte]
  rw [filter_frenzyValues_eq]
  congr 1
  funext n
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true, array_contains_frenzy_iff]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    have heq : r = .counted .frenzy n := by
      cases r with
      | counted ck m =>
        change ((ck == CountedKeyword.frenzy) && (m == n)) = true at hmatch
        rw [Bool.and_eq_true, countedKeyword_beq_frenzy_iff, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        rfl
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    subst heq
    exact Array.mem_toList_iff.mp hr
  · intro hmem
    refine ⟨.counted .frenzy n, Array.mem_toList_iff.mpr hmem, ?_⟩
    change ((CountedKeyword.frenzy == CountedKeyword.frenzy) && (n == n)) = true
    rw [Bool.and_eq_true, countedKeyword_beq_frenzy_iff, beq_iff_eq]
    exact ⟨rfl, rfl⟩

/-- CR 613.1f / 702.68a: `"loses [keywords]"` leaves Frenzy completely untouched whenever `ks`
contains no Frenzy keyword. -/
theorem applyLayer6Removal_loseKeywords_preserves_frenzy (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasFrenzy ks = false) :
    KeywordAbility.frenzyValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.frenzyValues st.kw := by
  cases trackKw with
  | false => rfl
  | true =>
    rw [applyLayer6Removal_loseKeywords_frenzyValues]
    have hkeep : ∀ n, (!ks.contains (.counted .frenzy n)) = true := fun n => by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hmem
      have hhas : KeywordAbility.hasFrenzy ks = true :=
        (KeywordAbility.hasFrenzy_iff_exists_mem ks).mpr ⟨n, (array_contains_frenzy_iff ks n).mp hmem⟩
      rw [hhas] at hno
      exact Bool.noConfusion hno
    have hfn : (fun n => !ks.contains (.counted .frenzy n)) = (fun _ => true) := funext hkeep
    rw [hfn]
    simp

/-- CR 613.1f / 702.68b: Layer-6 ability removals never increase the count of Frenzy instances. -/
theorem applyLayer6Removal_frenzyCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.frenzyCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.frenzyCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.frenzyCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_frenzyCount_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_frenzyCount_le st.kw _
    · exact Nat.le_refl _

/-- CR 613.1f / 702.68a: Any Layer-6 entry whose `addKw` contains Frenzy grants Frenzy to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasFrenzy_of_addFrenzy (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasFrenzy e.addKw = true) :
    KeywordAbility.hasFrenzy (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasFrenzy_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.68b: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` appends `e.addKw`'s `frenzyValues` cumulatively onto `cur.kw` and adds
their `frenzyCount`s. -/
theorem applyLayer6Entry_frenzy_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.frenzyValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.frenzyValues cur.kw ++ KeywordAbility.frenzyValues e.addKw ∧
    KeywordAbility.frenzyCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.frenzyCount cur.kw + KeywordAbility.frenzyCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.frenzyValues_merge cur.kw e.addKw,
      KeywordAbility.frenzyCount_merge cur.kw e.addKw⟩

/-- CR 101.2 / 613.1f / 702.68b: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases the count of Frenzy instances. -/
theorem finalizeLayer6State_frenzyCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.frenzyCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.frenzyCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.frenzyCount st'.kw ≤ KeywordAbility.frenzyCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_frenzyCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 101.2 / 613.1f / 702.68a–b: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Frenzy instance `n` in `st.kw` as a `frenzyTrigger n` in the finalized `triggers`
array (with exact multiplicity from `expandedKeywordTriggers`), while stripping any `Frenzy n`
forbidden by `cantHaveKeywords`. -/
theorem finalizeLayer6State_full_frenzy_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .frenzy n ∈ fin.kw →
      KeywordAbility.frenzyTrigger n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.frenzyTrigger n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_frenzy_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.68a–b / 613.1f: In `.full` mode, the number of `frenzyTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.frenzyCount fin.kw` (one separate
`frenzyTrigger n` per finalized `Frenzy n` instance). -/
theorem finalizeLayer6State_full_frenzyTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.frenzyCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.frenzyTriggerVal?).size := by
  intro fin
  change KeywordAbility.frenzyCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filterMap
      KeywordAbility.frenzyTriggerVal?).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfmApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filterMap KeywordAbility.frenzyTriggerVal?).size =
        (u.filterMap KeywordAbility.frenzyTriggerVal?).size +
          (v.filterMap KeywordAbility.frenzyTriggerVal?).size := fun u v => by
    have h : (u ++ v).filterMap KeywordAbility.frenzyTriggerVal? =
        u.filterMap KeywordAbility.frenzyTriggerVal? ++
          v.filterMap KeywordAbility.frenzyTriggerVal? := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfmApp]
  rw [expandedKeywordTriggers_filterMap_frenzyTriggerVal?,
    ← KeywordAbility.frenzyCount_eq_frenzyValues_size]
  omega

/-- CR 613.1f / 702.68a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasFrenzy`. -/
theorem evalLayer6Fast_hasFrenzy_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFrenzy (g.evalLayer6Fast o).kw =
      KeywordAbility.hasFrenzy (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasFrenzy (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.68a–b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.frenzyValues`. -/
theorem evalLayer6Fast_frenzyValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyValues (g.evalLayer6Fast o).kw =
      KeywordAbility.frenzyValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.frenzyValues (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.68b: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.frenzyCount`. -/
theorem evalLayer6Fast_frenzyCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyCount (g.evalLayer6Fast o).kw =
      KeywordAbility.frenzyCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.frenzyCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.68a–b: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Frenzy triggers). -/
theorem triggeredAbilities_eq_evalLayer6_frenzy (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.68a: `Game.snapshot g o` records the exact Layer-6 Frenzy presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasFrenzy_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasFrenzy (g.snapshot o).keywords =
      KeywordAbility.hasFrenzy (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.68a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Frenzy presence. -/
theorem snapshot_hasFrenzy_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasFrenzy (g.snapshot o).keywords =
      KeywordAbility.hasFrenzy (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasFrenzy_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.68a–b: `Game.snapshot g o` records the exact Layer-6 Frenzy values
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_frenzyValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.frenzyValues (g.snapshot o).keywords =
      KeywordAbility.frenzyValues (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.68a–b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Frenzy values. -/
theorem snapshot_frenzyValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyValues (g.snapshot o).keywords =
      KeywordAbility.frenzyValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_frenzyValues_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.68b: `Game.snapshot g o` records the exact Layer-6 Frenzy
multiplicity of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_frenzyCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.frenzyCount (g.snapshot o).keywords =
      KeywordAbility.frenzyCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.68b: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Frenzy multiplicity. -/
theorem snapshot_frenzyCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.frenzyCount (g.snapshot o).keywords =
      KeywordAbility.frenzyCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_frenzyCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.68a–b: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_frenzy (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
