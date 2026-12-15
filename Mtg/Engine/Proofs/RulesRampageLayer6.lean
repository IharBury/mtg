import Mtg.Engine.Game.Layers.Snapshot
import Mtg.Engine.Proofs.RulesSimpleKeywordLayer6

/-!
# CR 702.23 Rampage AST, Cumulativity, Counter & Layer-6 Proofs (`Mtg.Engine.Proofs.RulesRampageLayer6`)

Non-precompiled Tier-B kernel-checked formal proof suite covering the `Mtg.Engine.GameCore`-tier
aspects of **CR 702.23 (Rampage)** (`Game/Layers/Snapshot.lean` +
`Proofs/RulesSimpleKeywordLayer6.lean`, completely off `Mtg.Engine.Game` and
`Mtg.Engine.CardPrint`):

- **CR 702.23a** (AST, `CountedKeyword.rampage` / `ParamKeywordTag.counted .rampage` canonical
  Oracle name and parsing, `KeywordTag` matching and `hasTag` equivalence with
  `KeywordAbility.hasRampage`, exact `KeywordAbility.expand (.counted .rampage n)` producing
  the sole `"Whenever this creature becomes blocked, it gets +N/+N until end of turn for each
  creature blocking it beyond the first."` triggered ability `rampageTrigger n` with zero
  static/activated/special-action/additional-cost/alternative-cost/spell-instruction expansions,
  `usesLookBack = false` per CR 603.10 and `isAttackTrigger = false` per CR 508.3a / 509.3c,
  `activeZones = #[.battlefield]` per CR 113.6, `interveningIf? = none` per CR 603.4,
  `grouping = .perOccurrence` per CR 603.2c, `effect.targets = .none` per CR 115.10a,
  `isManaAbility = false` per CR 605.1b, Layer-3 text-change invariance across
  `KeywordAbility.counted .rampage n`, `rampageValues`, `rampageCount`, and `hasRampage`, and
  `EventObject` LKI consistency)
- **CR 702.23c** (cumulative multiplicity of multiple rampage instances: `isCumulative = true`,
  `KeywordAbility.add`/`merge`/`mergeAll` preserving every identical and distinct
  `.counted .rampage n` instance additively rather than deduplicating, `KeywordAbility.expandAll`
  and `expandedKeywordTriggers` emitting one `rampageTrigger n` per `.counted .rampage n`
  instance—including `Rampage 0` and mixed keyword arrays—with an exact bijection between
  `rampageValues ks` and `rampageTriggerVal?`-extracted triggers in `expandedKeywordTriggers ks`)
- **CR 122.1b** (absence of rampage keyword counters: `CounterKind.grantedKeyword?_ne_rampage`,
  `keywordCounterAbilities_rampageValues_empty`, `keywordCounterAbilities_hasRampage_false`, and
  `keywordCounterAbilities_rampageCount_zero`)
- **CR 101.2 / 113.2c / 113.6 / 113.7a / 305.7 / 613.1a,c,f / 702.178b / 708.2a**
  (CR 702.178b battlefield-only zone filter in `keywordFunctionsInZone`,
  `resolveProtectionKeywords`, `baseKeywordsWithCounters`, LKI snapshots, `mkLayer6InitState`
  face-down masking and face-up multiplicity preservation, `applyLayer6Removal` across `.all`,
  `.loseIndestructible`, and selective `.loseKeywords` filtering by exact `Rampage N`,
  `applyLayer6Entry` cumulative addition, `finalizeLayer6State` CR 101.2 `cantHaveKeywords`
  suppression and `.full`-mode trigger expansion, `evalLayer6Fast` vs. `evalLayer6` agreement
  on both keywords and triggers, and `Game.snapshot` consistency).

Re-exported by `Mtg.Engine.Proofs.RulesRampage`, which adds CR 702.23a–c trigger-pattern
matching (`flattenDisjuncts`, `BatchEventMask`, `patternCouldMatchMask`, `matchCombatPattern`,
`matchAtomicPattern` for `.becomesBlocked (.sameAs .this)`), non-block/already-blocked/attack
exclusions (CR 506.4 / 508.1m / 508.3a / 508.4 / 509.1g–h / 509.3c), trigger conditions and
CR 603.2d trigger doubling (`triggerConditionHolds`, `extraTriggerCopies`,
`enqueueWaitingTriggers`), Declare Blockers state reducers and phased-out exclusion
(CR 110.1 / 506.4 / 509.1g–h / 702.26b), resolution-time blocker-beyond-first bonus evaluation
(`EvalExpr.evalValue` on `rampageBonus n` — exact `n * max(0, blockers - 1)`, `0` for `Rampage 0`,
`0` for `0` or `1` blocker, `n * k` for `k + 1` blockers, non-negativity, exclusion of
noncreature/phased-out/other-attacker blockers, and `0` when the attacker left combat or phased
out per CR 506.4 / 509.1g / 702.26b), `execInstallEffect` & `pumpPermanent` resolution with
CR 702.23b / CR 611.2d single-calculation lock-in independence from later blocker changes,
Layer 7c additive `+val/+val` & multi-instance accumulation (CR 702.23c), Layer 7d P/T switch
ordering (CR 613.4c–d), and CR 514.2 cleanup expiry (`endsAtCleanup`, `applyContinuousEffectEvent`).
-/

namespace Mtg.Engine

namespace Keyword

/-- Canonical `Rampage n` keyword ability (CR 702.23a). -/
def rampage (n : Nat) : KeywordAbility := .counted .rampage n

end Keyword

namespace KeywordAbility

/-- The CR 702.23a battlefield blocking-creature count subexpression of Rampage:
number of creatures on the battlefield blocking `this`. -/
def rampageBlockersCount : ValueExpr :=
  .aggregate .count .one
    (.inZones .battlefield (.all #[.hasType .creature, .combatRole (.blockingObject .this)]))

/-- The CR 702.23a `"each creature blocking it beyond the first"` subexpression of Rampage:
`max(0, blockersCount - 1)`. -/
def rampageBeyondFirst : ValueExpr :=
  .binary .max (.const 0) (.binary .sub rampageBlockersCount (.const 1))

/-- The CR 702.23a–b P/T bonus expression of `Rampage n`:
`n * max(0, blockersCount - 1)`. -/
def rampageBonus (n : Nat) : ValueExpr :=
  .binary .mul (.const (Int.ofNat n)) rampageBeyondFirst

/-- The CR 702.23a triggered ability expanded from `Rampage n`:
`"Whenever this creature becomes blocked, it gets +N/+N until end of turn for each creature
blocking it beyond the first."` -/
def rampageTrigger (n : Nat) : TriggeredAbility :=
  { word := .whenever
    pattern := .becomesBlocked (.sameAs .this)
    effect := {
      body := .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (rampageBonus n) (rampageBonus n))) } }

/-- True when `ks` contains any `Rampage N` keyword ability (CR 702.23a). -/
def hasRampage (ks : Array KeywordAbility) : Bool :=
  ks.any fun | .counted .rampage _ => true | _ => false

/-- Individual rampage values `n` for each `.counted .rampage n` instance in `ks`, preserving
order and multiplicity (CR 702.23a,c). -/
def rampageValues (ks : Array KeywordAbility) : Array Nat :=
  ks.filterMap fun | .counted .rampage n => some n | _ => none

/-- Total number of `Rampage N` instances in `ks` (CR 702.23c: each triggers separately). -/
def rampageCount (ks : Array KeywordAbility) : Nat :=
  ks.foldl (fun acc k => match k with | .counted .rampage _ => acc + 1 | _ => acc) 0

private def isRampageBeyondFirstExpr : ValueExpr → Bool
  | .binary .max (.const 0)
      (.binary .sub
        (.aggregate .count .one
          (.inZones ⟨zs, .any⟩ (.all ps)))
        (.const 1)) =>
    match zs.toList, ps.toList with
    | [.battlefield], [.hasType .creature, .combatRole (.blockingObject .this)] => true
    | _, _ => false
  | _ => false

private theorem isRampageBeyondFirstExpr_eq_true_iff (e : ValueExpr) :
    isRampageBeyondFirstExpr e = true ↔ e = rampageBeyondFirst := by
  constructor
  · intro h
    unfold isRampageBeyondFirstExpr at h
    split at h
    · rename_i zs ps
      split at h
      · rename_i hzs hps
        have hzs' : zs = #[.battlefield] := Array.ext' hzs
        have hps' : ps = #[.hasType .creature, .combatRole (.blockingObject .this)] := Array.ext' hps
        rw [hzs', hps']
        rfl
      · exact Bool.noConfusion h
    · exact Bool.noConfusion h
  · rintro rfl
    rfl

/-- Extract `n` when `tr` is the exact CR 702.23a Rampage trigger `rampageTrigger n`. -/
def rampageTriggerVal? (tr : TriggeredAbility) : Option Nat :=
  match tr.word, tr.pattern, tr.grouping, tr.interveningIf?, tr.activeZones.toList, tr.limit,
      tr.effect.targets.slots.toList, tr.effect.targets.crossSlotConstraints.toList,
      tr.effect.body with
  | .whenever, .becomesBlocked (.sameAs .this) 1, .perOccurrence, none, [.battlefield],
    .unlimited, [], [],
    .installEffect (.applyContinuous .untilEndOfTurn .this
      (.modifyPT (.binary .mul (.const (Int.ofNat n)) bf1) (.binary .mul (.const (Int.ofNat m)) bf2))) =>
    if n == m && isRampageBeyondFirstExpr bf1 && isRampageBeyondFirstExpr bf2 then some n else none
  | _, _, _, _, _, _, _, _, _ => none

end KeywordAbility

namespace Game

/-- True when `o` currently has any `Rampage N` keyword ability in Layer 6 (CR 702.23a). -/
def hasRampage (g : Game) (o : GameObject) : Bool :=
  KeywordAbility.hasRampage (g.currentKeywords o)

/-- Individual rampage values for each `.counted .rampage n` instance currently on `o` in
Layer 6, preserving order and multiplicity (CR 702.23a,c). -/
def rampageValues (g : Game) (o : GameObject) : Array Nat :=
  KeywordAbility.rampageValues (g.currentKeywords o)

/-- Number of `Rampage N` instances currently on `o` in Layer 6 (CR 702.23c). -/
def rampageCount (g : Game) (o : GameObject) : Nat :=
  KeywordAbility.rampageCount (g.currentKeywords o)

end Game

/-! ### Private Helpers for `KeywordAbility.counted .rampage` -/

private def isRampageKw : KeywordAbility → Bool
  | .counted .rampage _ => true
  | _ => false

private def rampageVal? : KeywordAbility → Option Nat
  | .counted .rampage n => some n
  | _ => none

private theorem countedKeyword_beq_rampage_iff (ck : CountedKeyword) :
    (ck == CountedKeyword.rampage) = true ↔ ck = .rampage := by
  cases ck <;>
    first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem paramKeywordTag_beq_counted_rampage_iff (pt : ParamKeywordTag) :
    (pt == ParamKeywordTag.counted .rampage) = true ↔ pt = .counted .rampage := by
  cases pt with
  | counted ck =>
    change (ck == CountedKeyword.rampage) = true ↔ ParamKeywordTag.counted ck = .counted .rampage
    rw [countedKeyword_beq_rampage_iff]
    exact ⟨fun h => congrArg ParamKeywordTag.counted h, fun h => ParamKeywordTag.counted.inj h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem hasRampage_eq_any_list (ks : Array KeywordAbility) :
    KeywordAbility.hasRampage ks = ks.toList.any isRampageKw := by
  unfold KeywordAbility.hasRampage
  rw [← Array.any_toList]
  rfl

private theorem list_rampageCount_foldl_eq (f : Nat → KeywordAbility → Nat)
    (hf : ∀ acc k, f acc k = match k with | .counted .rampage _ => acc + 1 | _ => acc)
    (xs : List KeywordAbility) (init : Nat) :
    xs.foldl f init = init + (xs.filterMap rampageVal?).length := by
  induction xs generalizing init with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons, hf]
    cases k with
    | counted ck n =>
      cases ck with
      | rampage =>
        rw [ih (init + 1)]
        simp [rampageVal?]
        omega
      | _ =>
        rw [ih init]
        rfl
    | _ =>
      rw [ih init]
      rfl

private theorem rampageCount_eq_filterMap_length (arr : Array KeywordAbility) :
    KeywordAbility.rampageCount arr = (arr.toList.filterMap rampageVal?).length := by
  unfold KeywordAbility.rampageCount
  rw [← Array.foldl_toList, list_rampageCount_foldl_eq _ (fun _ k => by cases k <;> rfl)]
  simp

private theorem rampageValues_eq_toList_filterMap (ks : Array KeywordAbility) :
    (KeywordAbility.rampageValues ks).toList = ks.toList.filterMap rampageVal? := by
  unfold KeywordAbility.rampageValues
  rw [Array.toList_filterMap]
  rfl

private theorem rampageValues_push (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.rampageValues (ks.push k) =
      match k with
      | .counted .rampage n => (KeywordAbility.rampageValues ks).push n
      | _ => KeywordAbility.rampageValues ks := by
  apply Array.ext'
  rw [rampageValues_eq_toList_filterMap, Array.toList_push, List.filterMap_append]
  cases k with
  | counted ck n =>
    cases ck with
    | rampage => simp [rampageVal?, rampageValues_eq_toList_filterMap]
    | _ => simp [rampageVal?, rampageValues_eq_toList_filterMap]
  | _ =>
    simp [rampageVal?, rampageValues_eq_toList_filterMap]

private theorem rampageValues_append (a b : Array KeywordAbility) :
    KeywordAbility.rampageValues (a ++ b) =
      KeywordAbility.rampageValues a ++ KeywordAbility.rampageValues b := by
  apply Array.ext'
  rw [rampageValues_eq_toList_filterMap, Array.toList_append, Array.toList_append,
    List.filterMap_append, rampageValues_eq_toList_filterMap, rampageValues_eq_toList_filterMap]

private theorem list_filterMap_rampageVal_length_filter_le (xs : List KeywordAbility)
    (p : KeywordAbility → Bool) :
    ((xs.filter p).filterMap rampageVal?).length ≤ (xs.filterMap rampageVal?).length := by
  induction xs with
  | nil => simp
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hp : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hval : rampageVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega
    | true =>
      simp only [↓reduceIte]
      cases hval : rampageVal? k with
      | none => simp [hval, ih]
      | some _ => simp [hval]; omega

private theorem array_filter_rampageCount_le (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.rampageCount (ks.filter p) ≤ KeywordAbility.rampageCount ks := by
  rw [rampageCount_eq_filterMap_length, rampageCount_eq_filterMap_length, Array.toList_filter]
  exact list_filterMap_rampageVal_length_filter_le ks.toList p

/-! ### 1. CR 702.23a — AST, Canonical Name, Tag Matching, Expansion & Layer-3 Invariance -/

namespace CountedKeyword

/-- CR 702.23a: Canonical Oracle text name of `CountedKeyword.rampage`. -/
theorem rampage_oracleName : CountedKeyword.rampage.oracleName = "rampage" := rfl

/-- CR 702.23a: `CountedKeyword.rampage` belongs to `CountedKeyword.all`. -/
theorem rampage_mem_all : CountedKeyword.rampage ∈ CountedKeyword.all := by
  simp [CountedKeyword.all]

/-- CR 702.23a: `CountedKeyword.ofOracle?` parses `"rampage"` to `some .rampage`. -/
theorem rampage_ofOracle? : CountedKeyword.ofOracle? "rampage" = some .rampage := rfl

/-- CR 702.23c: Multiple instances of rampage are cumulative (`CountedKeyword.isCumulative = true`). -/
theorem rampage_isCumulative : CountedKeyword.rampage.isCumulative = true := rfl

end CountedKeyword

namespace ParamKeywordTag

/-- CR 702.23a: Canonical Oracle text name of `ParamKeywordTag.counted .rampage`. -/
theorem counted_rampage_oracleName :
    (ParamKeywordTag.counted .rampage).oracleName = "rampage" := rfl

/-- CR 702.23a: `ParamKeywordTag.ofOracle?` parses `"rampage"` to `some (.counted .rampage)`. -/
theorem counted_rampage_ofOracle? :
    ParamKeywordTag.ofOracle? "rampage" = some (.counted .rampage) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "rampage".trimAscii.copy = "rampage" :=
    trimAscii_copy_eq_self_of_no_ws "rampage" (by decide)
  have hlow : "rampage".map Char.toLower = "rampage" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

/-- CR 702.23a: `ParamKeywordTag.ofOracle?` parses capitalized Oracle text `"Rampage"` to
`some (.counted .rampage)`. -/
theorem counted_rampage_ofOracle?_title :
    ParamKeywordTag.ofOracle? "Rampage" = some (.counted .rampage) := by
  unfold ParamKeywordTag.ofOracle?
  have htr : "Rampage".trimAscii.copy = "Rampage" :=
    trimAscii_copy_eq_self_of_no_ws "Rampage" (by decide)
  have hlow : "Rampage".map Char.toLower = "rampage" :=
    String.toList_inj.mp (by rw [String.toList_map]; decide)
  rw [htr, hlow]
  rfl

end ParamKeywordTag

namespace HasTextChange

/-- CR 612.2 / 613.1c / 702.23a: Layer-3 text-changing effects leave `CountedKeyword.rampage`
unchanged. -/
theorem applyTextChanges_countedKeyword_rampage (tcs : Array TextChange) :
    HasTextChange.applyTextChanges tcs CountedKeyword.rampage = CountedKeyword.rampage := rfl

/-- CR 612.2 / 613.1c / 702.23a: Layer-3 text-changing effects leave `KeywordAbility.counted .rampage n`
completely unchanged. -/
theorem applyTextChanges_rampage (tcs : Array TextChange) (n : Nat) :
    HasTextChange.applyTextChanges tcs (KeywordAbility.counted .rampage n) =
      KeywordAbility.counted .rampage n := by
  change (if tcs.isEmpty then KeywordAbility.counted .rampage n
          else KeywordAbility.counted .rampage n) = KeywordAbility.counted .rampage n
  split <;> rfl

private theorem applyTextChanges_keywordAbility_rampageVal? (tcs : Array TextChange)
    (k : KeywordAbility) :
    rampageVal? (HasTextChange.applyTextChanges tcs k) = rampageVal? k := by
  by_cases hemp : tcs.isEmpty = true
  · change rampageVal? (if tcs.isEmpty then k else _) = rampageVal? k
    simp [hemp]
  · cases k with
    | counted ck n =>
      cases ck with
      | rampage => rw [applyTextChanges_rampage]
      | _ =>
        change rampageVal? (if tcs.isEmpty then _ else KeywordAbility.counted _ _) = none
        simp [hemp, rampageVal?]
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
      change rampageVal? (if tcs.isEmpty then _ else _) = none
      simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- CR 612.2 / 613.1c / 702.23a: Empty Layer-3 text changes leave
`KeywordAbility.rampageTrigger n` unchanged. -/
theorem applyTextChanges_empty_rampageTrigger (n : Nat) :
    HasTextChange.applyTextChanges #[] (KeywordAbility.rampageTrigger n) =
      KeywordAbility.rampageTrigger n := rfl

end HasTextChange

namespace KeywordAbility

/-- CR 702.23c: Multiple instances of rampage on the same creature trigger separately. -/
theorem rampage_isCumulative (n : Nat) :
    (KeywordAbility.counted .rampage n).isCumulative = true := rfl

/-- CR 702.23a: Keyword-tag matching for `Rampage N` (`"with rampage"` / `"without rampage"`). -/
theorem matchesTag_rampage (n : Nat) :
    (KeywordAbility.counted .rampage n).matchesTag (.param (.counted .rampage)) = true := rfl

/-- CR 702.23a: `Rampage N` never matches any `SimpleKeyword` tag. -/
theorem matchesTag_rampage_simple_false (n : Nat) (sk : SimpleKeyword) :
    (KeywordAbility.counted .rampage n).matchesTag (.simple sk) = false := rfl

/-- CR 702.23a: `Rampage N` matches a parameterized tag `.param pt` iff
`pt = .counted .rampage`. -/
theorem matchesTag_rampage_param_iff (n : Nat) (pt : ParamKeywordTag) :
    (KeywordAbility.counted .rampage n).matchesTag (.param pt) = true ↔
      pt = .counted .rampage := by
  cases pt with
  | counted ck =>
    change (CountedKeyword.rampage == ck) = true ↔
      ParamKeywordTag.counted ck = .counted .rampage
    cases ck <;>
      first
      | exact ⟨fun _ => rfl, fun _ => rfl⟩
      | exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ =>
    exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

/-- CR 702.23a: A `KeywordAbility` matches `.param (.counted .rampage)` iff it is
`.counted .rampage n` for some `n : Nat`. -/
theorem matchesTag_eq_param_rampage_iff (kw : KeywordAbility) :
    kw.matchesTag (.param (.counted .rampage)) = true ↔ ∃ n, kw = .counted .rampage n := by
  cases kw with
  | counted ck n =>
    change (ck == CountedKeyword.rampage) = true ↔
      ∃ m, KeywordAbility.counted ck n = .counted .rampage m
    rw [countedKeyword_beq_rampage_iff]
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

/-- CR 702.23a: `KeywordAbility.hasTag ks (.param (.counted .rampage))` agrees identically with
`KeywordAbility.hasRampage ks`. -/
theorem hasTag_rampage_eq_hasRampage (ks : Array KeywordAbility) :
    KeywordAbility.hasTag ks (.param (.counted .rampage)) = KeywordAbility.hasRampage ks := by
  apply Bool.eq_iff_iff.mpr
  unfold KeywordAbility.hasTag
  rw [hasRampage_eq_any_list, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hmt⟩
    rcases (matchesTag_eq_param_rampage_iff k).mp hmt with ⟨n, rfl⟩
    exact ⟨.counted .rampage n, hk, rfl⟩
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | rampage => exact ⟨.counted .rampage n, hk, rfl⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his

/-- CR 702.23a–b: `Rampage N` expands purely to its `"becomes blocked"` triggered ability giving
`+N/+N` until end of turn for each creature blocking it beyond the first (`rampageTrigger n`), with
no static, activated, special-action, additional-cost, alternative-cost, or spell-instruction
components. -/
theorem expand_rampage_triggered (n : Nat) :
    (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities = #[rampageTrigger n] ∧
    (KeywordAbility.expand (.counted .rampage n)).staticAbilities = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).activatedAbilities = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).specialActions = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).additionalCosts = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).alternativeCosts = #[] ∧
    (KeywordAbility.expand (.counted .rampage n)).spellInstructions = #[] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 702.23a / 508.3a / 509.3c / 603.10: Rampage's `"becomes blocked"` trigger pattern is
neither a look-back trigger (`usesLookBack = false`, CR 603.10) nor an attack trigger
(`isAttackTrigger = false`, CR 508.3a / 509.3c). -/
theorem expand_rampage_pattern_flags (n : Nat) :
    ((KeywordAbility.expand (.counted .rampage n)).triggeredAbilities.map
      (fun tr => (tr.pattern.usesLookBack, tr.pattern.isAttackTrigger))) = #[(false, false)] := by
  simp [KeywordAbility.expand, TriggerPattern.usesLookBack, TriggerPattern.isAttackTrigger]

/-- CR 702.23a–b / 113.6 / 115.10a / 509.3c / 603.2c / 603.4 / 605.1b:
Structural contract of `rampageTrigger n`: a battlefield-only, non-targeting, non-mana,
unconditional (`interveningIf? = none`), unlimited, `.perOccurrence` `"Whenever"` triggered
ability with pattern `.becomesBlocked (.sameAs .this)` whose body installs an until-end-of-turn
`+rampageBonus n / +rampageBonus n` continuous P/T modification on `.this`. -/
theorem rampageTrigger_fields (n : Nat) :
    (rampageTrigger n).word = .whenever ∧
    (rampageTrigger n).pattern = .becomesBlocked (.sameAs .this) ∧
    (rampageTrigger n).grouping = .perOccurrence ∧
    (rampageTrigger n).interveningIf? = none ∧
    (rampageTrigger n).activeZones = #[.battlefield] ∧
    (rampageTrigger n).limit = .unlimited ∧
    (rampageTrigger n).effect.targets = .none ∧
    (rampageTrigger n).effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT (rampageBonus n) (rampageBonus n))) ∧
    (rampageTrigger n).onceEachTurn = false ∧
    (rampageTrigger n).onceEver = false ∧
    (rampageTrigger n).optionalOnceEachTurn = false ∧
    (rampageTrigger n).isManaAbility = false ∧
    (rampageTrigger n).isManaSpentCastScry = false := by
  have hmana : (rampageTrigger n).isManaAbility = false := by
    simp [rampageTrigger, TriggeredAbility.isManaAbility,
      TriggerPattern.triggersOnActivatedManaAbilityOrManaAdded]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmana, rfl⟩

/-- `rampageTriggerVal?` recovers `some n` from `rampageTrigger n`. -/
theorem rampageTriggerVal?_rampageTrigger (n : Nat) :
    rampageTriggerVal? (rampageTrigger n) = some n := by
  change (if (n == n && true && true) = true then some n else none) = some n
  simp

/-- `rampageTriggerVal? tr = some n` iff `tr = rampageTrigger n`. -/
theorem rampageTriggerVal?_eq_some_iff (tr : TriggeredAbility) (n : Nat) :
    rampageTriggerVal? tr = some n ↔ tr = rampageTrigger n := by
  constructor
  · intro h
    rcases tr with ⟨word, pat, grp, intIf, zones, lim, ⟨⟨slots, cross⟩, body⟩⟩
    unfold rampageTriggerVal? at h
    dsimp only at h
    split at h
    · rename_i k bf1 m bf2 hzones hslots hcross
      split at h
      · rename_i hcond
        injection h with hnk
        subst hnk
        rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq,
          isRampageBeyondFirstExpr_eq_true_iff, isRampageBeyondFirstExpr_eq_true_iff] at hcond
        rcases hcond with ⟨⟨hkm, hbf1⟩, hbf2⟩
        subst hkm; subst hbf1; subst hbf2
        have hz : zones = #[.battlefield] := Array.ext' hzones
        have hs : slots = #[] := Array.ext' hslots
        have hc : cross = #[] := Array.ext' hcross
        rw [hz, hs, hc]
        rfl
      · exact nomatch h
    · exact nomatch h
  · rintro rfl
    exact rampageTriggerVal?_rampageTrigger n

/-- `rampageTrigger` is injective in `n` (distinct `Rampage n` and `Rampage m` produce
distinct triggered abilities). -/
theorem rampageTrigger_injective {n m : Nat}
    (h : rampageTrigger n = rampageTrigger m) : n = m := by
  have h1 := congrArg rampageTriggerVal? h
  simp [rampageTriggerVal?_rampageTrigger] at h1
  exact h1

/-- CR 612.2 / 613.1c / 702.23a,c: Layer-3 text-changing effects preserve `rampageValues`
identically across any keyword array. -/
theorem rampageValues_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.rampageValues (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.rampageValues ks := by
  change KeywordAbility.rampageValues
      (if tcs.isEmpty || ks.isEmpty then ks else ks.map (HasTextChange.applyTextChanges tcs)) = _
  split
  · rfl
  · apply Array.ext'
    rw [rampageValues_eq_toList_filterMap, rampageValues_eq_toList_filterMap,
      Array.toList_map, List.filterMap_map]
    congr 1
    funext k
    exact HasTextChange.applyTextChanges_keywordAbility_rampageVal? tcs k

/-- CR 612.2 / 613.1c / 702.23c: Layer-3 text-changing effects preserve `rampageCount`
identically. -/
theorem rampageCount_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.rampageCount (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.rampageCount ks := by
  rw [rampageCount_eq_filterMap_length, rampageCount_eq_filterMap_length,
    ← rampageValues_eq_toList_filterMap, ← rampageValues_eq_toList_filterMap,
    rampageValues_applyTextChanges]

/-- CR 612.2 / 613.1c / 702.23a: Layer-3 text-changing effects neither add nor remove Rampage. -/
theorem hasRampage_applyTextChanges (tcs : Array TextChange) (ks : Array KeywordAbility) :
    KeywordAbility.hasRampage (HasTextChange.applyTextChanges tcs ks) =
      KeywordAbility.hasRampage ks := by
  apply Bool.eq_iff_iff.mpr
  rw [hasRampage_eq_any_list, hasRampage_eq_any_list]
  have hiff : ∀ arr : Array KeywordAbility,
      arr.toList.any isRampageKw = true ↔ 0 < (KeywordAbility.rampageValues arr).size := by
    intro arr
    rw [List.any_eq_true, ← Array.length_toList, rampageValues_eq_toList_filterMap,
      List.length_pos_iff_exists_mem]
    constructor
    · rintro ⟨k, hk, his⟩
      cases k with
      | counted ck n =>
        cases ck with
        | rampage => exact ⟨n, List.mem_filterMap.mpr ⟨.counted .rampage n, hk, rfl⟩⟩
        | _ => exact Bool.noConfusion his
      | _ => exact Bool.noConfusion his
    · rintro ⟨n, hn⟩
      rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
      cases k with
      | counted ck m =>
        cases ck with
        | rampage => exact ⟨.counted .rampage m, hk, rfl⟩
        | _ => simp [rampageVal?] at hval
      | _ => simp [rampageVal?] at hval
  rw [hiff, hiff, rampageValues_applyTextChanges]

/-! ### 2. CR 702.23c — Cumulativity & Multiplicity Preservation -/

/-- CR 702.23c: `rampageCount ks` equals `(rampageValues ks).size`. -/
theorem rampageCount_eq_rampageValues_size (ks : Array KeywordAbility) :
    KeywordAbility.rampageCount ks = (KeywordAbility.rampageValues ks).size := by
  rw [rampageCount_eq_filterMap_length, ← rampageValues_eq_toList_filterMap, Array.length_toList]

/-- CR 702.23a: `hasRampage ks = true` iff `ks` contains `.counted .rampage n` for some `n`. -/
theorem hasRampage_iff_exists_mem (ks : Array KeywordAbility) :
    KeywordAbility.hasRampage ks = true ↔ ∃ n, KeywordAbility.counted .rampage n ∈ ks := by
  rw [hasRampage_eq_any_list, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, his⟩
    cases k with
    | counted ck n =>
      cases ck with
      | rampage => exact ⟨n, Array.mem_toList_iff.mp hk⟩
      | _ => exact Bool.noConfusion his
    | _ => exact Bool.noConfusion his
  · rintro ⟨n, hn⟩
    exact ⟨.counted .rampage n, Array.mem_toList_iff.mpr hn, rfl⟩

/-- `0 < rampageCount ks` iff `hasRampage ks = true`. -/
theorem rampageCount_pos_iff (ks : Array KeywordAbility) :
    0 < KeywordAbility.rampageCount ks ↔ KeywordAbility.hasRampage ks = true := by
  rw [rampageCount_eq_filterMap_length, List.length_pos_iff_exists_mem, hasRampage_iff_exists_mem]
  constructor
  · rintro ⟨n, hn⟩
    rcases List.mem_filterMap.mp hn with ⟨k, hk, hval⟩
    cases k with
    | counted ck m =>
      cases ck with
      | rampage => exact ⟨m, Array.mem_toList_iff.mp hk⟩
      | _ => simp [rampageVal?] at hval
    | _ => simp [rampageVal?] at hval
  · rintro ⟨n, hn⟩
    exact ⟨n, List.mem_filterMap.mpr ⟨.counted .rampage n, Array.mem_toList_iff.mpr hn, rfl⟩⟩

/-- CR 702.23c / 113.2c: Adding `.counted .rampage n` always pushes a new entry (never
deduplicating against existing Rampage instances). -/
theorem add_rampage (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.add ks (.counted .rampage n) = ks.push (.counted .rampage n) := rfl

/-- CR 702.23c: Adding `.counted .rampage n` appends `n` to `rampageValues`. -/
theorem rampageValues_add_rampage (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.rampageValues (KeywordAbility.add ks (.counted .rampage n)) =
      (KeywordAbility.rampageValues ks).push n := by
  rw [add_rampage, rampageValues_push]

/-- CR 702.23c: Adding any keyword `k` appends `n` to `rampageValues` iff
`k = .counted .rampage n`, and leaves `rampageValues` unchanged otherwise. -/
theorem rampageValues_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.rampageValues (KeywordAbility.add ks k) =
      match k with
      | .counted .rampage n => (KeywordAbility.rampageValues ks).push n
      | _ => KeywordAbility.rampageValues ks := by
  cases k with
  | counted ck n =>
    cases ck with
    | rampage => exact rampageValues_add_rampage ks n
    | _ =>
      unfold KeywordAbility.add
      split
      · rw [rampageValues_push]
      · rfl
  | _ =>
    unfold KeywordAbility.add
    split
    · rw [rampageValues_push]
    · rfl

/-- CR 702.23c: Adding `.counted .rampage n` strictly increments `rampageCount` by `1`. -/
theorem rampageCount_add_rampage (ks : Array KeywordAbility) (n : Nat) :
    KeywordAbility.rampageCount (KeywordAbility.add ks (.counted .rampage n)) =
      KeywordAbility.rampageCount ks + 1 := by
  rw [rampageCount_eq_rampageValues_size, rampageCount_eq_rampageValues_size,
    rampageValues_add_rampage, Array.size_push]

/-- CR 702.23c: Adding any keyword `k` increments `rampageCount` by `1` iff `k` is a Rampage
instance, and preserves it otherwise. -/
theorem rampageCount_add (ks : Array KeywordAbility) (k : KeywordAbility) :
    KeywordAbility.rampageCount (KeywordAbility.add ks k) =
      KeywordAbility.rampageCount ks + match k with | .counted .rampage _ => 1 | _ => 0 := by
  rw [rampageCount_eq_rampageValues_size, rampageCount_eq_rampageValues_size,
    rampageValues_add]
  cases k with
  | counted ck n => cases ck <;> simp
  | _ => simp

/-- CR 702.23c: Merging two rampage instances retains both entries (even for identical `n`). -/
theorem merge_rampage_preserves_multiplicity (n m : Nat) :
    KeywordAbility.merge #[.counted .rampage n] #[.counted .rampage m] =
      #[.counted .rampage n, .counted .rampage m] := rfl

/-- CR 702.23c: Merging `a` and `b` concatenates their `rampageValues` in order. -/
theorem rampageValues_merge (a b : Array KeywordAbility) :
    KeywordAbility.rampageValues (KeywordAbility.merge a b) =
      KeywordAbility.rampageValues a ++ KeywordAbility.rampageValues b := by
  unfold KeywordAbility.merge
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.rampageValues (xs.foldl add acc) =
        KeywordAbility.rampageValues acc ++ (xs.filterMap rampageVal?).toArray by
    have h := this b.toList a
    rw [← rampageValues_eq_toList_filterMap] at h
    simpa using h
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, rampageValues_add]
    cases k with
    | counted ck n =>
      cases ck with
      | rampage =>
        apply Array.ext'
        simp [rampageVal?]
      | _ => rfl
    | _ => rfl

/-- Merging two keyword arrays has Rampage iff either input array has Rampage. -/
theorem merge_hasRampage_iff (a b : Array KeywordAbility) :
    KeywordAbility.hasRampage (KeywordAbility.merge a b) = true ↔
      KeywordAbility.hasRampage a = true ∨ KeywordAbility.hasRampage b = true := by
  rw [← rampageCount_pos_iff, ← rampageCount_pos_iff, ← rampageCount_pos_iff,
    rampageCount_eq_rampageValues_size, rampageCount_eq_rampageValues_size,
    rampageCount_eq_rampageValues_size, rampageValues_merge, Array.size_append]
  omega

/-- CR 702.23c: Merging `a` and `b` adds their Rampage counts exactly. -/
theorem rampageCount_merge (a b : Array KeywordAbility) :
    KeywordAbility.rampageCount (KeywordAbility.merge a b) =
      KeywordAbility.rampageCount a + KeywordAbility.rampageCount b := by
  rw [rampageCount_eq_rampageValues_size, rampageCount_eq_rampageValues_size,
    rampageCount_eq_rampageValues_size, rampageValues_merge, Array.size_append]

/-- CR 702.23c: Merging an array of keyword arrays via `KeywordAbility.mergeAll` adds their
Rampage counts across every input array. -/
theorem rampageCount_mergeAll (kss : Array (Array KeywordAbility)) :
    KeywordAbility.rampageCount (KeywordAbility.mergeAll kss) =
      kss.foldl (fun acc ks => acc + KeywordAbility.rampageCount ks) 0 := by
  unfold KeywordAbility.mergeAll
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  suffices ∀ (xs : List (Array KeywordAbility)) (acc : Array KeywordAbility),
      KeywordAbility.rampageCount (xs.foldl merge acc) =
        xs.foldl (fun n ks => n + KeywordAbility.rampageCount ks)
          (KeywordAbility.rampageCount acc) by
    have h := this kss.toList #[]
    simpa [KeywordAbility.rampageCount] using h
  intro xs
  induction xs with
  | nil => intro acc; rfl
  | cons ks rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih, rampageCount_merge]

private theorem mergeAll_triggeredAbilities_foldl_rp (xs : List ExpandedKeyword)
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

private theorem expandAll_push_triggeredAbilities_rp (ks : Array KeywordAbility)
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
theorem expandAll_append_triggeredAbilities_rp (a b : Array KeywordAbility) :
    (KeywordAbility.expandAll (a ++ b)).triggeredAbilities =
      (KeywordAbility.expandAll a).triggeredAbilities ++
        (KeywordAbility.expandAll b).triggeredAbilities := by
  unfold KeywordAbility.expandAll ExpandedKeyword.mergeAll
  rw [Array.map_append, ← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList,
    Array.toList_append, List.foldl_append]
  exact mergeAll_triggeredAbilities_foldl_rp (b.map expand).toList _

/-- CR 702.23a,c: Pushing `.counted .rampage n` onto `ks` appends `rampageTrigger n` onto
`(KeywordAbility.expandAll ks).triggeredAbilities`. -/
theorem expandAll_push_rampage_triggeredAbilities (ks : Array KeywordAbility) (n : Nat) :
    (KeywordAbility.expandAll (ks.push (.counted .rampage n))).triggeredAbilities =
      (KeywordAbility.expandAll ks).triggeredAbilities.push (rampageTrigger n) := by
  rw [expandAll_push_triggeredAbilities_rp, (expand_rampage_triggered n).1]
  simp

/-- CR 702.23a,c: Expanding `k` identical instances of `.counted .rampage n` produces `k` separate
copies of `rampageTrigger n`. -/
theorem expandAll_replicate_rampage_triggeredAbilities (k n : Nat) :
    (KeywordAbility.expandAll (Array.replicate k (.counted .rampage n))).triggeredAbilities =
      Array.replicate k (rampageTrigger n) := by
  induction k with
  | zero =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | succ m ih =>
    rw [Array.replicate_succ, expandAll_push_rampage_triggeredAbilities, ih, Array.replicate_succ]

/-- CR 702.23a,c: Expanding any array of Rampage instances `ns.map (.counted .rampage)`
(identical or distinct values, including `Rampage 0`) produces exactly `ns.map rampageTrigger`. -/
theorem expandAll_map_rampage_triggeredAbilities (ns : Array Nat) :
    (KeywordAbility.expandAll (ns.map (KeywordAbility.counted .rampage))).triggeredAbilities =
      ns.map rampageTrigger := by
  suffices ∀ (xs : List Nat),
      (KeywordAbility.expandAll (xs.toArray.map (KeywordAbility.counted .rampage))).triggeredAbilities =
        xs.toArray.map rampageTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil =>
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.empty]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandAll_append_triggeredAbilities_rp, ih, Array.map_append]
    congr 1
    simp [KeywordAbility.expandAll, ExpandedKeyword.mergeAll, ExpandedKeyword.merge,
      ExpandedKeyword.empty, (expand_rampage_triggered n).1]

end KeywordAbility

namespace EventObject

/-- CR 702.23a / 113.7a: An `EventObject` snapshot has Rampage iff its recorded `keywords`
contains `.counted .rampage n` for some `n`. -/
theorem hasRampage_iff_mem (eo : EventObject) :
    KeywordAbility.hasRampage eo.keywords = true ↔
      ∃ n, KeywordAbility.counted .rampage n ∈ eo.keywords :=
  KeywordAbility.hasRampage_iff_exists_mem eo.keywords

end EventObject

/-! ### 3. CR 122.1b — Absence of Rampage Keyword Counters -/

namespace CounterKind

/-- CR 122.1b: None of the CR 122.1b keyword counters grant Rampage. -/
theorem grantedKeyword?_ne_rampage (ck : CounterKind) (n : Nat) :
    ck.grantedKeyword? ≠ some (.counted .rampage n) := by
  cases ck <;> simp [CounterKind.grantedKeyword?]

end CounterKind

namespace Game

private theorem rampageValues_replicate_nonRampage (m : Nat) (kw : KeywordAbility)
    (hnon : ∀ n, kw ≠ .counted .rampage n) :
    KeywordAbility.rampageValues (Array.replicate m kw) = #[] := by
  induction m with
  | zero => simp [KeywordAbility.rampageValues]
  | succ k ih =>
    rw [Array.replicate_succ, rampageValues_push]
    cases kw with
    | counted ck n =>
      cases ck with
      | rampage => exact absurd rfl (hnon n)
      | _ => exact ih
    | _ => exact ih

private theorem keywordCounterAbilities_rampageValues_aux (o : GameObject) :
    KeywordAbility.rampageValues (Game.keywordCounterAbilities o) = #[] := by
  unfold Game.keywordCounterAbilities
  by_cases hemp : o.status.counters.isEmpty = true
  · simp [hemp, KeywordAbility.rampageValues]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    have hnoRp : ∀ p ∈ CounterKind.keywordCounters.toList, ∀ n, p.2 ≠ .counted .rampage n := by
      intro p hp n heq
      simp only [CounterKind.keywordCounters, List.toList_toArray, List.mem_filterMap] at hp
      rcases hp with ⟨k, _, hmap⟩
      cases hgk : k.grantedKeyword? with
      | none => simp [hgk] at hmap
      | some kw =>
        simp only [hgk, Option.map_some, Option.some.injEq] at hmap
        rcases hmap with rfl
        exact CounterKind.grantedKeyword?_ne_rampage k n (heq ▸ hgk)
    suffices ∀ (entries : List (CounterKind × KeywordAbility)) (acc : Array KeywordAbility),
        (∀ p ∈ entries, ∀ n, p.2 ≠ .counted .rampage n) →
        KeywordAbility.rampageValues acc = #[] →
        KeywordAbility.rampageValues
          (entries.foldl (fun acc (k, kw) =>
            let cnt := o.status.counterCount k
            if cnt > 0 then
              let kwArr := if kw.isCumulative then Array.replicate cnt kw else #[kw]
              KeywordAbility.merge acc kwArr
            else acc) acc) = #[] by
      exact this CounterKind.keywordCounters.toList #[] hnoRp rfl
    intro entries
    induction entries with
    | nil => intro acc _ hacc; exact hacc
    | cons p rest ih =>
      intro acc hall hacc
      rcases p with ⟨k, kw⟩
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hall q (List.mem_cons_of_mem _ hq))
      split
      · rw [KeywordAbility.rampageValues_merge, hacc, Array.empty_append]
        have hkw : ∀ n, kw ≠ .counted .rampage n := hall (k, kw) List.mem_cons_self
        split
        · exact rampageValues_replicate_nonRampage _ kw hkw
        · exact rampageValues_replicate_nonRampage 1 kw hkw
      · exact hacc

/-- CR 122.1b: `Game.keywordCounterAbilities o` never contains any Rampage value. -/
theorem keywordCounterAbilities_rampageValues_empty (o : GameObject) :
    KeywordAbility.rampageValues (Game.keywordCounterAbilities o) = #[] :=
  keywordCounterAbilities_rampageValues_aux o

/-- CR 122.1b: `Game.keywordCounterAbilities o` never grants Rampage (`hasRampage = false`). -/
theorem keywordCounterAbilities_hasRampage_false (o : GameObject) :
    KeywordAbility.hasRampage (Game.keywordCounterAbilities o) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.rampageCount_pos_iff _).mpr h
  rw [KeywordAbility.rampageCount_eq_rampageValues_size,
    keywordCounterAbilities_rampageValues_empty] at hpos
  simp at hpos

/-- CR 122.1b: `Game.keywordCounterAbilities o` contributes `0` Rampage instances. -/
theorem keywordCounterAbilities_rampageCount_zero (o : GameObject) :
    KeywordAbility.rampageCount (Game.keywordCounterAbilities o) = 0 := by
  rw [KeywordAbility.rampageCount_eq_rampageValues_size,
    keywordCounterAbilities_rampageValues_empty]
  rfl

/-! ### 4. CR 702.23a,c / CR 101.2 / CR 113.2c / CR 113.6 / CR 113.7a / CR 305.7 / CR 613.1a,c,f / CR 702.178b / CR 708.2a — Zone Scope, Trigger Expansion, Layer 6, LKI & Snapshot Consistency -/

/-- CR 113.6 / 702.23a / 702.178b: `keywordFunctionsInZone` classifies `Rampage N` as
battlefield-only (so `Max speed —` off-battlefield self-grants never grant Rampage outside the
battlefield). -/
theorem keywordFunctionsInZone_rampage (zk : ZoneKind) (n : Nat) :
    keywordFunctionsInZone zk (.counted .rampage n) = (zk == .battlefield) := by
  cases zk <;> rfl

/-- CR 702.23a: `expandedKeywordTriggers` expands a single `Rampage N` instance into its
`KeywordAbility.expand` triggered ability. -/
theorem expandedKeywordTriggers_rampage_singleton (n : Nat) :
    expandedKeywordTriggers #[.counted .rampage n] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities := rfl

/-- CR 702.23c: `expandedKeywordTriggers` preserves multiplicity for multiple `Rampage`
instances so each triggers separately. -/
theorem expandedKeywordTriggers_rampage_pair (n m : Nat) :
    expandedKeywordTriggers #[.counted .rampage n, .counted .rampage m] =
      (KeywordAbility.expand (.counted .rampage n)).triggeredAbilities ++
        (KeywordAbility.expand (.counted .rampage m)).triggeredAbilities := rfl

private def expandKwTrigStepRp (acc : Array TriggeredAbility) (k : KeywordAbility) :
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

private theorem expandedKeywordTriggers_eq_foldl_rp (ks : Array KeywordAbility) :
    expandedKeywordTriggers ks = ks.foldl expandKwTrigStepRp #[] := rfl

private theorem expandKwTrigStepRp_append (a b : Array TriggeredAbility) (k : KeywordAbility) :
    expandKwTrigStepRp (a ++ b) k = a ++ expandKwTrigStepRp b k := by
  unfold expandKwTrigStepRp
  split <;> simp [Array.append_assoc]

private theorem expandedKeywordTriggers_foldl_shift_rp (xs : List KeywordAbility)
    (acc : Array TriggeredAbility) :
    xs.foldl expandKwTrigStepRp acc = acc ++ xs.foldl expandKwTrigStepRp #[] := by
  induction xs generalizing acc with
  | nil => simp
  | cons k rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (expandKwTrigStepRp #[] k)]
    have hstep : expandKwTrigStepRp acc k = acc ++ expandKwTrigStepRp #[] k := by
      simpa using expandKwTrigStepRp_append acc #[] k
    rw [hstep, Array.append_assoc]

/-- `expandedKeywordTriggers` distributes over array concatenation (`a ++ b`). -/
theorem expandedKeywordTriggers_append_rp (a b : Array KeywordAbility) :
    expandedKeywordTriggers (a ++ b) =
      expandedKeywordTriggers a ++ expandedKeywordTriggers b := by
  rw [expandedKeywordTriggers_eq_foldl_rp, expandedKeywordTriggers_eq_foldl_rp,
    expandedKeywordTriggers_eq_foldl_rp, ← Array.foldl_toList, ← Array.foldl_toList,
    ← Array.foldl_toList, Array.toList_append, List.foldl_append]
  exact expandedKeywordTriggers_foldl_shift_rp b.toList _

/-- CR 702.23a,c: Pushing `.counted .rampage n` onto `ks` appends `rampageTrigger n` onto
`expandedKeywordTriggers ks`. -/
theorem expandedKeywordTriggers_push_rampage (ks : Array KeywordAbility) (n : Nat) :
    expandedKeywordTriggers (ks.push (.counted .rampage n)) =
      (expandedKeywordTriggers ks).push (KeywordAbility.rampageTrigger n) := by
  rw [Array.push_eq_append, expandedKeywordTriggers_append_rp,
    expandedKeywordTriggers_rampage_singleton]
  simp [KeywordAbility.expand, KeywordAbility.rampageTrigger, KeywordAbility.rampageBonus,
    KeywordAbility.rampageBeyondFirst, KeywordAbility.rampageBlockersCount]

/-- CR 702.23c: `expandedKeywordTriggers` on `k` identical instances of `Rampage n` produces
`k` copies of `rampageTrigger n`. -/
theorem expandedKeywordTriggers_rampage_replicate (k n : Nat) :
    expandedKeywordTriggers (Array.replicate k (.counted .rampage n)) =
      Array.replicate k (KeywordAbility.rampageTrigger n) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Array.replicate_succ, expandedKeywordTriggers_push_rampage, ih, Array.replicate_succ]

/-- CR 702.23a,c: `expandedKeywordTriggers` on any array of Rampage instances
`ns.map (.counted .rampage)` produces exactly `ns.map rampageTrigger` (preserving order,
multiplicity, mixed values, and `Rampage 0`). -/
theorem expandedKeywordTriggers_rampage_map (ns : Array Nat) :
    expandedKeywordTriggers (ns.map (KeywordAbility.counted .rampage)) =
      ns.map KeywordAbility.rampageTrigger := by
  suffices ∀ (xs : List Nat),
      expandedKeywordTriggers (xs.toArray.map (KeywordAbility.counted .rampage)) =
        xs.toArray.map KeywordAbility.rampageTrigger by
    simpa using this ns.toList
  intro xs
  induction xs with
  | nil => simp [expandedKeywordTriggers]
  | cons n rest ih =>
    have hsplit : (n :: rest).toArray = #[n] ++ rest.toArray := by simp
    rw [hsplit, Array.map_append, expandedKeywordTriggers_append_rp, ih, Array.map_append]
    congr 1
    simp [expandedKeywordTriggers, KeywordAbility.expand, KeywordAbility.rampageTrigger,
      KeywordAbility.rampageBonus, KeywordAbility.rampageBeyondFirst,
      KeywordAbility.rampageBlockersCount]

private theorem expand_nonRampage_rampageTriggerVal?_empty (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .rampage n) :
    (KeywordAbility.expand k).triggeredAbilities.filterMap KeywordAbility.rampageTriggerVal? =
      #[] := by
  cases k with
  | simple sk =>
    cases sk with
    | mechanic mk =>
      cases mk <;> rfl
    | playtest pk =>
      cases pk <;> rfl
    | _ => rfl
  | counted ck n =>
    cases ck with
    | rampage => exact absurd rfl (hnon n)
    | _ => rfl
  | mayhem cost =>
    dsimp only [KeywordAbility.expand]
    split <;> rfl
  | playtest pk =>
    cases pk <;> rfl
  | _ => rfl

private theorem expandKwTrigStepRp_empty_nonRampage (k : KeywordAbility)
    (hnon : ∀ n, k ≠ .counted .rampage n) :
    (expandKwTrigStepRp #[] k).filterMap KeywordAbility.rampageTriggerVal? = #[] := by
  have h : expandKwTrigStepRp #[] k = #[] ∨
      expandKwTrigStepRp #[] k = (KeywordAbility.expand k).triggeredAbilities := by
    unfold expandKwTrigStepRp
    split <;> first | exact Or.inl rfl | exact Or.inr Array.empty_append
  rcases h with h0 | h1
  · rw [h0]; rfl
  · rw [h1]; exact expand_nonRampage_rampageTriggerVal?_empty k hnon

/-- CR 702.23a,c: Across ANY keyword array `ks` (containing Rampage alongside arbitrary other
keywords), filtering `expandedKeywordTriggers ks` by `rampageTriggerVal?` recovers the exact
`KeywordAbility.rampageValues ks` array in order and multiplicity. -/
theorem expandedKeywordTriggers_filterMap_rampageTriggerVal? (ks : Array KeywordAbility) :
    (expandedKeywordTriggers ks).filterMap KeywordAbility.rampageTriggerVal? =
      KeywordAbility.rampageValues ks := by
  suffices ∀ (xs : List KeywordAbility),
      (expandedKeywordTriggers xs.toArray).filterMap KeywordAbility.rampageTriggerVal? =
        KeywordAbility.rampageValues xs.toArray by
    simpa using this ks.toList
  intro xs
  induction xs with
  | nil => rfl
  | cons k rest ih =>
    have hsplit : (k :: rest).toArray = #[k] ++ rest.toArray := by simp
    rw [hsplit, expandedKeywordTriggers_append_rp, rampageValues_append]
    have hfmApp : ∀ (u v : Array TriggeredAbility),
        (u ++ v).filterMap KeywordAbility.rampageTriggerVal? =
          u.filterMap KeywordAbility.rampageTriggerVal? ++
            v.filterMap KeywordAbility.rampageTriggerVal? := fun u v => by
      apply Array.ext'
      simp
    rw [hfmApp, ih]
    congr 1
    have hsingle : expandedKeywordTriggers #[k] = expandKwTrigStepRp #[] k := by
      rw [expandedKeywordTriggers_eq_foldl_rp]
      rfl
    rw [hsingle]
    by_cases hrp : ∃ n, k = .counted .rampage n
    · rcases hrp with ⟨n, rfl⟩
      have h1 : expandKwTrigStepRp #[] (.counted .rampage n) =
          #[KeywordAbility.rampageTrigger n] := rfl
      rw [h1]
      apply Array.ext'
      simp [KeywordAbility.rampageTriggerVal?_rampageTrigger, KeywordAbility.rampageValues]
    · have hnon : ∀ n, k ≠ .counted .rampage n := fun n heq => hrp ⟨n, heq⟩
      have hv : KeywordAbility.rampageValues #[k] = #[] := by
        have h := rampageValues_push #[] k
        cases k with
        | counted ck n =>
          cases ck with
          | rampage => exact absurd rfl (hnon n)
          | _ => exact h
        | _ => exact h
      rw [hv]
      exact expandKwTrigStepRp_empty_nonRampage k hnon

/-- CR 702.23a: If `KeywordAbility.counted .rampage n ∈ ks`, then
`rampageTrigger n ∈ expandedKeywordTriggers ks`. -/
theorem mem_expandedKeywordTriggers_rampage_of_mem {ks : Array KeywordAbility} {n : Nat}
    (hmem : KeywordAbility.counted .rampage n ∈ ks) :
    KeywordAbility.rampageTrigger n ∈ expandedKeywordTriggers ks := by
  have hval : n ∈ KeywordAbility.rampageValues ks := by
    rw [← Array.mem_toList_iff, rampageValues_eq_toList_filterMap]
    exact List.mem_filterMap.mpr ⟨.counted .rampage n, Array.mem_toList_iff.mpr hmem, rfl⟩
  rw [← expandedKeywordTriggers_filterMap_rampageTriggerVal?, ← Array.mem_toList_iff,
    Array.toList_filterMap] at hval
  rcases List.mem_filterMap.mp hval with ⟨tr, htr, htv⟩
  rw [(KeywordAbility.rampageTriggerVal?_eq_some_iff tr n).mp htv] at htr
  exact Array.mem_toList_iff.mp htr

/-- `resolveProtectionKeywords` preserves the exact `rampageValues` of `ks` (only resolving
source-bound `.protection` and `.hexproof` variants). -/
theorem resolveProtectionKeywords_rampageValues (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.rampageValues (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.rampageValues ks := by
  unfold resolveProtectionKeywords
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List KeywordAbility) (acc : Array KeywordAbility),
      KeywordAbility.rampageValues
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
        KeywordAbility.rampageValues acc ++ (xs.filterMap rampageVal?).toArray by
    have h := this ks.toList #[]
    have hemp : KeywordAbility.rampageValues #[] = #[] := rfl
    rw [hemp, Array.empty_append, ← rampageValues_eq_toList_filterMap] at h
    exact h.trans Array.toArray_toList
  intro xs
  induction xs with
  | nil => intro acc; simp
  | cons k rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hcolorFold : ∀ (cs : List Color) (cmdCI : ColorSet) (a : Array KeywordAbility),
        KeywordAbility.rampageValues
          (cs.foldl (fun a c =>
            if cmdCI.contains c then a else a.push (.protection (.color (.literal c)))) a) =
          KeywordAbility.rampageValues a := by
      intro cs cmdCI
      induction cs with
      | nil => intro a; rfl
      | cons c rs ihc =>
        intro a
        simp only [List.foldl_cons]
        rw [ihc]
        split
        · rfl
        · rw [rampageValues_push]
    rw [ih]
    split
    · cases src.status.chosenCardType with
      | some t => dsimp only; rw [rampageValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [rampageValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [rampageValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [rampageValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [rampageValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [rampageValues_push]; rfl)
    · cases cmdId? with
      | some cmdCI => dsimp only; rw [hcolorFold]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [rampageValues_push]; rfl)
    · cases src.status.chosenColor with
      | some c => dsimp only; rw [rampageValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [rampageValues_push]; rfl)
    · cases src.status.chosenCreatureType with
      | some ty => dsimp only; rw [rampageValues_push]; rfl
      | none => dsimp only; split <;> first | rfl | (rw [rampageValues_push]; rfl)
    · cases k with
      | counted ck n =>
        cases ck with
        | rampage =>
          rw [rampageValues_push]
          apply Array.ext'
          simp [rampageVal?]
        | _ =>
          rw [rampageValues_push]
          rfl
      | _ =>
        rw [rampageValues_push]
        rfl

/-- `resolveProtectionKeywords` preserves `KeywordAbility.rampageCount`. -/
theorem resolveProtectionKeywords_rampageCount (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.rampageCount (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.rampageCount ks := by
  rw [KeywordAbility.rampageCount_eq_rampageValues_size,
    KeywordAbility.rampageCount_eq_rampageValues_size,
    resolveProtectionKeywords_rampageValues src ks dropUnchosen cmdId?]

/-- `resolveProtectionKeywords` preserves `KeywordAbility.hasRampage`. -/
theorem resolveProtectionKeywords_hasRampage (src : GameObject) (ks : Array KeywordAbility)
    (dropUnchosen : Bool) (cmdId? : Option ColorSet := none) :
    KeywordAbility.hasRampage (resolveProtectionKeywords src ks dropUnchosen cmdId?) =
      KeywordAbility.hasRampage ks := by
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.rampageCount_pos_iff, ← KeywordAbility.rampageCount_pos_iff,
    resolveProtectionKeywords_rampageCount src ks dropUnchosen cmdId?]

/-- CR 113.7a / 702.23a,c: On an LKI snapshot, `baseKeywordsWithCounters` preserves the exact
`rampageValues` of `o.printed.keywords`. -/
theorem baseKeywordsWithCounters_lki_rampageValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    KeywordAbility.rampageValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.rampageValues o.printed.keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, ↓reduceIte]
  exact resolveProtectionKeywords_rampageValues o o.printed.keywords false

/-- CR 708.2a / 122.1b / 702.23a: A face-down non-LKI object's `baseKeywordsWithCounters`
never has Rampage (face-down masking hides printed Rampage and no keyword counter grants it). -/
theorem baseKeywordsWithCounters_faceDown_rampageValues_empty (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.rampageValues (g.baseKeywordsWithCounters o) = #[] := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  exact keywordCounterAbilities_rampageValues_empty o

/-- CR 708.2a / 122.1b / 702.23a: A face-down non-LKI object's `baseKeywordsWithCounters` has
`hasRampage = false` and `rampageCount = 0`. -/
theorem baseKeywordsWithCounters_faceDown_no_rampage (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = true) :
    KeywordAbility.hasRampage (g.baseKeywordsWithCounters o) = false ∧
    KeywordAbility.rampageCount (g.baseKeywordsWithCounters o) = 0 := by
  have hempty := baseKeywordsWithCounters_faceDown_rampageValues_empty g o hlki hfd
  have hcnt : KeywordAbility.rampageCount (g.baseKeywordsWithCounters o) = 0 := by
    rw [KeywordAbility.rampageCount_eq_rampageValues_size, hempty]; rfl
  refine ⟨?_, hcnt⟩
  apply Bool.eq_false_iff.mpr
  intro h
  have hpos := (KeywordAbility.rampageCount_pos_iff _).mpr h
  omega

/-- CR 613.1a,c / 122.1b / 702.23a,c: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves the exact `rampageValues` of its Layer-1 base card `(g.baseCard o).keywords`
(invariant under Layer-3 text changes). -/
theorem baseKeywordsWithCounters_faceUp_rampageValues (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.rampageValues (g.baseKeywordsWithCounters o) =
      KeywordAbility.rampageValues (g.baseCard o).keywords := by
  unfold baseKeywordsWithCounters
  simp only [hlki, hfd, Bool.false_eq_true, ↓reduceIte]
  rw [KeywordAbility.rampageValues_merge, resolveProtectionKeywords_rampageValues,
    keywordCounterAbilities_rampageValues_empty, Array.append_empty]
  split
  · rfl
  · exact KeywordAbility.rampageValues_applyTextChanges (g.evalLayer3 o) (g.baseCard o).keywords

/-- CR 613.1a,c / 122.1b / 702.23c: A face-up non-LKI object's `baseKeywordsWithCounters`
preserves `rampageCount` and `hasRampage` of `(g.baseCard o).keywords`. -/
theorem baseKeywordsWithCounters_faceUp_rampageCount_and_has (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = false) (hfd : isFaceDownMasked o = false) :
    KeywordAbility.rampageCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.rampageCount (g.baseCard o).keywords ∧
    KeywordAbility.hasRampage (g.baseKeywordsWithCounters o) =
      KeywordAbility.hasRampage (g.baseCard o).keywords := by
  have hvals := baseKeywordsWithCounters_faceUp_rampageValues g o hlki hfd
  have hcnt : KeywordAbility.rampageCount (g.baseKeywordsWithCounters o) =
      KeywordAbility.rampageCount (g.baseCard o).keywords := by
    rw [KeywordAbility.rampageCount_eq_rampageValues_size,
      KeywordAbility.rampageCount_eq_rampageValues_size, hvals]
  refine ⟨hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.rampageCount_pos_iff, ← KeywordAbility.rampageCount_pos_iff, hcnt]

/-- CR 113.7a / 702.23a,c: On an LKI snapshot, `Game.rampageValues` evaluates directly to
`KeywordAbility.rampageValues o.printed.keywords`. -/
theorem rampageValues_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.rampageValues o = KeywordAbility.rampageValues o.printed.keywords := by
  unfold rampageValues currentKeywords evalLayer6Aux evalLayer6Step evalLayer6LkiSnapshot
  simp only [hlki, ↓reduceIte, reduceCtorEq]
  exact resolveProtectionKeywords_rampageValues o o.printed.keywords false

/-- CR 113.7a / 702.23a,c: On an LKI snapshot, `Game.hasRampage` and `Game.rampageCount`
evaluate directly to `o.printed.keywords`. -/
theorem hasRampage_and_count_lkiSnapshot (g : Game) (o : GameObject)
    (hlki : o.isLkiSnapshot = true) :
    g.hasRampage o = KeywordAbility.hasRampage o.printed.keywords ∧
    g.rampageCount o = KeywordAbility.rampageCount o.printed.keywords := by
  have hcnt : g.rampageCount o = KeywordAbility.rampageCount o.printed.keywords := by
    unfold rampageCount
    rw [KeywordAbility.rampageCount_eq_rampageValues_size,
      KeywordAbility.rampageCount_eq_rampageValues_size]
    exact congrArg Array.size (rampageValues_lkiSnapshot g o hlki)
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasRampage
  rw [← KeywordAbility.rampageCount_pos_iff, ← KeywordAbility.rampageCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 113.7a / 702.23a,c: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `rampageValues`. -/
theorem rampageValues_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.rampageValues (lkiEventObjectAsGameObject eo) =
      KeywordAbility.rampageValues eo.keywords := by
  have hlki : (lkiEventObjectAsGameObject eo).isLkiSnapshot = true := rfl
  rw [rampageValues_lkiSnapshot g _ hlki]
  unfold lkiEventObjectAsGameObject
  dsimp only
  have hpush : ∀ ks, KeywordAbility.rampageValues
      (if (decide (eo.toxic > 0) && KeywordAbility.toxicTotal ks == 0) = true
       then ks.push (.toxic eo.toxic) else ks) = KeywordAbility.rampageValues ks := fun ks => by
    split
    · rw [rampageValues_push]
    · rfl
  split
  · have hch : KeywordAbility.rampageValues #[Keyword.changeling] = #[] := rfl
    rw [hpush, KeywordAbility.rampageValues_merge, hch, Array.append_empty]
  · exact hpush eo.keywords

/-- CR 113.7a / 702.23a,c: Converting an `EventObject` snapshot `eo` via
`lkiEventObjectAsGameObject` preserves `hasRampage` and `rampageCount`. -/
theorem hasRampage_and_count_lkiEventObjectAsGameObject (g : Game) (eo : EventObject) :
    g.hasRampage (lkiEventObjectAsGameObject eo) = KeywordAbility.hasRampage eo.keywords ∧
    g.rampageCount (lkiEventObjectAsGameObject eo) = KeywordAbility.rampageCount eo.keywords := by
  have hvals := rampageValues_lkiEventObjectAsGameObject g eo
  have hcnt : g.rampageCount (lkiEventObjectAsGameObject eo) =
      KeywordAbility.rampageCount eo.keywords := by
    unfold rampageCount
    rw [KeywordAbility.rampageCount_eq_rampageValues_size,
      KeywordAbility.rampageCount_eq_rampageValues_size]
    exact congrArg Array.size hvals
  refine ⟨?_, hcnt⟩
  apply Bool.eq_iff_iff.mpr
  unfold hasRampage
  rw [← KeywordAbility.rampageCount_pos_iff, ← KeywordAbility.rampageCount_pos_iff]
  exact hcnt ▸ Iff.rfl

/-- CR 708.2a / 305.7 / 613.1f: When an object is face-down masked or stripped by a Layer-4
basic-land-type change, `mkLayer6InitState` starts with no printed Rampage (`rampageValues = #[]`,
`hasRampage = false`, `rampageCount = 0`) and `retainsBase = false`. -/
theorem mkLayer6InitState_masked_no_rampage (mode : Layer6Mode) (trackKw : Bool)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.rampageValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = #[] ∧
    KeywordAbility.hasRampage
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = false ∧
    KeywordAbility.rampageCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).kw = 0 ∧
    (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        true initBaseTs).retainsBase = false := by
  simp [mkLayer6InitState, KeywordAbility.rampageValues, KeywordAbility.hasRampage,
    KeywordAbility.rampageCount]

/-- CR 613.1a,c,f / 702.23a,c: For any unmasked, unstripped object, `mkLayer6InitState`
preserves the exact `rampageValues`, `rampageCount`, and `hasRampage` of `bc.keywords`
whenever tracking keywords (invariant under Layer-3 text changes). -/
theorem mkLayer6InitState_faceUp_rampage (mode : Layer6Mode)
    (trackKw : Bool) (hnotStat : ¬(mode = .statics ∧ trackKw = false))
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility) (mappedOwnStatics : Array StaticAbility)
    (initBaseTs : Nat × Nat) :
    KeywordAbility.rampageValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.rampageValues bc.keywords ∧
    KeywordAbility.rampageCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.rampageCount bc.keywords ∧
    KeywordAbility.hasRampage
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.hasRampage bc.keywords := by
  have hvals : KeywordAbility.rampageValues
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.rampageValues bc.keywords := by
    unfold mkLayer6InitState
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hcond : (mode == .statics && !trackKw) = false := by
      cases mode <;> cases trackKw <;> first | rfl | exact absurd ⟨rfl, rfl⟩ hnotStat
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [resolveProtectionKeywords_rampageValues]
    split
    · rfl
    · exact KeywordAbility.rampageValues_applyTextChanges oTcs bc.keywords
  have hcnt : KeywordAbility.rampageCount
      (mkLayer6InitState mode trackKw o bc oTcs intrinsicLandMana mappedOwnStatics
        false initBaseTs).kw = KeywordAbility.rampageCount bc.keywords := by
    rw [KeywordAbility.rampageCount_eq_rampageValues_size,
      KeywordAbility.rampageCount_eq_rampageValues_size, hvals]
  refine ⟨hvals, hcnt, ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [← KeywordAbility.rampageCount_pos_iff, ← KeywordAbility.rampageCount_pos_iff, hcnt]

/-- CR 613.1f / 702.23a: `"loses all abilities"` (`AbilityRemoval.all`) strips all Rampage
instances, all triggers, and `retainsBase`. -/
theorem applyLayer6Removal_all_no_rampage (trackKw isOnBf : Bool) (st : Layer6State) :
    KeywordAbility.rampageValues (applyLayer6Removal trackKw isOnBf .all st).kw = #[] ∧
    KeywordAbility.hasRampage (applyLayer6Removal trackKw isOnBf .all st).kw = false ∧
    KeywordAbility.rampageCount (applyLayer6Removal trackKw isOnBf .all st).kw = 0 ∧
    (applyLayer6Removal trackKw isOnBf .all st).triggers = #[] ∧
    (applyLayer6Removal trackKw isOnBf .all st).retainsBase = false := by
  simp [applyLayer6Removal, KeywordAbility.rampageValues, KeywordAbility.hasRampage,
    KeywordAbility.rampageCount]

private theorem rampageVal?_eq_some_iff (k : KeywordAbility) (n : Nat) :
    rampageVal? k = some n ↔ k = .counted .rampage n := by
  cases k with
  | counted ck m =>
    cases ck with
    | rampage =>
      simp only [rampageVal?, Option.some.injEq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .rampage) h,
        fun h => (KeywordAbility.counted.inj h).2⟩
    | _ => exact ⟨fun h => by simp [rampageVal?] at h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => by simp [rampageVal?] at h, fun h => nomatch h⟩

private theorem filter_rampageValues_eq (ks : Array KeywordAbility)
    (p : KeywordAbility → Bool) :
    KeywordAbility.rampageValues (ks.filter p) =
      (KeywordAbility.rampageValues ks).filter (fun n => p (.counted .rampage n)) := by
  apply Array.ext'
  rw [rampageValues_eq_toList_filterMap, Array.toList_filter, Array.toList_filter,
    rampageValues_eq_toList_filterMap]
  induction ks.toList with
  | nil => rfl
  | cons k rest ih =>
    simp only [List.filter_cons]
    cases hrv : rampageVal? k with
    | none =>
      cases hp : p k <;> simp [hrv, ih]
    | some n =>
      have hk : k = .counted .rampage n := (rampageVal?_eq_some_iff k n).mp hrv
      subst hk
      cases hp : p (.counted .rampage n) <;> simp [hrv, hp, ih]

/-- CR 613.1f / 702.23a: `"loses indestructible"` leaves Rampage completely untouched. -/
theorem applyLayer6Removal_loseIndestructible_preserves_rampage (trackKw isOnBf : Bool)
    (st : Layer6State) :
    KeywordAbility.rampageValues
        (applyLayer6Removal trackKw isOnBf .loseIndestructible st).kw =
      KeywordAbility.rampageValues st.kw := by
  unfold applyLayer6Removal
  dsimp only
  split
  · rw [filter_rampageValues_eq]
    have htrue : (fun n : Nat => (KeywordAbility.counted .rampage n != Keyword.indestructible)) =
        (fun _ => true) := by
      funext _; rfl
    rw [htrue]
    simp
  · rfl

private theorem rampage_beq_keyword_iff (n : Nat) (k : KeywordAbility) :
    (KeywordAbility.counted .rampage n == k) = true ↔ k = .counted .rampage n := by
  cases k with
  | counted ck m =>
    cases ck with
    | rampage =>
      change (true && (n == m)) = true ↔
        KeywordAbility.counted .rampage m = .counted .rampage n
      rw [Bool.true_and, beq_iff_eq]
      exact ⟨fun h => congrArg (KeywordAbility.counted .rampage) h.symm,
        fun h => (KeywordAbility.counted.inj h).2.symm⟩
    | _ =>
      exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ => exact ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩

private theorem array_contains_rampage_iff (ks : Array KeywordAbility) (n : Nat) :
    ks.contains (.counted .rampage n) = true ↔ KeywordAbility.counted .rampage n ∈ ks := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, hbeq⟩
    rw [(rampage_beq_keyword_iff n k).mp hbeq] at hk
    exact Array.mem_toList_iff.mp hk
  · intro hmem
    exact ⟨.counted .rampage n, Array.mem_toList_iff.mpr hmem,
      (rampage_beq_keyword_iff n (.counted .rampage n)).mpr rfl⟩

/-- CR 613.1f / 702.23a,c: `"loses [keywords]"` (with `trackKw = true`) removes exactly those
`Rampage n` instances whose `.counted .rampage n` appears in `ks`, preserving all other
`Rampage m` instances (`m ≠ n`) intact. -/
theorem applyLayer6Removal_loseKeywords_rampageValues (isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State) :
    KeywordAbility.rampageValues
        (applyLayer6Removal true isOnBf (.loseKeywords ks) st).kw =
      (KeywordAbility.rampageValues st.kw).filter
        (fun n => !ks.contains (.counted .rampage n)) := by
  unfold applyLayer6Removal
  simp only [↓reduceIte]
  rw [filter_rampageValues_eq]
  congr 1
  funext n
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true, array_contains_rampage_iff]
  constructor
  · rintro ⟨r, hr, hmatch⟩
    have heq : r = .counted .rampage n := by
      cases r with
      | counted ck m =>
        change ((ck == CountedKeyword.rampage) && (m == n)) = true at hmatch
        rw [Bool.and_eq_true, countedKeyword_beq_rampage_iff, beq_iff_eq] at hmatch
        rcases hmatch with ⟨rfl, rfl⟩
        rfl
      | hexproof q? =>
        cases q? <;> exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    subst heq
    exact Array.mem_toList_iff.mp hr
  · intro hmem
    refine ⟨.counted .rampage n, Array.mem_toList_iff.mpr hmem, ?_⟩
    change ((CountedKeyword.rampage == CountedKeyword.rampage) && (n == n)) = true
    rw [Bool.and_eq_true, countedKeyword_beq_rampage_iff, beq_iff_eq]
    exact ⟨rfl, rfl⟩

/-- CR 613.1f / 702.23a: `"loses [keywords]"` leaves Rampage completely untouched whenever `ks`
contains no Rampage keyword. -/
theorem applyLayer6Removal_loseKeywords_preserves_rampage (trackKw isOnBf : Bool)
    (ks : Array KeywordAbility) (st : Layer6State)
    (hno : KeywordAbility.hasRampage ks = false) :
    KeywordAbility.rampageValues
        (applyLayer6Removal trackKw isOnBf (.loseKeywords ks) st).kw =
      KeywordAbility.rampageValues st.kw := by
  cases trackKw with
  | false => rfl
  | true =>
    rw [applyLayer6Removal_loseKeywords_rampageValues]
    have hkeep : ∀ n, (!ks.contains (.counted .rampage n)) = true := fun n => by
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hmem
      have hhas : KeywordAbility.hasRampage ks = true :=
        (KeywordAbility.hasRampage_iff_exists_mem ks).mpr
          ⟨n, (array_contains_rampage_iff ks n).mp hmem⟩
      rw [hhas] at hno
      exact Bool.noConfusion hno
    have hfn : (fun n => !ks.contains (.counted .rampage n)) = (fun _ => true) := funext hkeep
    rw [hfn]
    simp

/-- CR 613.1f / 702.23c: Layer-6 ability removals never increase the count of Rampage instances. -/
theorem applyLayer6Removal_rampageCount_le (trackKw isOnBf : Bool)
    (rem : AbilityRemoval) (st : Layer6State) :
    KeywordAbility.rampageCount (applyLayer6Removal trackKw isOnBf rem st).kw ≤
      KeywordAbility.rampageCount st.kw := by
  cases rem with
  | none => exact Nat.le_refl _
  | all => simp [applyLayer6Removal, KeywordAbility.rampageCount]
  | loseIndestructible =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_rampageCount_le st.kw _
    · exact Nat.le_refl _
  | loseKeywords ks =>
    unfold applyLayer6Removal
    dsimp only
    split
    · exact array_filter_rampageCount_le st.kw _
    · exact Nat.le_refl _

/-- CR 613.1f / 702.23a: Any Layer-6 entry whose `addKw` contains Rampage grants Rampage to the
resulting `Layer6State` (across `.keywords`, `.statics`, and `.full` modes with `trackKw = true`). -/
theorem applyLayer6Entry_hasRampage_of_addRampage (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hadd : KeywordAbility.hasRampage e.addKw = true) :
    KeywordAbility.hasRampage (applyLayer6Entry mode true isOnBf tsOf cur e).kw = true := by
  unfold applyLayer6Entry
  cases mode <;> simp only [↓reduceIte] <;>
    exact (KeywordAbility.merge_hasRampage_iff _ _).mpr (Or.inr hadd)

/-- CR 613.1f / 702.23c: Applying a non-removing Layer-6 entry (`e.rem = .none`) with
`trackKw = true` appends `e.addKw`'s `rampageValues` cumulatively onto `cur.kw` and adds
their `rampageCount`s. -/
theorem applyLayer6Entry_rampage_of_no_removal (mode : Layer6Mode)
    (isOnBf : Bool) (tsOf : Layer6UnifiedEntry → Nat × Nat) (cur : Layer6State)
    (e : Layer6UnifiedEntry) (hrem : e.rem = .none) :
    KeywordAbility.rampageValues (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.rampageValues cur.kw ++ KeywordAbility.rampageValues e.addKw ∧
    KeywordAbility.rampageCount (applyLayer6Entry mode true isOnBf tsOf cur e).kw =
      KeywordAbility.rampageCount cur.kw + KeywordAbility.rampageCount e.addKw := by
  unfold applyLayer6Entry
  have hr : applyLayer6Removal true isOnBf e.rem cur = cur := by rw [hrem]; rfl
  cases mode <;> simp only [hr, ↓reduceIte] <;>
    exact ⟨KeywordAbility.rampageValues_merge cur.kw e.addKw,
      KeywordAbility.rampageCount_merge cur.kw e.addKw⟩

/-- CR 101.2 / 613.1f / 702.23c: `finalizeLayer6State` (including CR 101.2 `cantHaveKeywords`
filtering on the battlefield) never increases the count of Rampage instances. -/
theorem finalizeLayer6State_rampageCount_le (g : Game) (mode : Layer6Mode)
    (trackKw : Bool) (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    KeywordAbility.rampageCount
      (finalizeLayer6State g mode trackKw o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
      KeywordAbility.rampageCount st.kw := by
  unfold finalizeLayer6State
  extract_lets forbidden st'
  have hst' : KeywordAbility.rampageCount st'.kw ≤ KeywordAbility.rampageCount st.kw := by
    dsimp only [st']
    split
    · split
      · exact Nat.le_refl _
      · exact applyLayer6Removal_rampageCount_le true true _ st
    · exact Nat.le_refl _
  clear_value st'
  cases mode <;> cases trackKw <;> exact hst'

/-- CR 101.2 / 613.1f / 702.23a,c: In `.full` mode, `finalizeLayer6State` preserves every
unforbidden Rampage instance `n` in `st.kw` as a `rampageTrigger n` in the finalized `triggers`
array (with exact multiplicity from `expandedKeywordTriggers`), while stripping any `Rampage n`
forbidden by `cantHaveKeywords`. -/
theorem finalizeLayer6State_full_rampage_triggers (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    ∀ n, KeywordAbility.counted .rampage n ∈ fin.kw →
      KeywordAbility.rampageTrigger n ∈ fin.triggers := by
  intro fin n hmem
  have hfin : fin = finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st := rfl
  rw [hfin] at hmem ⊢
  unfold finalizeLayer6State at hmem ⊢
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte] at hmem ⊢
  have hkw : KeywordAbility.rampageTrigger n ∈ expandedKeywordTriggers _ :=
    mem_expandedKeywordTriggers_rampage_of_mem hmem
  simp only [Array.mem_append]
  exact Or.inl (Or.inr (Or.inl (Or.inl hkw)))

/-- CR 702.23a,c / 613.1f: In `.full` mode, the number of `rampageTrigger` entries in the
finalized `triggers` array is always at least `KeywordAbility.rampageCount fin.kw` (one separate
`rampageTrigger n` per finalized `Rampage n` instance). -/
theorem finalizeLayer6State_full_rampageTriggerVals_ge (g : Game)
    (o : GameObject) (bc : CardDef) (oTcs : Array TextChange)
    (intrinsicLandMana : Array ActivatedAbility)
    (peerStaticsOf? : Option (GameObject → Array StaticAbility))
    (st : Layer6State) :
    let fin := finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st
    KeywordAbility.rampageCount fin.kw ≤
      (fin.triggers.filterMap KeywordAbility.rampageTriggerVal?).size := by
  intro fin
  change KeywordAbility.rampageCount
      (finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).kw ≤
    ((finalizeLayer6State g .full true o bc oTcs intrinsicLandMana peerStaticsOf? st).triggers.filterMap
      KeywordAbility.rampageTriggerVal?).size
  unfold finalizeLayer6State
  have hfull1 : (Layer6Mode.full == .statics && !true) = false := rfl
  have hfull2 : (Layer6Mode.full != .full) = false := rfl
  simp only [hfull1, hfull2, Bool.false_eq_true, ↓reduceIte]
  have hfmApp : ∀ (u v : Array TriggeredAbility),
      ((u ++ v).filterMap KeywordAbility.rampageTriggerVal?).size =
        (u.filterMap KeywordAbility.rampageTriggerVal?).size +
          (v.filterMap KeywordAbility.rampageTriggerVal?).size := fun u v => by
    have h : (u ++ v).filterMap KeywordAbility.rampageTriggerVal? =
        u.filterMap KeywordAbility.rampageTriggerVal? ++
          v.filterMap KeywordAbility.rampageTriggerVal? := by
      apply Array.ext'
      simp
    rw [h, Array.size_append]
  repeat rw [hfmApp]
  rw [expandedKeywordTriggers_filterMap_rampageTriggerVal?,
    ← KeywordAbility.rampageCount_eq_rampageValues_size]
  omega

/-- CR 613.1f / 702.23a: `evalLayer6Fast` and `evalLayer6` agree on `KeywordAbility.hasRampage`. -/
theorem evalLayer6Fast_hasRampage_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasRampage (g.evalLayer6Fast o).kw =
      KeywordAbility.hasRampage (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.hasRampage (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.23a,c: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.rampageValues`. -/
theorem evalLayer6Fast_rampageValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageValues (g.evalLayer6Fast o).kw =
      KeywordAbility.rampageValues (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.rampageValues (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.23c: `evalLayer6Fast` and `evalLayer6` agree on
`KeywordAbility.rampageCount`. -/
theorem evalLayer6Fast_rampageCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageCount (g.evalLayer6Fast o).kw =
      KeywordAbility.rampageCount (g.evalLayer6 o).kw :=
  congrArg KeywordAbility.rampageCount (g.evalLayer6Fast_kw o)

/-- CR 613.1f / 702.23a,c: `Game.triggeredAbilities g o` agrees with full Layer-6 evaluation
`(g.evalLayer6 o).triggers` (preserving all expanded Rampage triggers). -/
theorem triggeredAbilities_eq_evalLayer6_rampage (g : Game) (o : GameObject) :
    g.triggeredAbilities o = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

/-- CR 113.7a / 613.1f / 702.23a: `Game.snapshot g o` records the exact Layer-6 Rampage presence
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_hasRampage_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.hasRampage (g.snapshot o).keywords =
      KeywordAbility.hasRampage (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.23a: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Rampage presence. -/
theorem snapshot_hasRampage_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.hasRampage (g.snapshot o).keywords =
      KeywordAbility.hasRampage (g.evalLayer6 o).kw :=
  evalLayer6Fast_hasRampage_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.23a,c: `Game.snapshot g o` records the exact Layer-6 Rampage values
of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_rampageValues_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.rampageValues (g.snapshot o).keywords =
      KeywordAbility.rampageValues (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.23a,c: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Rampage values. -/
theorem snapshot_rampageValues_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageValues (g.snapshot o).keywords =
      KeywordAbility.rampageValues (g.evalLayer6 o).kw :=
  evalLayer6Fast_rampageValues_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.23c: `Game.snapshot g o` records the exact Layer-6 Rampage
multiplicity of `o` (`(g.evalLayer6Fast o).kw`). -/
theorem snapshot_rampageCount_eq_evalLayer6Fast (g : Game) (o : GameObject) :
    KeywordAbility.rampageCount (g.snapshot o).keywords =
      KeywordAbility.rampageCount (g.evalLayer6Fast o).kw := rfl

/-- CR 113.7a / 613.1f / 702.23c: `Game.snapshot g o` agrees with full Layer-6 evaluation
`g.evalLayer6 o` on Rampage multiplicity. -/
theorem snapshot_rampageCount_eq_evalLayer6 (g : Game) (o : GameObject) :
    KeywordAbility.rampageCount (g.snapshot o).keywords =
      KeywordAbility.rampageCount (g.evalLayer6 o).kw :=
  evalLayer6Fast_rampageCount_eq_evalLayer6 g o

/-- CR 113.7a / 613.1f / 702.23a,c: `Game.snapshot g o` records the exact Layer-6 triggered
abilities of `o` (agreeing with `g.evalLayer6 o`). -/
theorem snapshot_triggeredAbilities_eq_evalLayer6_rampage (g : Game) (o : GameObject) :
    (g.snapshot o).triggeredAbilities = (g.evalLayer6 o).triggers :=
  g.evalLayer6Fast_triggers o

end Game
end Mtg.Engine
