import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.TriggeredAbilities
import Mtg.Engine.Game.StateBasedActions
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesIncrementLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.191 Increment Trigger-Matching, Intervening-If, Resolution, Counter, Layer-7, Cleanup & SBA Proofs (`Mtg.Engine.Proofs.RulesIncrement`)

Re-exports `Mtg.Engine.Proofs.RulesIncrementLayer6` (CR 702.191a AST / `MechanicKeyword.increment` &
`SimpleKeyword.mechanic .increment` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `incrementTrigger` / `manaSpentInterest` / Layer-3 text-change
invariance, CR 702.191b cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with
`incrementCount`, CR 122.1b absence of increment keyword counters, and CR 613.1f Layer-6 / LKI /
face-down / snapshot consistency) and proves the full CR 702.191a–b runtime cast-trigger,
mana-spent tracking, CR 603.4 intervening-`"if"` evaluation (at both trigger time and resolution
time), stack queueing, resolution, counter placement & replacement, CR 702.191b / CR 603.4
multi-instance interaction, Layer 7c–7d P/T, CR 514.2 cleanup persistence, and CR 704.5q
annihilation semantics (`Game/Event/CastQueries.lean`, `Game/Event/TurnQueries.lean`,
`Game/Layers/EvalExprViews.lean`, `Game/Layers/EvalExprCore.lean`, `Game/Layers/EvalExpr.lean`,
`Game/Layers/Layer7.lean`, `Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/State/PlayerReducers.lean`, `Game/ResolutionEffects.lean`, `Game/TriggeredAbilities.lean`,
`Game/Interpreter/Permanent.lean`, `Game/State/PermanentReducers.lean`,
`Game/StateBasedActions.lean`):

- **CR 702.191a / CR 102.2–102.3 / CR 109.5 / CR 305.1 / CR 601.2i / CR 602.2 / CR 603.2 /
  CR 603.2c / CR 603.10 / CR 707.10 / CR 707.12 / CR 708.2 / CR 708.4 / CR 810.5
  (Disjunct flattening, `BatchEventMask`, caster filter & cast pattern matching)**:
  - `incrementTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), non-attack (`isAttackTrigger = false`,
    CR 508.3a) atomic pattern `.castSpell .you .anyObject`, with `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasCast`, and
    `(BatchEventMask.ofBatch batch hcl).hasCast = true` iff `batch` contains at least one
    `.rules (.cast (.spellCast _ _ _))` event—so spell copies (`StackObjectEvent.copied`,
    CR 707.10), land plays (`ZoneEvent.moved ... .playLand`, CR 305.1), ability activations
    (`CastEvent.abilityActivated`, CR 602.2), and token/object creation (`ZoneEvent.created`)
    never pass the batch mask.
  - Exact `matchTriggerPlayerFilter` evaluation of `PlayerFilter.you` to
    `g.stillInGame p && (p == srcCtrl)` (excluding opponents per CR 102.2–102.3, Two-Headed Giant
    teammates per CR 102.3 / 810.5, and departed players).
  - Exact `evalTriggerPred` evaluation of `ObjectPred.anyObject` to `true` (matching creature
    spells, noncreature spells, face-down Morph/Disguise spells per CR 708.2 / 708.4, and Bestow
    spells alike).
  - Exact `matchCastAndTargetPattern` and `matchAtomicPattern` characterizations on singleton and
    arbitrary batches under `.perOccurrence` grouping (CR 603.2c): every `spellCast` event by
    living `srcCtrl` from any zone (including cast card copies per CR 707.12) that passes the
    shared `!(spellSnap.name.isEmpty && !spellSnap.faceDown)` guard and is not an uncast stack copy
    (CR 707.10) produces one trigger hit with `cause = some castObj` and
    `causeController = some srcCtrl`; opponent/teammate spells, departed casters, uncast stack
    copies, and non-`spellCast` events produce `#[]`.
- **CR 702.191a / CR 107.1b / CR 603.4 / CR 608.2a / CR 608.2i / CR 707.10
  (Mana-spent tracking, signed stat evaluation & CR 603.4 / CR 608.2a intervening-`"if"` at trigger
  time and resolution time)**:
  - `EvalExpr.manaUnitsSpentOn` returns `#[]` for uncast stack copies (CR 707.10) and empty logs,
    accumulates exact `ManaUnit`s spent on `spellId` strictly before its `spellCast` event
    (`castEventBound`) independently of later events (including after the spell is countered,
    exiled, or bounced, supporting CR 608.2i resolution checks), and yields `0` for zero-mana spells.
  - Exact `EvalExpr.evalValueWith` characterizations for `.manaSpent .triggerSubject false`,
    `.objectStat .power .this`, and `.objectStat .toughness .this`, and exact
    `EvalExpr.evalConditionWith` characterization of `incrementInterveningIf` for live non-LKI
    sources: holds iff `g.isCreature src = true` and
    `(manaSpent > g.snapshotPower src ∨ manaSpent > g.snapshotToughness src)` (covering noncreature
    suppression, zero-mana spells vs. non-negative stats, signed negative stats per CR 107.1b,
    strictly-greater-than-power, and strictly-greater-than-toughness cases).
  - Trigger-time `Game.triggerConditionHolds` exact characterization on `incrementTrigger`
    (CR 603.4: fails to trigger when noncreature or when `manaSpent ≤ power ∧ manaSpent ≤ toughness`).
  - Stack queueing via `Game.applyTriggerQueueEvent` preserving `sourceId`, `triggerCauseId`, and
    `triggeredAbility = some incrementTrigger`.
  - Resolution-time `Game.triggerInterveningHolds` exact characterizations for both live stack
    spells AND departed/countered spells via `lastKnownBefore?` (CR 603.4 / CR 608.2a / CR 608.2i),
    plus explicit proofs
    that noncreature sources, sources pumped so `manaSpent ≤ power ∧ manaSpent ≤ toughness`, and
    phased-out sources without prior LKI return `false`, while stat-swapped sources still having
    `manaSpent > toughness` return `true`.
  - Exact `Game.applyTriggeredAbility` dispatch: skips `applyUnifiedAbility`, emits zero events,
    and logs `"{srcName}'s ability has no effect"` when `triggerInterveningHolds = false`, and
    dispatches directly to `applyUnifiedAbility` when `triggerInterveningHolds = true`.
- **CR 702.191a–b / CR 110.1 / CR 113.6 / CR 603.2d / CR 702.26b / CR 800.4d
  (Zone scope, trigger doubling, departed-controller suppression & phased-out exclusion)**:
  - `incrementTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6).
  - CR 603.2d `extraTriggerCopies` on `spellCast`: non-battlefield non-emblem sources receive `0`;
    attack-only and damage-only doublers contribute `0`; cast, cast-or-copy, event-agnostic
    permanent, and active `.gameRule (.extraTrigger source.id extra) d` doublers add `≥ extra`.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller left the game, and
    CR 110.1 / 702.26b `battlefield` excludes phased-out permanents.
- **CR 702.191a–b / CR 101.2 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 /
  CR 616.1 / CR 702.26b (Trigger resolution `execPermanent`, counter placement, prevention &
  replacements)**:
  - Exact `resolveLiveObjects` and `execPermanent` reductions on `incrementTrigger.effect.body`:
    no-ops cleanly with zero events when `sourceId = none`, departed (`findLiveSourceObject? = none`,
    CR 400.7), or not phased in on the battlefield (`isOnBattlefield = false`, CR 702.26b); on a
    live phased-in battlefield source, runs `addPlusOnePlusOneTo src 1` inside a single
    `withBatchReturn` batch without re-checking Increment or targeting (CR 113.7a / 115.10a).
  - `putCountersCore` / `addPlusOnePlusOneTo` contracts for CR 101.2 `cantHaveCountersPutOn`,
    clean CR 616.1 replacement scaling (`n' > 0`), interactive replacement pauses, and clean
    `recordCounterPutAndReconcile`.
- **CR 702.191a–b / CR 122.1a / CR 514.2 / CR 603.4 / CR 613.4c–d / CR 704.5q
  (Permanent counter reducers, multi-instance accumulation & CR 603.4 second-trigger re-check,
  Layer 7c–7d P/T, cleanup persistence & annihilation)**:
  - `applyPermanentCounterEvent` exact `+1/+1` increment, multi-instance foldl additivity,
    Layer 7c `+1/+1` counter P/T boost before Layer 7d P/T switch (`snapshotPT_increment_layer7c_7d`),
    CR 702.191b + CR 603.4 second-instance re-check theorems against `(p + 1, t + 1)` after the
    first trigger resolves, CR 514.2 cleanup persistence, and CR 704.5q `+1/+1` / `-1 / -1` counter
    annihilation.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdInc : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdInc : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdInc : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

namespace EvalExpr

private theorem evalValueWith_const_inc (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (k : Int) :
    evalValueWith ops g env (.const k) = k := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  rfl

/-- Evaluating `ObjectExpr.triggerSubject` when `ops.triggerSubjectObj? = some s` yields
`#[.live s]`. -/
theorem evalObjectsWith_triggerSubject_of_obj (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (s : GameObject) (hs : ops.triggerSubjectObj? = some s) :
    evalObjectsWith ops g env .triggerSubject = #[.live s] := by
  unfold evalObjectsWith defaultEvalFuel
  rw [evalObjectsFuel.eq_def]
  change resolveRefViewsWith ops g env .triggerSubject = #[.live s]
  unfold resolveRefViewsWith
  simp [hs]

/-- Evaluating `ObjectExpr.this` when `ops.sourceObj? = some src` yields `#[.live src]`. -/
theorem evalObjectsWith_this_of_obj (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (src : GameObject) (hsrc : ops.sourceObj? = some src) :
    evalObjectsWith ops g env .this = #[.live src] := by
  rw [evalObjectsWith_this]
  unfold resolveRefViewsWith
  simp [hsrc]

/-- CR 702.191a: Evaluating `ValueExpr.manaSpent .triggerSubject false` (total amount of mana
spent to cast the triggering spell, regardless of color or artifact source) when
`ops.triggerSubjectObj? = some spellObj` and `env.lookBackState? = none` yields
`Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size`. -/
theorem evalValueWith_manaSpent_triggerSubject (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (spellObj : GameObject)
    (hspell : ops.triggerSubjectObj? = some spellObj)
    (hlb : env.lookBackState? = none) :
    evalValueWith ops g env (.manaSpent .triggerSubject false) =
      Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
    (.manaSpent .triggerSubject false false)
    (evalObjectsFuel ops g env .triggerSubject 4095) = _
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hviews : evalObjectsFuel ops g env .triggerSubject 4095 = #[.live spellObj] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .triggerSubject = #[.live spellObj]
    unfold resolveRefViewsWith
    simp [hspell]
  rw [hst, hviews]
  unfold evalValueFromObjViews
  change Int.ofNat (#[] ++ manaUnitsSpentOn g.events spellObj.id).size =
    Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size
  simp

/-- CR 702.191a / CR 107.1b: Evaluating `ValueExpr.objectStat .power .this` on a live non-LKI
creature `src` (`g.isCreature src = true`, `src.isLkiSnapshot = false`) with
`ops.sourceObj? = some src`, `ops.ptOf? = some ptOf`, and `env.lookBackState? = none` yields
`(ptOf g src).1`. -/
theorem evalValueWith_objectStat_power_this (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (src : GameObject) (ptOf : Game → GameObject → Int × Int)
    (hsrc : ops.sourceObj? = some src)
    (hpt : ops.ptOf? = some ptOf)
    (hlb : env.lookBackState? = none)
    (hcrea : g.isCreature src = true)
    (hnotLki : src.isLkiSnapshot = false) :
    evalValueWith ops g env (.objectStat .power .this) = (ptOf g src).1 := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
    (.objectStat .power .this) (evalObjectsFuel ops g env .this 4095) = _
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hviews : evalObjectsFuel ops g env .this 4095 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith
    simp [hsrc]
  rw [hst, hviews]
  unfold evalValueFromObjViews
  change (viewStatWith? ops g (.live src) .power).getD 0 = (ptOf g src).1
  unfold viewStatWith?
  simp [hcrea, hnotLki, hpt]

/-- CR 702.191a / CR 107.1b: Evaluating `ValueExpr.objectStat .toughness .this` on a live non-LKI
creature `src` (`g.isCreature src = true`, `src.isLkiSnapshot = false`) with
`ops.sourceObj? = some src`, `ops.ptOf? = some ptOf`, and `env.lookBackState? = none` yields
`(ptOf g src).2`. -/
theorem evalValueWith_objectStat_toughness_this (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (src : GameObject) (ptOf : Game → GameObject → Int × Int)
    (hsrc : ops.sourceObj? = some src)
    (hpt : ops.ptOf? = some ptOf)
    (hlb : env.lookBackState? = none)
    (hcrea : g.isCreature src = true)
    (hnotLki : src.isLkiSnapshot = false) :
    evalValueWith ops g env (.objectStat .toughness .this) = (ptOf g src).2 := by
  unfold evalValueWith defaultEvalFuel
  rw [evalValueFuel.eq_def]
  change evalValueFromObjViews ops (boardState g env) env
    (.objectStat .toughness .this) (evalObjectsFuel ops g env .this 4095) = _
  have hst : boardState g env = g := by simp [boardState, hlb]
  have hviews : evalObjectsFuel ops g env .this 4095 = #[.live src] := by
    rw [evalObjectsFuel.eq_def]
    change resolveRefViewsWith ops g env .this = #[.live src]
    unfold resolveRefViewsWith
    simp [hsrc]
  rw [hst, hviews]
  unfold evalValueFromObjViews
  change (viewStatWith? ops g (.live src) .toughness).getD 0 = (ptOf g src).2
  unfold viewStatWith?
  simp [hcrea, hnotLki, hpt]

private theorem evalConditionWith_all_pair (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (c1 c2 : Condition) :
    evalConditionWith ops g env (.all #[c1, c2]) =
      (evalConditionWith ops g env c1 && evalConditionWith ops g env c2) := by
  rw [evalConditionWith.eq_def]
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [Array.all_eq_true_iff_forall_mem]
  simp only [Array.mem_attach, true_implies, Bool.and_eq_true]
  constructor
  · intro hall
    exact ⟨hall ⟨c1, by simp⟩, hall ⟨c2, by simp⟩⟩
  · rintro ⟨h1, h2⟩ ⟨c, hc⟩
    have hc' : c = c1 ∨ c = c2 := by simpa using hc
    rcases hc' with rfl | rfl
    · exact h1
    · exact h2

private theorem evalConditionWith_any_pair (ops : CharacteristicOps) (g : Game) (env : EvalEnv)
    (c1 c2 : Condition) :
    evalConditionWith ops g env (.any #[c1, c2]) =
      (evalConditionWith ops g env c1 || evalConditionWith ops g env c2) := by
  rw [evalConditionWith.eq_def]
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [← Array.any_toList, List.any_eq_true]
  simp only [Bool.or_eq_true]
  constructor
  · rintro ⟨⟨c, hc⟩, _, heval⟩
    have hc' : c = c1 ∨ c = c2 := by simpa using hc
    rcases hc' with rfl | rfl
    · exact Or.inl heval
    · exact Or.inr heval
  · intro h
    rcases h with h1 | h2
    · exact ⟨⟨c1, by simp⟩, Array.mem_toList_iff.mpr (Array.mem_attach _ _), h1⟩
    · exact ⟨⟨c2, by simp⟩, Array.mem_toList_iff.mpr (Array.mem_attach _ _), h2⟩

/-- Evaluating `Condition.forAll .this (.hasType .creature)` when `ops.sourceObj? = some src` and
`env.lookBackState? = none` reduces directly to `g.isCreature src`. -/
theorem evalConditionWith_forAll_this_isCreature (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (src : GameObject)
    (hsrc : ops.sourceObj? = some src)
    (hlb : env.lookBackState? = none) :
    evalConditionWith ops g env (.forAll .this (.hasType .creature)) = g.isCreature src := by
  rw [evalConditionWith.eq_def]
  dsimp only
  rw [evalObjectsWith_this_of_obj ops g env src hsrc]
  have hne : (#[ObjectView.live src]).isEmpty = false := rfl
  have hlt : decide ((#[ObjectView.live src]).size ≥ 2) = false := rfl
  simp only [hne, hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hall : (#[ObjectView.live src]).all
      (fun v => evalObjectPredWith ops g env v (.hasType .creature) {}) =
      evalObjectPredWith ops g env (.live src) (.hasType .creature) {} := by
    apply Bool.eq_iff_iff.mpr
    rw [Array.all_eq_true_iff_forall_mem]
    simp
  rw [hall]
  unfold evalObjectPredWith defaultEvalFuel
  rw [evalObjectPredFuel.eq_def]
  change (boardState g env).isCreature src = g.isCreature src
  simp [boardState, hlb]

/-- CR 702.191a / CR 107.1b / CR 603.4: Exact evaluation of `KeywordAbility.incrementInterveningIf`
for any live non-LKI source `src` and triggering spell `spellObj` under `ops` (covering both
trigger-time `triggerOps` and resolution-time `staticOps` with `snapshotPT`): returns `true` if
and only if `src` is a creature AND the total mana spent to cast `spellObj`
(`Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size`) is strictly greater than `src`'s signed
power OR strictly greater than `src`'s signed toughness. -/
theorem evalConditionWith_incrementInterveningIf_live (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (src spellObj : GameObject) (ptOf : Game → GameObject → Int × Int)
    (hsrc : ops.sourceObj? = some src)
    (hspell : ops.triggerSubjectObj? = some spellObj)
    (hpt : ops.ptOf? = some ptOf)
    (hlb : env.lookBackState? = none)
    (hnotLki : src.isLkiSnapshot = false) :
    evalConditionWith ops g env KeywordAbility.incrementInterveningIf =
      (g.isCreature src &&
        (decide (Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size > (ptOf g src).1) ||
         decide (Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size > (ptOf g src).2))) := by
  unfold KeywordAbility.incrementInterveningIf
  rw [evalConditionWith_all_pair, evalConditionWith_forAll_this_isCreature ops g env src hsrc hlb]
  cases hcrea : g.isCreature src with
  | false => rfl
  | true =>
    simp only [Bool.true_and]
    rw [evalConditionWith_any_pair]
    have hgtP : evalConditionWith ops g env
        (.cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this)) =
        decide (Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size > (ptOf g src).1) := by
      rw [evalConditionWith.eq_def]
      dsimp only [CmpOp.eval]
      rw [evalValueWith_manaSpent_triggerSubject ops g env spellObj hspell hlb,
        evalValueWith_objectStat_power_this ops g env src ptOf hsrc hpt hlb hcrea hnotLki]
    have hgtT : evalConditionWith ops g env
        (.cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)) =
        decide (Int.ofNat (manaUnitsSpentOn g.events spellObj.id).size > (ptOf g src).2) := by
      rw [evalConditionWith.eq_def]
      dsimp only [CmpOp.eval]
      rw [evalValueWith_manaSpent_triggerSubject ops g env spellObj hspell hlb,
        evalValueWith_objectStat_toughness_this ops g env src ptOf hsrc hpt hlb hcrea hnotLki]
    rw [hgtP, hgtT]

/-- CR 702.191a / CR 603.4: When `src` is NOT a creature (`g.isCreature src = false`, e.g., an
uncrewed Vehicle or de-animated permanent), `incrementInterveningIf` evaluates to `false`
regardless of the triggering spell or mana spent. -/
theorem evalConditionWith_incrementInterveningIf_noncreature (ops : CharacteristicOps) (g : Game)
    (env : EvalEnv) (src : GameObject)
    (hsrc : ops.sourceObj? = some src)
    (hlb : env.lookBackState? = none)
    (hnotCrea : g.isCreature src = false) :
    evalConditionWith ops g env KeywordAbility.incrementInterveningIf = false := by
  unfold KeywordAbility.incrementInterveningIf
  rw [evalConditionWith_all_pair, evalConditionWith_forAll_this_isCreature ops g env src hsrc hlb,
    hnotCrea]
  rfl

/-! ### Mana-Spent Event Accumulation (`EvalExpr.manaUnitsSpentOn`) -/

/-- CR 707.10 / CR 702.191a: An uncast stack copy has `0` mana spent (`manaUnitsSpentOn = #[]`). -/
theorem manaUnitsSpentOn_uncastStackCopy (events : Array GameEvent) (oid : ObjectId)
    (hcopy : GameEvent.isUncastStackCopy events oid = true) :
    manaUnitsSpentOn events oid = #[] := by
  unfold manaUnitsSpentOn
  simp [hcopy]

/-- Empty event history records `0` mana spent on any object. -/
theorem manaUnitsSpentOn_empty (oid : ObjectId) :
    manaUnitsSpentOn #[] oid = #[] := by
  simp [manaUnitsSpentOn, GameEvent.stackSpellIdOf, GameEvent.isUncastStackCopy,
    GameEvent.castEventBound]

private theorem stackSpellIdOf_eq_self_of_no_bf_moves (events : Array GameEvent) (id : ObjectId)
    (hno : ∀ e ∈ events,
      (∀ b a v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .stack .battlefield v c1 c2 c3 c4))) ∧
      (∀ b a z v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .battlefield z v c1 c2 c3 c4)))) :
    GameEvent.stackSpellIdOf events id = id := by
  unfold GameEvent.stackSpellIdOf
  rw [← Array.foldr_toList]
  suffices ∀ (xs : List GameEvent),
      (∀ e ∈ xs,
        (∀ b a v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .stack .battlefield v c1 c2 c3 c4))) ∧
        (∀ b a z v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .battlefield z v c1 c2 c3 c4)))) →
      xs.foldr (fun e cur =>
        match e.change with
        | .rules (.zone (.moved before after .stack .battlefield verb ..)) =>
          if verb != .counter && after.id == some cur then before.id.getD cur else cur
        | .rules (.zone (.moved before after .battlefield _ ..)) =>
          if after.id == some cur then before.id.getD cur else cur
        | _ => cur) id = id by
    exact this events.toList (fun e he => hno e (Array.mem_toList_iff.mp he))
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons e rest ih =>
    intro hall
    simp only [List.foldr_cons]
    rw [ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    have ⟨h1, h2⟩ := hall e List.mem_cons_self
    cases hch : e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | zone z =>
        cases z with
        | moved b a fromZ toZ v c1 c2 c3 c4 =>
          cases fromZ with
          | stack =>
            cases toZ with
            | battlefield => exact absurd hch (h1 b a v c1 c2 c3 c4)
            | _ => rfl
          | battlefield => exact absurd hch (h2 b a toZ v c1 c2 c3 c4)
          | _ => rfl
        | _ => rfl
      | _ => rfl

private theorem castEventBound_of_spellCast_at (pre post : Array GameEvent) (turn : Nat)
    (caster : PlayerId) (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (spellId : ObjectId)
    (hid : spellSnap.id = some spellId)
    (hpre : ∀ e ∈ pre, ∀ s p z, e.change = .rules (.cast (.spellCast s p z)) → s.id ≠ some spellId) :
    GameEvent.castEventBound (pre ++ #[GameEvent.spellCast turn caster spellSnap fromZ cause] ++ post)
      spellId = pre.size := by
  unfold GameEvent.castEventBound
  let evCast := GameEvent.spellCast turn caster spellSnap fromZ cause
  let all := pre ++ #[evCast] ++ post
  have hlt : pre.size < all.size := by
    dsimp only [all]
    rw [Array.size_append, Array.size_append, Array.size_singleton]
    omega
  have hget : all[pre.size]'hlt = evCast := by
    have h1 : (pre ++ #[evCast] ++ post)[pre.size]'hlt = (pre ++ #[evCast])[pre.size]'(by
        rw [Array.size_append, Array.size_singleton]; omega) := by
      rw [Array.getElem_append_left]
    rw [h1, Array.getElem_append_right (Nat.le_refl _)]
    simp [Nat.sub_self]
  have hmatchAt :
      (match (all[pre.size]'hlt).change with
       | .rules (.cast (.spellCast s _ _)) => s.id == some spellId
       | _ => false) = true := by
    rw [hget]
    dsimp only [evCast, GameEvent.spellCast, GameEvent.change]
    rw [hid]
    exact beq_self_eq_true (some spellId)
  have hnonePrev : ∀ (j : Nat) (hj : j < pre.size),
      (match (all[j]'(Nat.lt_trans hj hlt)).change with
       | .rules (.cast (.spellCast s _ _)) => s.id == some spellId
       | _ => false) = false := by
    intro j hj
    have hjAll : all[j]'(Nat.lt_trans hj hlt) = pre[j]'hj := by
      have h1 : (pre ++ #[evCast] ++ post)[j]'(Nat.lt_trans hj hlt) =
          (pre ++ #[evCast])[j]'(by rw [Array.size_append, Array.size_singleton]; omega) := by
        rw [Array.getElem_append_left]
      rw [h1, Array.getElem_append_left]
    rw [hjAll]
    cases hch : (pre[j]'hj).change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | cast c =>
        cases c with
        | spellCast s p z =>
          have hne := hpre (pre[j]'hj) (Array.getElem_mem hj) s p z hch
          exact beq_false_of_ne hne
        | _ => rfl
      | _ => rfl
  dsimp only [all, evCast] at hlt hmatchAt hnonePrev
  split
  · rename_i idx hidx
    rcases Array.findIdx?_eq_some_iff_getElem.mp hidx with ⟨hidxLt, hidxTrue, hidxPrev⟩
    by_cases hlt1 : idx < pre.size
    · have hfalse := hnonePrev idx hlt1
      exact Bool.noConfusion (hfalse.symm.trans hidxTrue)
    · by_cases hlt2 : pre.size < idx
      · exact absurd hmatchAt (hidxPrev pre.size hlt2)
      · omega
  · rename_i hnone
    have hfalse := Array.findIdx?_eq_none_iff.mp hnone _ (Array.getElem_mem hlt)
    exact Bool.noConfusion (hfalse.symm.trans hmatchAt)

/-- CR 702.191a / CR 608.2i: In an event log `pre ++ #[GameEvent.spellCast ...] ++ post` where
`spellId` has not moved between stack and battlefield and is not an uncast stack copy,
`manaUnitsSpentOn` scans strictly `pre` (stopping at `castEventBound = pre.size`)—so any post-cast
events in `post` (including later mana payments, countering, exiling, or bouncing the spell)
cannot alter the amount of mana spent to cast `spellId`. -/
theorem manaUnitsSpentOn_of_spellCast_prefix (pre post : Array GameEvent) (turn : Nat)
    (caster : PlayerId) (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (spellId : ObjectId)
    (hid : spellSnap.id = some spellId)
    (hpre : ∀ e ∈ pre, ∀ s p z, e.change = .rules (.cast (.spellCast s p z)) → s.id ≠ some spellId)
    (hnoBf : ∀ e ∈ pre ++ #[GameEvent.spellCast turn caster spellSnap fromZ cause] ++ post,
      (∀ b a v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .stack .battlefield v c1 c2 c3 c4))) ∧
      (∀ b a z v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .battlefield z v c1 c2 c3 c4))))
    (hnotCopy : GameEvent.isUncastStackCopy
      (pre ++ #[GameEvent.spellCast turn caster spellSnap fromZ cause] ++ post) spellId = false) :
    manaUnitsSpentOn (pre ++ #[GameEvent.spellCast turn caster spellSnap fromZ cause] ++ post) spellId =
      pre.foldl (fun acc e =>
        match e.change, e.cause? with
        | .rules (.player (.manaSpent _ units forObj)), some (.costPayment .mana _ oid?) =>
          if forObj == some spellId || oid? == some spellId then acc ++ units else acc
        | .rules (.player (.manaSpent _ units forObj)), _ =>
          if forObj == some spellId then acc ++ units else acc
        | _, _ => acc) #[] := by
  let all := pre ++ #[GameEvent.spellCast turn caster spellSnap fromZ cause] ++ post
  have hsid : GameEvent.stackSpellIdOf all spellId = spellId :=
    stackSpellIdOf_eq_self_of_no_bf_moves all spellId hnoBf
  have hbound : GameEvent.castEventBound all spellId = pre.size :=
    castEventBound_of_spellCast_at pre post turn caster spellSnap fromZ cause spellId hid hpre
  have hextr : all.extract 0 pre.size = pre := by
    apply Array.ext'
    simp [all]
  unfold manaUnitsSpentOn
  change (let s := GameEvent.stackSpellIdOf all spellId
    if (GameEvent.isUncastStackCopy all s || GameEvent.isUncastStackCopy all spellId) = true then #[]
    else (all.extract 0 (GameEvent.castEventBound all s)).foldl _ #[]) = _
  rw [hsid]
  dsimp only
  rw [hnotCopy, Bool.or_self, hbound, hextr]
  rfl

/-- CR 702.191a: Spending `units` of mana to cast `spellId` immediately before `GameEvent.spellCast`
yields `manaUnitsSpentOn = units` (and exact count `units.size`), invariant under any post-cast
events `post` (such as countering, exiling, or resolving the spell). -/
theorem manaUnitsSpentOn_singleton_manaSpent_then_cast (turn : Nat) (payer caster : PlayerId)
    (units : Array ManaUnit) (spellSnap : EventObject) (fromZ : Zone)
    (payCause castCause : Option EventCause) (post : Array GameEvent) (spellId : ObjectId)
    (hid : spellSnap.id = some spellId)
    (hnoBfPost : ∀ e ∈ post,
      (∀ b a v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .stack .battlefield v c1 c2 c3 c4))) ∧
      (∀ b a z v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .battlefield z v c1 c2 c3 c4))))
    (hnotCopy : GameEvent.isUncastStackCopy
      (#[GameEvent.manaSpent turn payer units (forObject := some spellId) (cause := payCause)] ++
        #[GameEvent.spellCast turn caster spellSnap fromZ castCause] ++ post) spellId = false) :
    manaUnitsSpentOn
      (#[GameEvent.manaSpent turn payer units (forObject := some spellId) (cause := payCause)] ++
        #[GameEvent.spellCast turn caster spellSnap fromZ castCause] ++ post) spellId = units := by
  have hpre : ∀ e ∈ (#[GameEvent.manaSpent turn payer units (forObject := some spellId) (cause := payCause)] : Array GameEvent),
      ∀ s p z, e.change = .rules (.cast (.spellCast s p z)) → s.id ≠ some spellId := by
    intro e he s p z hch
    have heq : e = GameEvent.manaSpent turn payer units (forObject := some spellId) (cause := payCause) := by
      simpa using he
    subst heq
    cases hch
  have hnoBf : ∀ e ∈ (#[GameEvent.manaSpent turn payer units (forObject := some spellId) (cause := payCause)] ++
      #[GameEvent.spellCast turn caster spellSnap fromZ castCause] ++ post),
      (∀ b a v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .stack .battlefield v c1 c2 c3 c4))) ∧
      (∀ b a z v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .battlefield z v c1 c2 c3 c4))) := by
    intro e he
    simp only [Array.mem_append, Array.mem_singleton] at he
    rcases he with (rfl | rfl) | hpost
    · exact ⟨(fun _ _ _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ _ _ _ h => nomatch h)⟩
    · exact ⟨(fun _ _ _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ _ _ _ h => nomatch h)⟩
    · exact hnoBfPost e hpost
  rw [manaUnitsSpentOn_of_spellCast_prefix _ post turn caster spellSnap fromZ castCause spellId
    hid hpre hnoBf hnotCopy]
  rw [← Array.foldl_toList]
  change (List.foldl _ #[]
    [GameEvent.manaSpent turn payer units (forObject := some spellId) (cause := payCause)]) = units
  simp only [List.foldl_cons, List.foldl_nil]
  dsimp only [GameEvent.manaSpent, GameEvent.change, GameEvent.cause?]
  cases payCause with
  | none =>
    simp
  | some c =>
    cases c with
    | costPayment ck p oid? =>
      cases ck <;> simp
    | _ => simp

/-- CR 702.191a: Casting a spell with zero mana spent (`#[]` prefix before `GameEvent.spellCast`)
yields `manaUnitsSpentOn = #[]` (`size = 0`), invariant under any post-cast events `post`. -/
theorem manaUnitsSpentOn_zero_mana_cast (turn : Nat) (caster : PlayerId)
    (spellSnap : EventObject) (fromZ : Zone) (castCause : Option EventCause)
    (post : Array GameEvent) (spellId : ObjectId)
    (hid : spellSnap.id = some spellId)
    (hnoBfPost : ∀ e ∈ post,
      (∀ b a v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .stack .battlefield v c1 c2 c3 c4))) ∧
      (∀ b a z v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .battlefield z v c1 c2 c3 c4))))
    (hnotCopy : GameEvent.isUncastStackCopy
      ((#[] : Array GameEvent) ++ #[GameEvent.spellCast turn caster spellSnap fromZ castCause] ++ post)
        spellId = false) :
    manaUnitsSpentOn
      ((#[] : Array GameEvent) ++ #[GameEvent.spellCast turn caster spellSnap fromZ castCause] ++ post)
        spellId = #[] := by
  have hpre : ∀ e ∈ (#[] : Array GameEvent),
      ∀ s p z, e.change = .rules (.cast (.spellCast s p z)) → s.id ≠ some spellId := by
    intro e he; simp at he
  have hnoBf : ∀ e ∈ ((#[] : Array GameEvent) ++
      #[GameEvent.spellCast turn caster spellSnap fromZ castCause] ++ post),
      (∀ b a v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .stack .battlefield v c1 c2 c3 c4))) ∧
      (∀ b a z v c1 c2 c3 c4, e.change ≠ .rules (.zone (.moved b a .battlefield z v c1 c2 c3 c4))) := by
    intro e he
    simp only [Array.mem_append, Array.mem_singleton, Array.not_mem_empty, false_or] at he
    rcases he with rfl | hpost
    · exact ⟨(fun _ _ _ _ _ _ _ h => nomatch h), (fun _ _ _ _ _ _ _ _ h => nomatch h)⟩
    · exact hnoBfPost e hpost
  rw [manaUnitsSpentOn_of_spellCast_prefix #[] post turn caster spellSnap fromZ castCause spellId
    hid hpre hnoBf hnotCopy]
  rfl

end EvalExpr

namespace Game

/-! ### 5. CR 702.191a / CR 102.2–102.3 / CR 109.5 / CR 305.1 / CR 601.2i / CR 602.2 / CR 603.2 / CR 603.2c / CR 603.10 / CR 707.10 / CR 707.12 / CR 708.2 / CR 708.4 / CR 810.5 — Disjunct Flattening, `BatchEventMask` & Cast Trigger-Pattern Matching -/

/-- CR 702.191a: `incrementTrigger` has a single atomic disjunct with no outer `whenCond`. -/
theorem incrementTrigger_flattenDisjuncts :
    KeywordAbility.incrementTrigger.pattern.flattenDisjuncts =
      #[(KeywordAbility.incrementPattern, #[])] := rfl

/-- CR 702.191a: `incrementTrigger.pattern.flattenOr` yields the single atomic pattern
`KeywordAbility.incrementPattern`. -/
theorem incrementTrigger_flattenOr :
    KeywordAbility.incrementTrigger.pattern.flattenOr =
      #[KeywordAbility.incrementPattern] := rfl

/-- CR 702.191a / CR 508.3a / CR 603.10: `incrementPattern` is neither a look-back trigger nor an
attack trigger, and has no outer `whenConds`. -/
theorem increment_pattern_flags :
    KeywordAbility.incrementPattern.usesLookBack = false ∧
    KeywordAbility.incrementPattern.isAttackTrigger = false ∧
    KeywordAbility.incrementPattern.outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

private theorem foldArrayAttach_eq_init_inc {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

/-- CR 702.191a: `incrementTrigger` does not read `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_increment :
    triggerUsesEventAmount KeywordAbility.incrementTrigger = false := by
  unfold triggerUsesEventAmount KeywordAbility.incrementTrigger KeywordAbility.incrementInterveningIf
    KeywordAbility.incrementBody
  dsimp only [AstFold.foldOption, ExprFold.foldOption]
  let ef : ExprFold Bool := {
    shortCircuit := id
    onValueExpr := fun v acc =>
      match v with
      | .eventAmount => true
      | _ => acc
  }
  let f : AstFold Bool := {
    expr := ef
    skipActivated := fun _ => true
    skipTriggered := fun _ => true
    skipDelayed := fun _ => true
  }
  have hthis : ef.foldObjectExpr false .this = false := by
    rw [ExprFold.foldObjectExpr.eq_def]; rfl
  have htsubj : ef.foldObjectExpr false .triggerSubject = false := by
    rw [ExprFold.foldObjectExpr.eq_def]; rfl
  have hpred : ef.foldObjectPred false (.hasType .creature) = false := by
    rw [ExprFold.foldObjectPred.eq_def]; rfl
  have hvMana : ef.foldValueExpr false (.manaSpent .triggerSubject false) = false := by
    rw [ExprFold.foldValueExpr.eq_def]
    change (let acc := ef.foldObjectExpr false .triggerSubject
      let acc := if acc = true then acc else acc
      if acc = true then acc else acc) = false
    rw [htsubj]; rfl
  have hvPow : ef.foldValueExpr false (.objectStat .power .this) = false := by
    rw [ExprFold.foldValueExpr.eq_def]; exact hthis
  have hvTou : ef.foldValueExpr false (.objectStat .toughness .this) = false := by
    rw [ExprFold.foldValueExpr.eq_def]; exact hthis
  have hcCrea : ∀ a : Bool, ef.foldCondition a (.forAll .this (.hasType .creature)) = a := by
    intro a
    cases a with
    | true => rw [ExprFold.foldCondition.eq_def]; rfl
    | false =>
      rw [ExprFold.foldCondition.eq_def]
      change (let acc := ef.foldObjectExpr false .this
        if acc = true then acc else ef.foldObjectPred acc (.hasType .creature)) = false
      rw [hthis]; exact hpred
  have hcPow : ∀ a : Bool,
      ef.foldCondition a (.cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this)) = a := by
    intro a
    cases a with
    | true => rw [ExprFold.foldCondition.eq_def]; rfl
    | false =>
      rw [ExprFold.foldCondition.eq_def]
      change (let acc := ef.foldValueExpr false (.manaSpent .triggerSubject false)
        if acc = true then acc else ef.foldValueExpr acc (.objectStat .power .this)) = false
      rw [hvMana]; exact hvPow
  have hcTou : ∀ a : Bool,
      ef.foldCondition a (.cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)) = a := by
    intro a
    cases a with
    | true => rw [ExprFold.foldCondition.eq_def]; rfl
    | false =>
      rw [ExprFold.foldCondition.eq_def]
      change (let acc := ef.foldValueExpr false (.manaSpent .triggerSubject false)
        if acc = true then acc else ef.foldValueExpr acc (.objectStat .toughness .this)) = false
      rw [hvMana]; exact hvTou
  have hcOr : ∀ a : Bool,
      ef.foldCondition a (.any #[
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this),
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)]) = a := by
    intro a
    cases a with
    | true => rw [ExprFold.foldCondition.eq_def]; rfl
    | false =>
      rw [ExprFold.foldCondition.eq_def]
      change ef.foldArrayAttach #[
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this),
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)]
        false (fun a c' _ => ef.foldCondition a c') = false
      exact foldArrayAttach_eq_init_inc ef _ false _ fun a x hx => by
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hcPow a
        · exact hcTou a
  have hcond : ef.foldCondition false (.all #[
      .forAll .this (.hasType .creature),
      .any #[
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this),
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)]]) = false := by
    rw [ExprFold.foldCondition.eq_def]
    change ef.foldArrayAttach #[
      .forAll .this (.hasType .creature),
      .any #[
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .power .this),
        .cmp .gt (.manaSpent .triggerSubject false) (.objectStat .toughness .this)]]
      false (fun a c' _ => ef.foldCondition a c') = false
    exact foldArrayAttach_eq_init_inc ef _ false _ fun a x hx => by
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hcCrea a
      · exact hcOr a
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_inc ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_inc ef TargetSpec.none.crossSlotConstraints false _
      (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hts : f.foldTargetSpec false TargetSpec.none = false := by
    unfold AstFold.foldTargetSpec AstFold.foldArray ExprFold.foldArray
    change (if ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = true
      then ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x)
      else ef.foldArrayAttach TargetSpec.none.crossSlotConstraints
        (ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x))
        (fun a x _ => f.foldCrossSlotConstraint a x)) = false
    rw [hslots]
    simpa using hcsc
  have hv1 : ef.foldValueExpr false (.const 1) = false := by
    rw [ExprFold.foldValueExpr.eq_def]; rfl
  have hmode : f.foldCounterModifyMode false (.put .plusOnePlusOne (.const 1) false) = false := by
    unfold AstFold.foldCounterModifyMode
    exact hv1
  have hperm : f.foldPermanentOp false
      (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) = false := by
    unfold AstFold.foldPermanentOp AstFold.foldOption ExprFold.foldOption
    dsimp only
    rw [hmode]
    change (if false = true then false else ef.foldObjectExpr false .this) = false
    exact hthis
  have hinstr : f.foldInstruction false
      (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none)) = false := by
    rw [AstFold.foldInstruction.eq_def]
    exact hperm
  have heff : f.foldEffect false
      { body := .permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) } = false := by
    unfold AstFold.foldEffect
    change (if f.foldTargetSpec false TargetSpec.none = true then f.foldTargetSpec false TargetSpec.none
      else f.foldInstruction (f.foldTargetSpec false TargetSpec.none)
        (.permanent (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none))) = false
    rw [hts]
    simpa using hinstr
  change (ef.foldCondition false _ || f.foldEffect false _) = false
  rw [hcond, heff]
  rfl

/-- CR 702.191a / CR 601.2i: `patternCouldMatchMask` tests `m.hasCast` for `incrementTrigger`. -/
theorem patternCouldMatchMask_increment (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.incrementTrigger.pattern = m.hasCast := rfl

/-- CR 702.191a / CR 601.2i: A singleton `GameEvent.spellCast` batch activates
`BatchEventMask.hasCast` and therefore satisfies `patternCouldMatchMask` for `incrementTrigger`,
while leaving `hasAttack`, `hasBlock`, `hasBecameBlocked`, `hasRemainedUnblocked`, `hasDamage`,
`hasLifeLoss`, `hasCopySpell`, `hasPlayLand`, `hasActivate`, `hasZoneEnter`, and `hasZoneLeave`
all `false`. -/
theorem batchEventMask_ofBatch_spellCast_inc (turn : Nat) (caster : PlayerId) (eo : EventObject)
    (fromZ : Zone) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.spellCast turn caster eo fromZ cause] hcl
    m.hasCast = true ∧
    patternCouldMatchMask m KeywordAbility.incrementTrigger.pattern = true ∧
    m.hasAttack = false ∧
    m.hasBlock = false ∧
    m.hasBecameBlocked = false ∧
    m.hasRemainedUnblocked = false ∧
    m.hasDamage = false ∧
    m.hasLifeLoss = false ∧
    m.hasCopySpell = false ∧
    m.hasPlayLand = false ∧
    m.hasActivate = false ∧
    m.hasZoneEnter = false ∧
    m.hasZoneLeave = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 707.10 / CR 702.191a: Copying a spell on the stack (`StackObjectEvent.copied`) does NOT set
`hasCast`, so `patternCouldMatchMask` rejects `incrementTrigger`. -/
theorem batchEventMask_ofBatch_copied_no_increment (turn : Nat) (orig : ObjectId)
    (copy : EventObject) (ctrl : PlayerId) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.stackObject (.copied orig copy ctrl)) cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.incrementTrigger.pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 602.2 / CR 702.191a: Activating an ability (`CastEvent.abilityActivated`) does NOT set
`hasCast`, so `patternCouldMatchMask` rejects `incrementTrigger`. -/
theorem batchEventMask_ofBatch_abilityActivated_no_increment (turn : Nat) (abId : ObjectId)
    (src : EventObject) (p : PlayerId) (kind : ActivationKind) (cause : Option EventCause)
    (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.abilityActivated turn abId src p kind cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.incrementTrigger.pattern = false :=
  ⟨rfl, rfl⟩

/-- CR 702.191a / CR 601.2i / CR 707.10 / CR 305.1 / CR 602.2: Across ANY simultaneous batch of
events, `(BatchEventMask.ofBatch batch hcl).hasCast = true` (equivalently
`patternCouldMatchMask ... incrementTrigger.pattern = true`) if and only if `batch` contains at
least one `.rules (.cast (.spellCast _ _ _))` event. -/
theorem batchEventMask_ofBatch_hasCast_iff_inc (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasCast = true ↔
      ∃ e ∈ batch, ∃ eo p fz, e.change = .rules (.cast (.spellCast eo p fz)) :=
  TriggerCombatShared.batchEventMask_ofBatch_hasCast_iff batch hcl

/-- CR 305.1 / CR 702.191a: Playing a land (`ZoneEvent.moved ... .playLand`) does NOT set
`hasCast`, so `patternCouldMatchMask` rejects `incrementTrigger`. -/
theorem batchEventMask_ofBatch_playLand_no_increment (turn : Nat) (before after : EventObject)
    (fromZ : Zone) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.zone (.moved before after fromZ .battlefield .playLand)) cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.incrementTrigger.pattern = false := by
  dsimp only
  have h : (BatchEventMask.ofBatch
      #[GameEvent.rules turn (.zone (.moved before after fromZ .battlefield .playLand)) cause] hcl).hasCast = false := by
    apply Bool.eq_false_iff.mpr
    intro hcast
    rw [batchEventMask_ofBatch_hasCast_iff_inc] at hcast
    rcases hcast with ⟨e, he, _, _, _, hch⟩
    have heq : e = GameEvent.rules turn (.zone (.moved before after fromZ .battlefield .playLand)) cause := by
      simpa using he
    subst heq
    cases hch
  exact ⟨h, h⟩

/-- CR 702.191a: Creating an object/token (`ZoneEvent.created`) does NOT set `hasCast`, so
`patternCouldMatchMask` rejects `incrementTrigger`. -/
theorem batchEventMask_ofBatch_zoneCreated_no_increment (turn : Nat) (obj : EventObject)
    (ctrl : PlayerId) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.rules turn (.zone (.created obj ctrl)) cause] hcl
    m.hasCast = false ∧
    patternCouldMatchMask m KeywordAbility.incrementTrigger.pattern = false := by
  dsimp only
  have h : (BatchEventMask.ofBatch #[GameEvent.rules turn (.zone (.created obj ctrl)) cause] hcl).hasCast = false := by
    apply Bool.eq_false_iff.mpr
    intro hcast
    rw [batchEventMask_ofBatch_hasCast_iff_inc] at hcast
    rcases hcast with ⟨e, he, _, _, _, hch⟩
    have heq : e = GameEvent.rules turn (.zone (.created obj ctrl)) cause := by
      simpa using he
    subst heq
    cases hch
  exact ⟨h, h⟩

/-- CR 702.191a / CR 109.5 / CR 810.5: Evaluating Increment's caster filter `PlayerFilter.you` in
`matchTriggerPlayerFilter` checks `p == srcCtrl` (CR 109.5) together with the shared
`matchesPlayerFilterFuel` / `matchesPlayerRelation` live-player guard `g.stillInGame p`
(`allowLost = false`), for both `matchCtx? = none` and `matchCtx? = some mc`. -/
theorem matchTriggerPlayerFilter_increment_you (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (p : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl .you p triggerSubject? matchCtx? =
      (g.stillInGame p && (p == srcCtrl)) := by
  have hred : ∀ (b1 b2 : Bool),
      ((false || b1) && (if (!false && !b1) = true then false else b2) &&
        (if (!false && !b1) = true then false else true)) = (b1 && b2) := by
    intro b1 b2
    cases b1 <;> cases b2 <;> rfl
  cases matchCtx? with
  | none => exact hred (g.stillInGame p) (p == srcCtrl)
  | some mc => exact hred (g.stillInGame p) (p == srcCtrl)

/-- CR 702.191a / CR 102.2–102.3 / CR 109.5 / CR 810.5: Any other player `p ≠ srcCtrl` (whether
an opponent or a Two-Headed Giant teammate) fails Increment's `PlayerFilter.you` check. -/
theorem matchTriggerPlayerFilter_increment_you_ne (g : Game) (src : GameObject)
    (srcCtrl p : PlayerId) (hne : p ≠ srcCtrl)
    (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl .you p triggerSubject? matchCtx? = false := by
  rw [matchTriggerPlayerFilter_increment_you (triggerSubject? := triggerSubject?) (matchCtx? := matchCtx?)]
  have hbeq : (p == srcCtrl) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Shared live-player guard: when `g.stillInGame p = false`, `matchTriggerPlayerFilter` for
`PlayerFilter.you` returns `false`. -/
theorem matchTriggerPlayerFilter_increment_you_departed (g : Game) (src : GameObject)
    (srcCtrl p : PlayerId) (hdep : g.stillInGame p = false)
    (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.matchTriggerPlayerFilter src srcCtrl .you p triggerSubject? matchCtx? = false := by
  rw [matchTriggerPlayerFilter_increment_you (triggerSubject? := triggerSubject?) (matchCtx? := matchCtx?), hdep]
  rfl

/-- CR 702.191a / CR 708.2 / CR 708.4: Evaluating Increment's spell predicate `ObjectPred.anyObject`
in `evalTriggerPred` returns `true` for ANY cast spell (creature spells, noncreature spells,
face-down Morph/Disguise spells, Bestow spells, etc.), for both `matchCtx? = none` and
`matchCtx? = some mc`. -/
theorem evalTriggerPred_increment_anyObject (g : Game) (src : GameObject) (srcCtrl : PlayerId)
    (target : GameObject) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target .anyObject triggerSubject? matchCtx? = true := by
  unfold evalTriggerPred ObjectPred.anyObject
  cases matchCtx? with
  | none =>
    dsimp only
    unfold evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    simp
  | some mc =>
    dsimp only
    unfold EvalExpr.evalObjectPredWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.evalObjectPredFuel.eq_def]
    simp

/-- CR 603.2c / CR 702.191a: `applyBatchGrouping .perOccurrence` is the identity on trigger hits. -/
theorem applyBatchGrouping_perOccurrence_inc (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.191a / CR 603.2c: `matchAtomicPattern` dispatches `incrementTrigger`'s pattern directly
to `matchCastAndTargetPattern` with `.perOccurrence` identity grouping. -/
theorem matchAtomicPattern_increment (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.incrementTrigger
      KeywordAbility.incrementTrigger.pattern controlLostList matchCtx? =
    matchCastAndTargetPattern pre post batch src srcCtrl
      KeywordAbility.incrementTrigger.pattern .unlimited matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.incrementTrigger, KeywordAbility.incrementPattern]
  exact applyBatchGrouping_perOccurrence_inc _

private def incrementCastHitAt (post : Game) (srcCtrl : PlayerId)
    (eIdx : Nat) (e : GameEvent) : Option TriggerMatchPayload :=
  match e.change with
  | .rules (.cast (.spellCast spellSnap casterP _)) =>
    if !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
        (post.stillInGame casterP && (casterP == srcCtrl)) then
      let castObj := findTriggerEventObj post spellSnap
      if !GameEvent.isUncastStackCopy post.events castObj.id then
        let lkp : Option Int :=
          if post.isCreature castObj then some (Int.ofNat spellSnap.manaValue) else none
        some {
          eventIdx := eIdx, cause := some castObj, causeController := some casterP,
          lastKnownPower := lkp, groupPlayer? := some casterP,
          groupSourceId? := some castObj.id }
      else none
    else none
  | _ => none

private theorem forIn_list_foldl_id_inc {α β : Type} (l : List α) (init : β) (f : β → α → β) :
    (forIn l init (fun x acc => pure (ForInStep.yield (f acc x))) : Id β) =
      pure (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init x)

private theorem matchCastAndTargetPattern_increment_eq_foldl (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCastAndTargetPattern pre post batch src srcCtrl
      KeywordAbility.incrementTrigger.pattern .unlimited matchCtx? =
    (List.range' 0 batch.size 1).foldl (fun hits eIdx =>
      match batch[eIdx]?.bind (incrementCastHitAt post srcCtrl eIdx) with
      | some h => hits.push h
      | none => hits) #[] := by
  unfold matchCastAndTargetPattern
  dsimp only [KeywordAbility.incrementTrigger, KeywordAbility.incrementPattern, Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_inc (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits eIdx =>
      match batch[eIdx]?.bind (incrementCastHitAt post srcCtrl eIdx) with
      | some h => hits.push h
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      rw [Option.bind_some]
      dsimp only [incrementCastHitAt]
      cases hch : e.change with
      | engine _ => rfl
      | rules r =>
        cases r with
        | cast c =>
          cases c with
          | spellCast spellSnap casterP fz =>
            dsimp only
            simp only [Option.all, Bool.true_and, Bool.not_false, Bool.true_or,
              matchTriggerPlayerFilter_increment_you (triggerSubject? := none) (matchCtx? := matchCtx?),
              evalTriggerPred_increment_anyObject (triggerSubject? := none) (matchCtx? := matchCtx?),
              Bool.and_true]
            by_cases h1 : (!(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
                (post.stillInGame casterP && (casterP == srcCtrl))) = true
            · simp only [h1, ↓reduceIte]
              generalize hco : findTriggerEventObj post spellSnap = castObj
              by_cases h2 : (!GameEvent.isUncastStackCopy post.events castObj.id) = true
              · simp only [h2, ↓reduceIte, Option.orElse, Option.map, Option.isSome,
                  Bool.false_and, Bool.and_true]
                rfl
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          | _ => rfl
        | _ => rfl

/-- CR 702.191a / CR 109.5 / CR 601.2i / CR 603.2c / CR 707.12 / CR 708.2 / CR 708.4: When
`srcCtrl` (passing the shared live-player guard `post.stillInGame srcCtrl = true`) casts ANY
spell—creature, noncreature, face-down Morph/Disguise, or Bestow—from ANY zone `fromZ` (hand,
graveyard, exile, library, or command, including a cast card copy per CR 707.12) that passes the
shared `matchCastAndTargetPattern` cast-event sentinel guard
`!(spellSnap.name.isEmpty && !spellSnap.faceDown)` and is not an uncast stack copy (CR 707.10),
`matchCastAndTargetPattern` produces exactly one trigger hit for `incrementTrigger` with
`cause = some castObj` and `causeController = some srcCtrl`. -/
theorem matchCastAndTargetPattern_increment_singleton_hit (pre : GameSnapshot) (post : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (spellSnap : EventObject)
    (fromZ : Zone) (cause : Option EventCause)
    (hguard : (spellSnap.name.isEmpty && !spellSnap.faceDown) = false)
    (hlive : post.stillInGame srcCtrl = true)
    (hnotCopy : GameEvent.isUncastStackCopy post.events (findTriggerEventObj post spellSnap).id = false)
    (matchCtx? : Option TriggerMatchCtx := none) :
    let castObj := findTriggerEventObj post spellSnap
    let lkp : Option Int :=
      if post.isCreature castObj then some (Int.ofNat spellSnap.manaValue) else none
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn srcCtrl spellSnap fromZ cause]
      src srcCtrl KeywordAbility.incrementTrigger.pattern .unlimited matchCtx? =
    #[{ eventIdx := 0, cause := some castObj, causeController := some srcCtrl,
        lastKnownPower := lkp, groupPlayer? := some srcCtrl,
        groupSourceId? := some castObj.id }] := by
  rw [matchCastAndTargetPattern_increment_eq_foldl]
  have hget : (#[GameEvent.spellCast turn srcCtrl spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn srcCtrl spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold incrementCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  simp [hguard, hlive, hnotCopy]

/-- CR 702.191a / CR 102.2–102.3 / CR 109.5 / CR 810.5: Another player (`casterP ≠ srcCtrl`,
whether an opponent or a Two-Headed Giant teammate) casting ANY spell produces ZERO hits for
`incrementTrigger`. -/
theorem matchCastAndTargetPattern_increment_singleton_other_caster_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl casterP : PlayerId) (turn : Nat)
    (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (hne : casterP ≠ srcCtrl) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn casterP spellSnap fromZ cause]
      src srcCtrl KeywordAbility.incrementTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_increment_eq_foldl]
  have hget : (#[GameEvent.spellCast turn casterP spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn casterP spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold incrementCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  have hbeq : (casterP == srcCtrl) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Shared live-player guard: when `post.stillInGame casterP = false`, `matchCastAndTargetPattern`
produces ZERO hits for `incrementTrigger`. -/
theorem matchCastAndTargetPattern_increment_singleton_departed_caster_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl casterP : PlayerId) (turn : Nat)
    (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (hdep : post.stillInGame casterP = false) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn casterP spellSnap fromZ cause]
      src srcCtrl KeywordAbility.incrementTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_increment_eq_foldl]
  have hget : (#[GameEvent.spellCast turn casterP spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn casterP spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold incrementCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  simp [hdep]

/-- CR 707.10 / CR 702.191a: An uncast stack copy (`GameEvent.isUncastStackCopy = true`) produces
ZERO hits for `incrementTrigger`. -/
theorem matchCastAndTargetPattern_increment_singleton_uncastCopy_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl casterP : PlayerId) (turn : Nat)
    (spellSnap : EventObject) (fromZ : Zone) (cause : Option EventCause)
    (hcopy : GameEvent.isUncastStackCopy post.events (findTriggerEventObj post spellSnap).id = true)
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post
      #[GameEvent.spellCast turn casterP spellSnap fromZ cause]
      src srcCtrl KeywordAbility.incrementTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_increment_eq_foldl]
  have hget : (#[GameEvent.spellCast turn casterP spellSnap fromZ cause] : Array GameEvent)[0]? =
      some (GameEvent.spellCast turn casterP spellSnap fromZ cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold incrementCastHitAt
  dsimp only [GameEvent.spellCast, GameEvent.change]
  simp [hcopy]

/-- CR 702.191a / CR 305.1 / CR 602.2 / CR 707.10: Any event that is NOT
`.rules (.cast (.spellCast ..))` produces ZERO hits in `matchCastAndTargetPattern` for
`incrementTrigger`. -/
theorem matchCastAndTargetPattern_increment_singleton_nonCast_empty (pre : GameSnapshot)
    (post : Game) (src : GameObject) (srcCtrl : PlayerId) (e : GameEvent)
    (hnot : ∀ eo p fz, e.change ≠ .rules (.cast (.spellCast eo p fz)))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchCastAndTargetPattern pre post #[e] src srcCtrl
      KeywordAbility.incrementTrigger.pattern .unlimited matchCtx? = #[] := by
  rw [matchCastAndTargetPattern_increment_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Option.bind_some]
  unfold incrementCastHitAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | cast c =>
      cases c with
      | spellCast eo p fz => exact absurd hch (hnot eo p fz)
      | _ => rfl
    | _ => rfl

/-- CR 702.191a / CR 603.2c: Across an arbitrary simultaneous batch `batch`, the number of
Increment trigger hits produced by `matchCastAndTargetPattern` equals the exact number of matching
`spellCast` events by the living controller `srcCtrl` in `batch`. -/
theorem matchCastAndTargetPattern_increment_batch_count (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCastAndTargetPattern pre post batch src srcCtrl
      KeywordAbility.incrementTrigger.pattern .unlimited matchCtx?).size =
    (batch.filter fun e =>
      match e.change with
      | .rules (.cast (.spellCast spellSnap casterP _)) =>
        let castObj := findTriggerEventObj post spellSnap
        !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
          post.stillInGame casterP && (casterP == srcCtrl) &&
          !GameEvent.isUncastStackCopy post.events castObj.id
      | _ => false).size := by
  rw [matchCastAndTargetPattern_increment_eq_foldl]
  have hcount : ∀ (k start : Nat) (acc : Array TriggerMatchPayload),
      k = batch.size - start →
      ((List.range' start k 1).foldl (fun hits eIdx =>
        match batch[eIdx]?.bind (incrementCastHitAt post srcCtrl eIdx) with
        | some h => hits.push h
        | none => hits) acc).size =
      acc.size + ((batch.toList.drop start).filter fun e =>
        match e.change with
        | .rules (.cast (.spellCast spellSnap casterP _)) =>
          let castObj := findTriggerEventObj post spellSnap
          !(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
            post.stillInGame casterP && (casterP == srcCtrl) &&
            !GameEvent.isUncastStackCopy post.events castObj.id
        | _ => false).length := by
    intro k
    induction k with
    | zero =>
      intro start acc hk
      have hge : batch.size ≤ start := by omega
      have hdrop : batch.toList.drop start = [] := List.drop_eq_nil_of_le (by simpa using hge)
      simp [List.range', hdrop]
    | succ m ih =>
      intro start acc hk
      have hlt : start < batch.size := by omega
      have hget : batch[start]? = some (batch[start]'hlt) := Array.getElem?_eq_getElem hlt
      have hdrop : batch.toList.drop start = (batch[start]'hlt) :: batch.toList.drop (start + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hlt)]
        rfl
      rw [List.range'_succ, List.foldl_cons, hget, Option.bind_some, hdrop, List.filter_cons]
      have hm : m = batch.size - (start + 1) := by omega
      rw [ih (start + 1) _ hm]
      unfold incrementCastHitAt
      cases hch : (batch[start]'hlt).change with
      | engine _ => simp
      | rules r =>
        cases r with
        | cast c =>
          cases c with
          | spellCast spellSnap casterP _ =>
            dsimp only
            by_cases h1 : (!(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
                (post.stillInGame casterP && (casterP == srcCtrl))) = true
            · rcases (Bool.and_eq_true _ _).mp h1 with ⟨hn, h1r⟩
              rcases (Bool.and_eq_true _ _).mp h1r with ⟨hlv, heq⟩
              by_cases h2 : (!GameEvent.isUncastStackCopy post.events
                  (findTriggerEventObj post spellSnap).id) = true
              · simp only [hn, hlv, heq, h2, Bool.and_self, ↓reduceIte, Array.size_push,
                  List.length_cons]
                omega
              · have h2f : (!GameEvent.isUncastStackCopy post.events
                    (findTriggerEventObj post spellSnap).id) = false :=
                  Bool.eq_false_iff.mpr h2
                simp only [h1, h2f, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            · have hfalse : (!(spellSnap.name.isEmpty && !spellSnap.faceDown) &&
                  post.stillInGame casterP && (casterP == srcCtrl) &&
                  !GameEvent.isUncastStackCopy post.events
                    (findTriggerEventObj post spellSnap).id) = false := by
                apply Bool.eq_false_iff.mpr
                intro hc
                rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
                exact h1 (by simp [hc.1.1.1, hc.1.1.2, hc.1.2])
              simp only [h1, hfalse, Bool.false_eq_true, ↓reduceIte]
          | _ => simp
        | _ => simp
  have h0 := hcount batch.size 0 #[] (by omega)
  rw [h0]
  simp only [Array.size_empty, Nat.zero_add, List.drop_zero]
  rw [← Array.length_toList, Array.toList_filter]

/-! ### 6. CR 702.191a / CR 107.1b / CR 603.4 / CR 608.2a / CR 608.2i — Intervening-`"If"` at Trigger Time & Resolution Time, Stack Queueing & `applyTriggeredAbility` -/

/-- CR 702.191a / CR 603.4: Exact `evalTriggerCond` evaluation of `incrementInterveningIf` for a
live non-LKI source `src` (`g.findLiveSourceObject? src.id = some src`, `src.isLkiSnapshot = false`)
and triggering spell `spellObj`, for both `causeController = none` (resolution time) and
`causeController = some actor` (trigger time). -/
theorem evalTriggerCond_incrementInterveningIf_live (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false) :
    g.evalTriggerCond controller (some src) (some spellObj)
      KeywordAbility.incrementInterveningIf none causeController =
      (g.isCreature src &&
        (decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotPower src) ||
         decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotToughness src))) := by
  unfold evalTriggerCond
  dsimp only
  simp only [hnotLki, Bool.false_eq_true, ↓reduceIte, hlive]
  cases causeController with
  | none =>
    unfold evalStaticCondL5 evalStaticCondCore
    change EvalExpr.evalConditionWith _ g _ KeywordAbility.incrementInterveningIf = _
    simpa [snapshotPower, snapshotToughness] using
      (EvalExpr.evalConditionWith_incrementInterveningIf_live _ g _ src spellObj
        (fun _ o => g.snapshotPT o) rfl rfl rfl rfl hnotLki)
  | some actor =>
    change EvalExpr.evalConditionWith _ g _ KeywordAbility.incrementInterveningIf = _
    simpa [snapshotPower, snapshotToughness] using
      (EvalExpr.evalConditionWith_incrementInterveningIf_live _ g _ src spellObj
        (fun st o => st.snapshotPT o) rfl rfl rfl rfl hnotLki)

/-- CR 702.191a / CR 107.1b / CR 603.4: Trigger-time CR 603.4 intervening-`"if"` characterization
for `incrementTrigger`: `g.triggerConditionHolds` holds on a live non-LKI source `src` and
triggering spell `spellObj` if and only if `src` is a creature AND the total mana spent to cast
`spellObj` is strictly greater than `g.snapshotPower src` OR strictly greater than
`g.snapshotToughness src`. -/
theorem triggerConditionHolds_increment_live (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false) :
    g.triggerConditionHolds controller KeywordAbility.incrementTrigger
      (some spellObj) (some src) causeController =
      (g.isCreature src &&
        (decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotPower src) ||
         decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotToughness src))) := by
  unfold triggerConditionHolds
  have h1 : KeywordAbility.incrementTrigger.optionalOnceEachTurn = false := rfl
  have h2 : KeywordAbility.incrementTrigger.pattern.outerWhenConds = #[] := rfl
  have h3 : KeywordAbility.incrementTrigger.interveningIf? = some KeywordAbility.incrementInterveningIf := rfl
  simp only [h1, Bool.not_false, Bool.true_or, h2, h3, Option.all, Array.all_empty,
    Bool.true_and]
  exact evalTriggerCond_incrementInterveningIf_live g controller src spellObj causeController hlive hnotLki

/-- CR 702.191a / CR 603.4: Increment does NOT trigger when `src` is not a creature (e.g., an
uncrewed Vehicle or noncreature permanent). -/
theorem triggerConditionHolds_increment_noncreature_false (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hnotCrea : g.isCreature src = false) :
    g.triggerConditionHolds controller KeywordAbility.incrementTrigger
      (some spellObj) (some src) causeController = false := by
  rw [triggerConditionHolds_increment_live g controller src spellObj causeController hlive hnotLki,
    hnotCrea]
  rfl

/-- CR 702.191a / CR 603.4: Increment does NOT trigger when the mana spent to cast `spellObj` is
`≤ power` AND `≤ toughness` (including casting a 0-mana spell with a 0/2 creature). -/
theorem triggerConditionHolds_increment_insufficient_mana_false (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hleP : Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size ≤ g.snapshotPower src)
    (hleT : Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size ≤ g.snapshotToughness src) :
    g.triggerConditionHolds controller KeywordAbility.incrementTrigger
      (some spellObj) (some src) causeController = false := by
  rw [triggerConditionHolds_increment_live g controller src spellObj causeController hlive hnotLki]
  have h1 : decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotPower src) = false :=
    decide_eq_false (by omega)
  have h2 : decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotToughness src) = false :=
    decide_eq_false (by omega)
  rw [h1, h2]
  simp

/-- CR 702.191a / CR 107.1b / CR 603.4: Increment triggers whenever `src` is a creature and the
mana spent to cast `spellObj` is strictly greater than `src`'s signed power (even if `≤ toughness`,
or even with 0 mana spent against negative power). -/
theorem triggerConditionHolds_increment_gt_power_true (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hcrea : g.isCreature src = true)
    (hgtP : Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotPower src) :
    g.triggerConditionHolds controller KeywordAbility.incrementTrigger
      (some spellObj) (some src) causeController = true := by
  rw [triggerConditionHolds_increment_live g controller src spellObj causeController hlive hnotLki,
    hcrea, decide_eq_true hgtP]
  rfl

/-- CR 702.191a / CR 107.1b / CR 603.4: Increment triggers whenever `src` is a creature and the
mana spent to cast `spellObj` is strictly greater than `src`'s signed toughness (even if `≤ power`,
or even with 0 mana spent against negative toughness). -/
theorem triggerConditionHolds_increment_gt_toughness_true (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (causeController : Option PlayerId := none)
    (hlive : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hcrea : g.isCreature src = true)
    (hgtT : Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotToughness src) :
    g.triggerConditionHolds controller KeywordAbility.incrementTrigger
      (some spellObj) (some src) causeController = true := by
  rw [triggerConditionHolds_increment_live g controller src spellObj causeController hlive hnotLki,
    hcrea, decide_eq_true hgtT, Bool.or_true]
  rfl

private theorem mem_putObject_objects_inc (g0 : Game) (o : GameObject) :
    o ∈ (g0.putObject o).objects := by
  unfold Game.putObject
  dsimp only
  split
  · next i h =>
    dsimp only
    have hi := Game.findObjectIdx?_lt _ o.id i h
    exact Array.mem_iff_getElem.mpr ⟨i, by rw [Array.size_set]; exact hi, by simp⟩
  · exact Array.mem_push_self

/-- CR 702.191a / CR 603.3: Putting an Increment triggered ability onto the stack via
`applyTriggerQueueEvent` places a fresh stack object recording `sourceId`, `triggerCauseId = some spellId`,
and `triggeredAbility = some KeywordAbility.incrementTrigger`. -/
theorem applyTriggerQueueEvent_putOnStack_increment (g : Game) (stackObj : ObjectId)
    (source : EventObject) (controller : PlayerId) (spec : StackTriggerSpec)
    (evIdx? : Option Nat) (srcId spellId : ObjectId)
    (hfresh : g.findObjectIdx? stackObj = none)
    (hsrc : spec.sourceId = some srcId)
    (hcause : spec.triggerCauseId = some spellId)
    (hab : spec.triggeredAbility = some KeywordAbility.incrementTrigger) :
    let g' := g.applyTriggerQueueEvent (.putOnStack stackObj source controller spec) evIdx?
    ∃ obj ∈ g'.objects,
      obj.id = stackObj ∧ obj.zone = .stack ∧
      obj.sourceId = some srcId ∧
      obj.triggerCauseId = some spellId ∧
      obj.triggeredAbility = some KeywordAbility.incrementTrigger := by
  intro g'
  dsimp only [g']
  unfold applyTriggerQueueEvent
  simp only [hfresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, mem_putObject_objects_inc g _, rfl, rfl, ?_, hcause, hab⟩
  simp [hsrc]

/-- CR 702.191a / CR 603.4: Resolution-time `triggerInterveningHolds` characterization for
`incrementTrigger` when `src` is live (`g.findLiveSourceObject? src.id = some src`,
`src.isLkiSnapshot = false`) and the triggering spell `spellObj` (`spellObj.id = spellId`) is still
live on the stack (`g.findLiveSourceObject? spellId = some spellObj`). -/
theorem triggerInterveningHolds_increment_live_spell (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (targets : Array Target := #[]) (lkp : Option Int := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hliveSpell : g.findLiveSourceObject? spellObj.id = some spellObj) :
    g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some src.id) targets lkp
      (some spellObj.id) none =
      (g.isCreature src &&
        (decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotPower src) ||
         decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotToughness src))) := by
  unfold triggerInterveningHolds
  dsimp only [KeywordAbility.incrementTrigger]
  have hdsSrc : g.damageSourceById? src.id = some src := by
    unfold damageSourceById?
    rw [hliveSrc]
    rfl
  have hdsSpell : g.damageSourceById? spellObj.id = some spellObj := by
    unfold damageSourceById?
    rw [hliveSpell]
    rfl
  simp only [Option.bind_some, hdsSrc, hdsSpell, Option.orElse_some]
  exact evalTriggerCond_incrementInterveningIf_live g controller src spellObj none hliveSrc hnotLki

/-- CR 702.191a / CR 603.4 / CR 608.2a / CR 608.2i: Resolution-time `triggerInterveningHolds`
characterization when the triggering spell `spellId` ALREADY LEFT THE STACK before Increment
resolves (e.g., countered, exiled, or bounced: `g.findLiveSourceObject? spellId = none` and
`g.lastKnownBefore? spellId = some spellEo` with `spellEo.id = some spellId`): `lastKnownBefore?`
recovers `spellId` so Increment still evaluates `manaUnitsSpentOn g.events spellId` (CR 608.2i
information about the earlier cast action) against `src`'s current Layer-7 power and toughness
during the CR 603.4 / CR 608.2a intervening-`"if"` recheck. -/
theorem triggerInterveningHolds_increment_departed_spell (g : Game) (controller : PlayerId)
    (src : GameObject) (spellId : ObjectId) (spellEo : EventObject)
    (targets : Array Target := #[]) (lkp : Option Int := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hgoneSpell : g.findLiveSourceObject? spellId = none)
    (hlkiSpell : g.lastKnownBefore? spellId = some spellEo)
    (heoId : spellEo.id = some spellId) :
    g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some src.id) targets lkp
      (some spellId) none =
      (g.isCreature src &&
        (decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellId).size > g.snapshotPower src) ||
         decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellId).size > g.snapshotToughness src))) := by
  unfold triggerInterveningHolds
  dsimp only [KeywordAbility.incrementTrigger]
  have hdsSrc : g.damageSourceById? src.id = some src := by
    unfold damageSourceById?
    rw [hliveSrc]
    rfl
  let lkiObj := damageSourceObjectFromLki spellEo
    (prepared := if spellEo.copiable.isSome then none else g.wasPreparedAtDeparture? spellId)
  have hdsSpell : g.damageSourceById? spellId = some lkiObj := by
    unfold damageSourceById?
    rw [hgoneSpell, Option.orElse_none, hlkiSpell]
    rfl
  have hlkiId : lkiObj.id = spellId := by
    dsimp only [lkiObj]
    unfold damageSourceObjectFromLki lkiEventObjectAsGameObject
    simp [heoId]
  simp only [Option.bind_some, hdsSrc, hdsSpell, Option.orElse_some]
  change g.evalTriggerCond controller (some src) (some lkiObj) KeywordAbility.incrementInterveningIf = _
  rw [evalTriggerCond_incrementInterveningIf_live g controller src lkiObj none hliveSrc hnotLki,
    hlkiId]

/-- CR 702.191a / CR 603.4: If `src` stopped being a creature before resolution
(`g.isCreature src = false`), `triggerInterveningHolds` returns `false`. -/
theorem triggerInterveningHolds_increment_noncreature_false (g : Game) (controller : PlayerId)
    (src : GameObject) (spellId : ObjectId) (targets : Array Target := #[])
    (lkp : Option Int := none) (causeSt : Option Status := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hnotCrea : g.isCreature src = false) :
    g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some src.id) targets lkp
      (some spellId) causeSt = false := by
  unfold triggerInterveningHolds
  dsimp only [KeywordAbility.incrementTrigger]
  have hdsSrc : g.damageSourceById? src.id = some src := by
    unfold damageSourceById?
    rw [hliveSrc]
    rfl
  simp only [Option.bind_some, hdsSrc, Option.orElse_some]
  change g.evalTriggerCond controller (some src) _ KeywordAbility.incrementInterveningIf = false
  unfold evalTriggerCond
  simp only [hnotLki, Bool.false_eq_true, ↓reduceIte, hliveSrc]
  unfold evalStaticCondL5 evalStaticCondCore
  exact EvalExpr.evalConditionWith_incrementInterveningIf_noncreature _ g _ src rfl rfl hnotCrea

/-- CR 702.191a / CR 603.4: If `src` was pumped while Increment was on the stack so that both
`manaSpent ≤ g.snapshotPower src` and `manaSpent ≤ g.snapshotToughness src`,
`triggerInterveningHolds` returns `false` on resolution. -/
theorem triggerInterveningHolds_increment_pumped_above_false (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (targets : Array Target := #[]) (lkp : Option Int := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hliveSpell : g.findLiveSourceObject? spellObj.id = some spellObj)
    (hleP : Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size ≤ g.snapshotPower src)
    (hleT : Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size ≤ g.snapshotToughness src) :
    g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some src.id) targets lkp
      (some spellObj.id) none = false := by
  rw [triggerInterveningHolds_increment_live_spell g controller src spellObj targets lkp
    hliveSrc hnotLki hliveSpell]
  have h1 : decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotPower src) = false :=
    decide_eq_false (by omega)
  have h2 : decide (Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotToughness src) = false :=
    decide_eq_false (by omega)
  rw [h1, h2]
  simp

/-- CR 702.191a / CR 603.4: If `src`'s stats changed while Increment was on the stack (e.g., via a
`+2 / -2` pump) so that `manaSpent ≤ g.snapshotPower src` yet `manaSpent > g.snapshotToughness src`
(while `src` remains a creature), `triggerInterveningHolds` STILL returns `true` on resolution. -/
theorem triggerInterveningHolds_increment_swap_still_true (g : Game) (controller : PlayerId)
    (src spellObj : GameObject) (targets : Array Target := #[]) (lkp : Option Int := none)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hliveSpell : g.findLiveSourceObject? spellObj.id = some spellObj)
    (hcrea : g.isCreature src = true)
    (hgtT : Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size > g.snapshotToughness src) :
    g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some src.id) targets lkp
      (some spellObj.id) none = true := by
  rw [triggerInterveningHolds_increment_live_spell g controller src spellObj targets lkp
    hliveSrc hnotLki hliveSpell, hcrea, decide_eq_true hgtT, Bool.or_true]
  rfl

/-- CR 702.191a / CR 603.4 / CR 702.26b: When `sourceId` has no live source object and no prior
departure snapshot (`damageSourceById? sid = none`, e.g., a phased-out permanent with no prior zone
move), `evalTriggerCond` falls back to the noncreature sentinel object (`types = #[]`), so
`triggerInterveningHolds` returns `false`. -/
theorem triggerInterveningHolds_increment_noSource_false (g : Game) (controller : PlayerId)
    (sid : ObjectId) (spellId : ObjectId) (targets : Array Target := #[])
    (lkp : Option Int := none) (causeSt : Option Status := none)
    (hgone : g.damageSourceById? sid = none)
    (hnoSentinelType : g.isCreature
      { printed := { name := "", types := #[] }, id := noSourceSentinelId,
        owner := controller, controller := some controller, zone := .command } = false) :
    g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some sid) targets lkp
      (some spellId) causeSt = false := by
  unfold triggerInterveningHolds
  dsimp only [KeywordAbility.incrementTrigger]
  simp only [Option.bind_some, hgone, Option.orElse_some]
  change g.evalTriggerCond controller none _ KeywordAbility.incrementInterveningIf = false
  unfold evalTriggerCond
  dsimp only
  unfold evalStaticCondL5 evalStaticCondCore
  exact EvalExpr.evalConditionWith_incrementInterveningIf_noncreature _ g _ _ rfl rfl hnoSentinelType

/-- CR 702.191a / CR 603.4: When `triggerInterveningHolds` returns `false` on resolution,
`Game.applyTriggeredAbility` on `incrementTrigger` skips `applyUnifiedAbility`, emits zero events,
leaves `objects`/`players`/`activeEffects` unchanged, and logs `"{srcName}'s ability has no effect"`. -/
theorem applyTriggeredAbility_increment_intervening_false (g : Game) (controller : PlayerId)
    (sourceId : Option ObjectId) (targets : Array Target := #[])
    (dividedDamage : Array Nat := #[]) (lkp : Option Int := none) (lkt : Option Int := none)
    (sourceName : String := "")
    (hfail : g.triggerInterveningHolds controller KeywordAbility.incrementTrigger sourceId targets lkp
      (g.resolvingAbilityObject?.bind (·.triggerCauseId))
      (g.resolvingAbilityObject?.bind (·.triggerCauseStatus)) = false) :
    g.applyTriggeredAbility controller KeywordAbility.incrementTrigger sourceId targets
      dividedDamage lkp lkt sourceName =
      g.logMsg s!"{g.effectSourceName sourceId}'s ability has no effect" := by
  unfold applyTriggeredAbility
  have hopt : KeywordAbility.incrementTrigger.optionalOnceEachTurn = false := rfl
  have hsome : KeywordAbility.incrementTrigger.interveningIf?.isSome = true := rfl
  rw [hopt, hsome, hfail]
  rfl

/-- CR 702.191a / CR 603.4: When `triggerInterveningHolds` returns `true` on resolution (with no
divided damage), `Game.applyTriggeredAbility` on `incrementTrigger` dispatches directly to
`Game.applyUnifiedAbility` on `incrementTrigger.effect`. -/
theorem applyTriggeredAbility_increment_intervening_true (g : Game) (controller : PlayerId)
    (sourceId : Option ObjectId) (targets : Array Target := #[])
    (lkp : Option Int := none) (lkt : Option Int := none) (sourceName : String := "")
    (hhold : g.triggerInterveningHolds controller KeywordAbility.incrementTrigger sourceId targets lkp
      (g.resolvingAbilityObject?.bind (·.triggerCauseId))
      (g.resolvingAbilityObject?.bind (·.triggerCauseStatus)) = true) :
    g.applyTriggeredAbility controller KeywordAbility.incrementTrigger sourceId targets
      #[] lkp lkt sourceName =
      let chosenX :=
        g.resolvingAbility.bind g.chosenXOf?
          <|> sourceId.bind g.monstrosityXOf?
          <|> sourceId.bind g.chosenXOf?
      g.applyUnifiedAbility controller KeywordAbility.incrementTrigger.effect targets sourceId lkp
        (chosenX := chosenX) (lastKnownToughness := lkt) := by
  unfold applyTriggeredAbility
  have hopt : KeywordAbility.incrementTrigger.optionalOnceEachTurn = false := rfl
  have hsome : KeywordAbility.incrementTrigger.interveningIf?.isSome = true := rfl
  simp only [hopt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hsome, hhold, Bool.not_true,
    Bool.and_false, Array.isEmpty_empty]

/-! ### 7. CR 702.191a–b / CR 110.1 / CR 113.6 / CR 603.2d / CR 702.26b / CR 800.4d — Zone Scope, Trigger Doubling, Departed-Controller Suppression & Phased-Out Exclusion -/

/-- CR 113.6 / CR 702.191a: `incrementTrigger` is active exclusively on the battlefield. -/
theorem incrementTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.incrementTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_inc (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source
    causeEv? matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 603.2d / CR 702.191a: An attack-trigger-only doubler static contributes `0` extra trigger
copies when the triggering event is `GameEvent.spellCast`. -/
theorem extraTriggerCopies_increment_attackDoubler_zero (g : Game) (controller caster : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (thisCombatOnly : Bool) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount thisCombatOnly)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.incrementTrigger.pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.spellCast turn caster eo fromZ cause))
    (some KeywordAbility.incrementTrigger.pattern)
    sc extra (some (.attackedWith pred minCount thisCombatOnly)) incEmb hsrcBf hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_spellCast g doubler controller
      pred minCount thisCombatOnly turn caster eo fromZ cause
      (some KeywordAbility.incrementTrigger.pattern)) hnoEff

/-- CR 603.2d / CR 702.191a: A damage-trigger-only doubler static contributes `0` extra trigger
copies when the triggering event is `GameEvent.spellCast`. -/
theorem extraTriggerCopies_increment_damageDoubler_zero (g : Game) (controller caster : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat)
    (combatOnly noncombatOnly : Bool) (minAmt : Nat) (srcPred? : Option ObjectPred) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb))])
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.incrementTrigger.pattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.spellCast turn caster eo fromZ cause))
    (some KeywordAbility.incrementTrigger.pattern)
    sc extra (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb hsrcBf hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_spellCast g doubler controller
      combatOnly noncombatOnly minAmt srcPred? turn caster eo fromZ cause
      (some KeywordAbility.incrementTrigger.pattern)) hnoEff

/-- CR 603.2d / CR 702.191a: A cast-trigger doubler static whose spell predicate matches
`lkiEventObjectAsGameObject eo` and whose scope matches `source` adds at least `extra` trigger
copies on `GameEvent.spellCast`. -/
theorem extraTriggerCopies_increment_castDoubler_adds (g : Game) (controller caster : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra (some (.castSpell pred)) incEmb))])
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject eo) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.incrementTrigger.pattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.spellCast turn caster eo fromZ cause))
    (some KeywordAbility.incrementTrigger.pattern)
    sc extra (some (.castSpell pred)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_castSpell g doubler controller caster pred turn eo fromZ
      cause (some KeywordAbility.incrementTrigger.pattern) hpred) hscope

/-- CR 603.2d / CR 702.191a: A cast-or-copy-spell doubler static when `caster = controller`,
`pred` matches `lkiEventObjectAsGameObject eo`, and `sc` matches `source` adds at least `extra`
trigger copies on `GameEvent.spellCast`. -/
theorem extraTriggerCopies_increment_castOrCopyDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra (some (.castOrCopySpell pred)) incEmb))])
    (hpred : g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject eo) pred = true)
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn controller eo fromZ cause))
      (matchedPat? := some KeywordAbility.incrementTrigger.pattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.spellCast turn controller eo fromZ cause))
    (some KeywordAbility.incrementTrigger.pattern)
    sc extra (some (.castOrCopySpell pred)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_castOrCopySpell_cast g doubler controller pred turn eo
      fromZ cause (some KeywordAbility.incrementTrigger.pattern) hpred) hscope

/-- CR 603.2d / CR 702.191a: An event-agnostic permanent trigger doubler static whose scope
matches `source` adds at least `extra` trigger copies on `GameEvent.spellCast`. -/
theorem extraTriggerCopies_increment_unfilteredDoubler_adds (g : Game)
    (controller caster : PlayerId) (source doubler : GameObject) (turn : Nat) (eo : EventObject)
    (fromZ : Zone) (cause : Option EventCause) (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.incrementTrigger.pattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    (some (GameEvent.spellCast turn caster eo fromZ cause))
    (some KeywordAbility.incrementTrigger.pattern)
    sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.191a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies on `GameEvent.spellCast`. -/
theorem extraTriggerCopies_increment_activeEffect_adds (g : Game) (controller caster : PlayerId)
    (source : GameObject) (turn : Nat) (eo : EventObject) (fromZ : Zone)
    (cause : Option EventCause) (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.spellCast turn caster eo fromZ cause))
      (matchedPat? := some KeywordAbility.incrementTrigger.pattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source
    (some (GameEvent.spellCast turn caster eo fromZ cause))
    (some KeywordAbility.incrementTrigger.pattern) eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.191a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when all
candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_inc (g : Game) (wts : Array WaitingTrigger)
    (hdep : ∀ wt ∈ wts, g.stillInGame wt.controller = false) :
    g.enqueueWaitingTriggers wts = g := by
  unfold enqueueWaitingTriggers
  have hemp : (wts.filter (fun wt => g.stillInGame wt.controller)).isEmpty = true := by
    rw [Array.isEmpty_iff]
    apply Array.ext'
    rw [Array.toList_filter]
    exact List.filter_eq_nil_iff.mpr fun wt hwt => by
      simp [hdep wt (Array.mem_toList_iff.mp hwt)]
  simp [hemp]

/-- CR 110.1 / CR 702.26b: `Game.battlefield` contains exactly phased-in objects in
`g.zoneObjects .battlefield`. -/
theorem mem_battlefield_iff_inc (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 702.26b: A phased-out permanent never appears in `Game.battlefield`, so it cannot trigger
Increment while phased out. -/
theorem not_mem_battlefield_of_phasedOut_inc (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_inc]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

private theorem zoneKind_beq_battlefield_iff_inc (zk : ZoneKind) :
    (zk == ZoneKind.battlefield) = true ↔ zk = .battlefield := by
  cases zk <;> decide

private theorem zone_eq_battlefield_of_mem_zoneObjects_battlefield_inc (g : Game) (o : GameObject)
    (ho : o ∈ g.zoneObjects .battlefield) : o.zone = .battlefield := by
  have hkind : o.zone.kind = .battlefield := by
    dsimp only [Game.zoneObjects] at ho
    split at ho
    · split at ho
      · rcases Array.mem_filterMap.mp ho with ⟨id, _, hmap⟩
        split at hmap
        · split at hmap
          next hk =>
            cases Option.some.inj hmap
            exact (zoneKind_beq_battlefield_iff_inc _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_battlefield_iff_inc _).mp (Array.mem_filter.mp ho).2
    · exact (zoneKind_beq_battlefield_iff_inc _).mp (Array.mem_filter.mp ho).2
  cases hz : o.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- Every member of `Game.battlefield` satisfies `o.isOnBattlefield = true`. -/
theorem isOnBattlefield_of_mem_battlefield_inc (g : Game) (o : GameObject)
    (hmem : o ∈ g.battlefield) :
    o.isOnBattlefield = true := by
  rcases (mem_battlefield_iff_inc g o).mp hmem with ⟨hz, hph⟩
  have hzone := zone_eq_battlefield_of_mem_zoneObjects_battlefield_inc g o hz
  simp [GameObject.isOnBattlefield, hzone, hph]
  rfl

/-! ### 8. CR 702.191a–b / CR 101.2 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 / CR 616.1 / CR 702.26b — Trigger Resolution, Counter Placement, Prevention & Replacements -/

/-- CR 110.1 / CR 702.191a: With no `sourceId`, `resolveLiveObjects` on `.this` returns `#[]`. -/
theorem resolveLiveObjects_this_noSource_inc (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    resolveLiveObjects g (interpEnv g ctx) .this = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_this]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps interpEnv EvalEnv.ofInterpCtx
  dsimp only
  rw [hsrc]
  cases ctx.sourceSnapshot with
  | none =>
    cases ctx.lastKnownPower <;> cases ctx.lastKnownToughness <;> rfl
  | some eo =>
    cases ctx.lastKnownPower <;> cases ctx.lastKnownToughness <;> rfl

/-- CR 110.1 / CR 113.7a / CR 400.7 / CR 702.191a: When the Increment source permanent has left
the battlefield before resolution (`g.findLiveSourceObject? sid = none`), `resolveLiveObjects` on
`.this` returns `#[]` regardless of any LKI snapshots. -/
theorem resolveLiveObjects_this_departed_inc (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    resolveLiveObjects g (interpEnv g ctx) .this = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_this]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps
  dsimp only
  have hsid : (interpEnv g ctx).sourceId = some sid := by
    unfold interpEnv EvalEnv.ofInterpCtx; dsimp only; exact hsrc
  have hlb : (interpEnv g ctx).lookBackState? = none := by
    unfold interpEnv EvalEnv.ofInterpCtx; rfl
  rw [hsid]
  dsimp only
  unfold EvalExpr.resolveObjectView? EvalExpr.boardState
  rw [hlb]
  dsimp only [Option.getD]
  cases h1 : Option.map Prod.snd ((interpEnv g ctx).lkiObjects.find? (fun x => x.1 == sid)) with
  | some eo => rfl
  | none =>
    rw [hgone]
    dsimp only
    cases h2 : (interpEnv g ctx).lkiOf? sid with
    | some eo => rfl
    | none =>
      cases h3 : Option.map ObjectView.lki (g.lastKnownBefore? sid) with
      | some v =>
        cases hv : g.lastKnownBefore? sid with
        | none => rw [hv] at h3; cases h3
        | some eo =>
          rw [hv] at h3
          simp only [Option.map_some, Option.some.injEq] at h3
          subst h3
          rfl
      | none =>
        cases (interpEnv g ctx).sourceSnapshot <;> rfl

/-- CR 110.1 / CR 702.191a: When the Increment source permanent is still live
(`g.findLiveSourceObject? sid = some src`) and not overridden by a trigger LKI entry,
`resolveLiveObjects` on `.this` resolves to `#[src]`. -/
theorem resolveLiveObjects_this_live_inc (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src) :
    resolveLiveObjects g (interpEnv g ctx) .this = #[src] := by
  unfold resolveLiveObjects EvalExpr.evalObjects
  rw [EvalExpr.evalObjectsWith_this]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps
  dsimp only
  have hsid : (interpEnv g ctx).sourceId = some sid := by
    unfold interpEnv EvalEnv.ofInterpCtx; dsimp only; exact hsrc
  have hlb : (interpEnv g ctx).lookBackState? = none := by
    unfold interpEnv EvalEnv.ofInterpCtx; rfl
  have hlkiEnv : (interpEnv g ctx).lkiObjects.find? (fun x => x.1 == sid) = none := by
    unfold interpEnv EvalEnv.ofInterpCtx; dsimp only; exact hlki
  rw [hsid]
  dsimp only
  unfold EvalExpr.resolveObjectView? EvalExpr.boardState
  rw [hlb, hlkiEnv]
  dsimp only [Option.getD, Option.map_none]
  rw [hlive]
  rfl

/-- CR 110.1 / CR 702.191a: Resolving `incrementTrigger`'s `PermanentOp` with no `sourceId` logs
`"The triggered ability's source is no longer in play. No counter is put."` and emits zero counter
events. -/
theorem execPermanent_increment_noSource (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_noSource_inc g ctx hsrc]
  rfl

/-- CR 400.7 / CR 113.7a / CR 702.191a: Resolving `incrementTrigger`'s `PermanentOp` after the
source permanent has left the battlefield (`findLiveSourceObject? sid = none`) places NO counter
and emits zero counter events (regardless of LKI snapshots). -/
theorem execPermanent_increment_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_departed_inc g ctx sid hsrc hgone]
  rfl

/-- CR 400.7 / CR 702.26b / CR 702.191a: Resolving `incrementTrigger`'s `PermanentOp` when the
source permanent is not phased in on the battlefield (`src.isOnBattlefield = false`) places NO
counter and emits zero counter events. -/
theorem execPermanent_increment_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_live_inc g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[] := by
    apply Array.ext'
    simp [hnotBf]
  rw [hfilt]
  rfl

/-- CR 702.191a / CR 113.7a / CR 115.10a / CR 122.1: For a singleton phased-in battlefield permanent
`src`, `execCounterOpStep` for Increment's `.put .plusOnePlusOne (.const 1) false` reduces directly
to `(g.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some cause), #[])`—
without re-checking Increment (CR 113.7a) or targeting/Shroud/Protection (CR 115.10a). -/
theorem execCounterOpStep_increment_singleton (g : Game) (ctx : InterpCtx)
    (src : GameObject) (cause : EventCause)
    (hfind : g.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true) :
    execCounterOpStep g ctx #[src.id] (.put .plusOnePlusOne (.const 1) false) cause =
      (g.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some cause), #[]) := by
  unfold execCounterOpStep
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hne : (#[src.id] : Array ObjectId).isEmpty = false := rfl
  have hsz : (#[src.id] : Array ObjectId).size = 1 := rfl
  have hget : (#[src.id] : Array ObjectId)[0]? = some src.id := rfl
  have hnc : (CounterKind.plusOnePlusOne == CounterKind.charge) = false := rfl
  have hp : (CounterKind.plusOnePlusOne == CounterKind.plusOnePlusOne) = true := rfl
  have hval : EvalExpr.evalValue g (interpEnv g ctx) (.const 1) = 1 :=
    EvalExpr.evalValueWith_const_inc EvalExpr.fullOps g (interpEnv g ctx) 1
  have hrem : ((#[src.id] : Array ObjectId).extract 1 1).isEmpty = true := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hsz, Std.Legacy.Range.size, Nat.sub_zero,
    Nat.div_one, List.range', List.forIn_cons, List.forIn_nil, hget, hfind,
    hbf, Bool.true_or, hnc, hp, hval, Int.toNat_one, Nat.zero_lt_one, Bool.false_and,
    hrem, Bool.not_true]
  by_cases hp1 : (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).sbaPaused = true
  · simp [hp1, pure, bind]
  · by_cases hp2 :
        ((g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).pending != g.pending &&
          (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).pending != Pending.none ||
         (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).afterRandom != g.afterRandom &&
          (g.addPlusOnePlusOneTo src 1 false (some ctx.controller) (some cause)).afterRandom != AfterRandom.none) = true
    · simp [hp1, hp2, pure, bind]
    · simp [hp1, hp2, pure, bind]

/-- CR 702.191a / CR 113.7a / CR 115.10a / CR 122.1: End-to-end `execPermanent` reduction for
`incrementTrigger` when `src` is live and phased in on the battlefield: runs
`execCounterOpStep` inside a single `withBatchReturn (some (interpCause g ctx))` batch. -/
theorem execPermanent_increment_live_on_battlefield (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execPermanent g ctx (.modifyCounters (.put .plusOnePlusOne (.const 1) false) .this none) =
      let cause := interpCause g ctx
      let (g1, cs) := g.withBatchReturn (some cause) fun g' =>
        execCounterOpStep g' ctx #[src.id] (.put .plusOnePlusOne (.const 1) false) cause
      (g1, none, cs) := by
  rw [execPermanent_modifyCounters_put_plusOnePlusOne_const_this]
  dsimp only
  rw [resolveLiveObjects_this_live_inc g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    apply Array.ext'
    simp [hbf]
  rw [hfilt]
  simp

/-- CR 702.191a: Inside the `withBatchReturn` body of `execPermanent_increment_live_on_battlefield`,
`execCounterOpStep` reduces directly to `addPlusOnePlusOneTo src 1`. -/
theorem execPermanent_increment_live_batch_body (g g' : Game) (ctx : InterpCtx)
    (src : GameObject)
    (hfind : g'.findObject? src.id = some src)
    (hbf : src.isOnBattlefield = true) :
    execCounterOpStep g' ctx #[src.id] (.put .plusOnePlusOne (.const 1) false) (interpCause g ctx) =
      (g'.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some (interpCause g ctx)), #[]) :=
  execCounterOpStep_increment_singleton g' ctx src (interpCause g ctx) hfind hbf

/-- CR 101.2 / CR 702.191a: When `g.cantHaveCountersPutOn target .plusOnePlusOne = true`
(e.g., *Solemnity*), `replaceCountersPutChoice` returns `0` counters and no replacement prompt. -/
theorem replaceCountersPutChoice_cantHaveCountersPutOn_inc (g : Game) (target : GameObject)
    (n : Nat) (putter : Option PlayerId) (entersWith : Bool) (cause : Option EventCause) :
    g.cantHaveCountersPutOn target .plusOnePlusOne = true →
    g.replaceCountersPutChoice target .plusOnePlusOne n (putter := putter)
        (entersWith := entersWith) (cause := cause) =
      (0, #[], cause, none, g.replacementOrder) := by
  intro hcant
  unfold replaceCountersPutChoice
  simp [hcant]

/-- CR 101.2 / CR 702.191a: When `g.cantHaveCountersPutOn src .plusOnePlusOne = true`,
`addPlusOnePlusOneTo src 1` places zero counters and leaves `g` completely unchanged. -/
theorem addPlusOnePlusOneTo_increment_cantHaveCountersPutOn (g : Game) (src : GameObject)
    (byPlayer : Option PlayerId) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hcant : g.cantHaveCountersPutOn src .plusOnePlusOne = true) :
    g.addPlusOnePlusOneTo src 1 (entersWith := false) (byPlayer := byPlayer) (cause := cause) = g := by
  unfold addPlusOnePlusOneTo putCountersCore
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and]
  rw [replaceCountersPutChoice_cantHaveCountersPutOn_inc g src 1 _ false cause hcant]
  simp [consumeReplacementOrder]

/-- CR 122.1 / CR 616.1 / CR 702.191a: When `replaceCountersPutChoice` resolves cleanly to `n' > 0`
(either `n' = 1` or scaled under CR 616.1 counter replacements), `addPlusOnePlusOneTo src 1`
records `n'` `+1/+1` counters via `recordCounterPutAndReconcile` and logs the placement. -/
theorem addPlusOnePlusOneTo_increment_resolves (g : Game) (src : GameObject)
    (ctrl : PlayerId) (cause : EventCause)
    (n' : Nat) (applied rem : Array ReplacementId) (cause' : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hrep : g.replaceCountersPutChoice src .plusOnePlusOne 1 (putter := some ctrl)
      (entersWith := false) (cause := some cause) = (n', applied, cause', none, rem))
    (hpos : n' > 0) :
    g.addPlusOnePlusOneTo src 1 (entersWith := false) (byPlayer := some ctrl) (cause := some cause) =
      let g1 := g.consumeReplacementOrder applied
      let finalCause := g1.resolveOptionalCause cause' (fallbackCtrl := some ctrl)
      let g2 := g1.recordCounterPutAndReconcile src .plusOnePlusOne n' (some ctrl) finalCause
      let postObj := (g2.findObject? src.id).getD src
      let after :=
        match g2.findObject? src.id with
        | some cur => cur.status.counterCount .plusOnePlusOne
        | none => src.status.counterCount .plusOnePlusOne + n'
      g2.logPutCounters postObj .plusOnePlusOne n' after .gets := by
  unfold addPlusOnePlusOneTo putCountersCore
  have hne0 : (n' = 0) = False := eq_false (Nat.ne_of_gt hpos)
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and, Option.orElse_some]
  rw [hrep]
  simp only [hne0, ↓reduceIte]
  rfl

/-- CR 616.1 / CR 702.191a: When non-commuting CR 616.1 counter replacements cause
`replaceCountersPutChoice` to return `choice? = some (chooser, choices)`, `addPlusOnePlusOneTo src 1`
pauses via `promptChooseReplacement`. -/
theorem addPlusOnePlusOneTo_increment_replacement_pause (g : Game) (src : GameObject)
    (ctrl : PlayerId) (cause : EventCause)
    (n' : Nat) (applied rem : Array ReplacementId) (cause' : Option EventCause)
    (chooser : PlayerId) (choices : Array ReplacementId)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hrep : g.replaceCountersPutChoice src .plusOnePlusOne 1 (putter := some ctrl)
      (entersWith := false) (cause := some cause) =
      (n', applied, cause', some (chooser, choices), rem)) :
    g.addPlusOnePlusOneTo src 1 (entersWith := false) (byPlayer := some ctrl) (cause := some cause) =
      g.promptChooseReplacement chooser choices
        (.putCounters src.id .plusOnePlusOne 1 (some ctrl) (some cause) (some .gets) false false) := by
  unfold addPlusOnePlusOneTo putCountersCore
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and, Option.orElse_some]
  rw [hrep]

/-- CR 122.1 / CR 702.191a: When no active `.whileSourceHasCounter` control or copy effect watches
`(src.id, .plusOnePlusOne)`, `recordCounterPutAndReconcile` reduces directly to recording
`GameEvent.counters`. -/
theorem recordCounterPutAndReconcile_plusOnePlusOne_clean_inc (g : Game) (src : GameObject)
    (n' : Nat) (putter : Option PlayerId) (finalCause : EventCause)
    (hnoWatch : ∀ p ∈ g.activeEffects,
      (∀ sc ctrl s k, p.2 ≠ .layered sc (.control ctrl) (.whileSourceHasCounter s k)) ∧
      (∀ sc copyVals s k, p.2 ≠ .layered sc (.copy copyVals) (.whileSourceHasCounter s k))) :
    g.recordCounterPutAndReconcile src .plusOnePlusOne n' putter finalCause =
      g.record (GameEvent.counters g.turnNumber putter (g.snapshot src) .plusOnePlusOne n'
        (cause := finalCause)) := by
  unfold recordCounterPutAndReconcile
  have hnotTime : (CounterKind.plusOnePlusOne == CounterKind.time) = false := rfl
  simp only [hnotTime, Bool.false_eq_true, ↓reduceIte]
  split
  · next hcond =>
    exfalso
    rw [Bool.and_eq_true] at hcond
    have hany := hcond.2
    rw [← Array.any_toList, List.any_eq_true] at hany
    rcases hany with ⟨p, hp, hmatch⟩
    have ⟨hnc, hncp⟩ := hnoWatch p (Array.mem_toList_iff.mp hp)
    cases h2 : p.2 with
    | layered sc le d =>
      rw [h2] at hmatch
      cases le with
      | control ctrl =>
        cases d with
        | whileSourceHasCounter s k => exact hnc sc ctrl s k h2
        | _ => exact Bool.noConfusion hmatch
      | copy vals =>
        cases d with
        | whileSourceHasCounter s k => exact hncp sc vals s k h2
        | _ => exact Bool.noConfusion hmatch
      | _ => exact Bool.noConfusion hmatch
    | _ =>
      rw [h2] at hmatch
      exact Bool.noConfusion hmatch
  · rfl

/-! ### 9. CR 702.191a–b / CR 122.1a / CR 514.2 / CR 603.4 / CR 613.4c–d / CR 704.5q — Counter Reducers, Multi-Instance Accumulation & CR 603.4 Re-Check, Layer 7c–7d P/T, Cleanup Persistence & Annihilation -/

private theorem setCounterEventIdx_status_inc (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).status = o.status := by
  unfold GameObject.setCounterEventIdx
  split <;> rfl

private theorem eraseCounterEventIdx_status_inc (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).status = o.status := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

private theorem findEventObjectIdx?_lt_inc (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size :=
  g.option_bind_findObjectIdx?_lt id? i h

/-- CR 122.1 / CR 702.191a: Applying `applyPermanentCounterEvent` for
`(.object eo, .plusOnePlusOne, .put n)` when `findEventObjectIdx? g eo.id = some i` increases
`status.plusOnePlusOne` at index `i` by exact `n`, preserves every other counter kind
`k ≠ .plusOnePlusOne`, preserves `objects.size`, `players`, `activeEffects`, and leaves every other
object `j ≠ i` completely unchanged. -/
theorem applyPermanentCounterEvent_put_plusOnePlusOne_inc (g : Game) (eo : EventObject)
    (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    g'.players = g.players ∧
    g'.activeEffects = g.activeEffects ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + n ∧
      (∀ k : CounterKind, k ≠ .plusOnePlusOne →
        (g'.objects[i]'hi').status.counterCount k = (g.objects[i]'hi).status.counterCount k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    dsimp only
    refine ⟨by simp [Game.setObjectAt], rfl, rfl, by simp [Game.setObjectAt, hi], ?_, ?_, ?_⟩
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.plusOnePlusOne, Status.applyCounterDelta, CounterBag.add_count]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_inc, Status.plusOnePlusOne, Status.applyCounterDelta, CounterBag.add_count]
    · intro k hk
      simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_inc, Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 702.191b: Folding a list of resolved Increment `+1/+1` counter placements `ns : List Nat`
onto permanent `eo` at index `i` adds exact `ns.sum` `+1/+1` counters onto
`(g.objects[i]).status.plusOnePlusOne`. -/
theorem foldl_applyPermanentCounterEvent_increment_multi (g : Game) (eo : EventObject)
    (ns : List Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := ns.foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put n) none) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + ns.sum := by
  induction ns generalizing g with
  | nil =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
    exact ⟨hfind, hi, by simp⟩
  | cons n rest ih =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
    let g1 := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) none
    have hstep := applyPermanentCounterEvent_put_plusOnePlusOne_inc g eo n none i hfind
    rcases hstep with ⟨hsz1, _, _, hi1, hplus1, _, _⟩
    have hfind1 : findEventObjectIdx? g1 eo.id = some i := by
      have hidxEq : g1.findObjectIdx? = g.findObjectIdx? := by
        funext oid
        dsimp only [g1]
        unfold applyPermanentCounterEvent
        dsimp only
        split
        next i' h' =>
          have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
          subst heq
          unfold Game.findObjectIdx? Game.setObjectAt
          dsimp only
          let xs := g.objects.set i'
            { g.objects[i']'hi with status := (g.objects[i']'hi).status.applyCounterDelta .plusOnePlusOne (.put n) }
            hi
          have hszSet : xs.size = g.objects.size := Array.size_set ..
          have hidAt : ∀ (j : Nat) (hj1 : j < xs.size) (hj2 : j < g.objects.size),
              (xs[j]'hj1).id = (g.objects[j]'hj2).id := by
            intro j hj1 hj2
            by_cases hji : j = i'
            · subst hji; simp [xs]
            · dsimp only [xs]
              rw [Array.getElem_set_ne hi hj2 (Ne.symm hji)]
          have hrecEq : xs.findIdx? (fun o => o.id == oid) = g.objects.findIdx? (fun o => o.id == oid) := by
            cases hf1 : xs.findIdx? (fun o => o.id == oid) with
            | none =>
              symm
              rw [Array.findIdx?_eq_none_iff] at hf1 ⊢
              intro o ho
              rcases Array.mem_iff_getElem.mp ho with ⟨j, hj2, rfl⟩
              have hj1 : j < xs.size := by omega
              have hne1 := hf1 (xs[j]'hj1) (Array.getElem_mem hj1)
              simpa [hidAt j hj1 hj2] using hne1
            | some k =>
              symm
              rw [Array.findIdx?_eq_some_iff_getElem] at hf1 ⊢
              rcases hf1 with ⟨hk1, hmatch1, hprev1⟩
              have hk2 : k < g.objects.size := by omega
              refine ⟨hk2, ?_, ?_⟩
              · simpa [hidAt k hk1 hk2] using hmatch1
              · intro m hmk
                have hm1 : m < xs.size := by omega
                have hm2 : m < g.objects.size := by omega
                simpa [hidAt m hm1 hm2] using hprev1 m hmk
          change (if (g.stateIndex.objCount == xs.size) = true then
              match g.stateIndex.findObjIdx? oid with
              | some idx =>
                if hidx : idx < xs.size then
                  if ((xs[idx]'hidx).id == oid) = true then some idx
                  else xs.findIdx? (fun o => o.id == oid)
                else xs.findIdx? (fun o => o.id == oid)
              | none => none
            else xs.findIdx? (fun o => o.id == oid)) = _
          simp only [hszSet]
          split
          · cases g.stateIndex.findObjIdx? oid with
            | none => rfl
            | some idx =>
              dsimp only
              split
              · next hidx =>
                have hidx1 : idx < xs.size := by omega
                rw [hidAt idx hidx1 hidx]
                split
                · rfl
                · exact hrecEq
              · exact hrecEq
          · exact hrecEq
        next h' => exact absurd (h'.symm.trans hfind) (by simp)
      unfold findEventObjectIdx? at hfind ⊢
      rw [hidxEq]
      exact hfind
    have hrec := ih g1 hfind1
    rcases hrec with ⟨hfind2, hi2, hplus2⟩
    refine ⟨hfind2, hi2, ?_⟩
    simp only [List.foldl_cons, List.sum_cons]
    change ((rest.foldl (fun acc m =>
        applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put m) none) g1).objects[i]'hi2).status.plusOnePlusOne =
      (g.objects[i]'hi).status.plusOnePlusOne + (n + rest.sum)
    rw [hplus2, hplus1, Nat.add_assoc]

/-- CR 702.191b: Resolving `k` cumulative Increment triggers (`put 1` repeated `k` times) adds
exact `k` `+1/+1` counters to the creature. -/
theorem foldl_applyPermanentCounterEvent_increment_replicate (g : Game) (eo : EventObject)
    (k i : Nat) (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := (List.replicate k 1).foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put n) none) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + k := by
  have h := foldl_applyPermanentCounterEvent_increment_multi g eo (List.replicate k 1) i hfind
  rcases h with ⟨_, hi', hplus⟩
  have hsum : (List.replicate k 1).sum = k := by
    induction k with
    | zero => rfl
    | succ m _ => simp [List.replicate_succ, Nat.add_comm]
  rw [hsum] at hplus
  exact ⟨hi', hplus⟩

/-- CR 702.191a–b / CR 122.1a / CR 613.4c–d: Each `+1/+1` counter placed by Increment contributes
`+1/+1` in Layer 7c BEFORE any Layer 7d P/T-switching effect (`snapshotPT`, `power`, `toughness`). -/
theorem snapshotPT_increment_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoOffBfPt : o.isOnBattlefield = true ∨ o.printed.staticAbilities = #[])
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧ src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, TriggerCombatShared.isEotObjectPtOrSwitchEffect p.2 = true) :
    let baseP := o.printed.powerValue.getD 0
    let baseT := o.printed.toughnessValue.getD 0
    let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
    let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
    let preP := baseP + (g.pumpOf o).1 + cN
    let preT := baseT + (g.pumpOf o).2 + (cN - m01)
    let switchCnt :=
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0
    g.snapshotPT o = (if switchCnt % 2 == 1 then (preT, preP) else (preP, preT)) ∧
    g.power o = (if switchCnt % 2 == 1 then preT else preP) ∧
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) :=
  TriggerCombatShared.snapshotPT_eotObjectPtOrSwitch_layer7c_7d g o hnotLki hfaceUp hnoCopy
    hnoPtSet hnoGrantStat hnoCda hnotRoom hnoOffBfPt hnoBfStatic honly

/-- CR 702.191b / CR 603.4 / CR 613.4c: Multi-instance Increment resolution interaction—after the
first Increment trigger resolves and increases the creature's power and toughness by `+1/+1`
(from `(p, t)` to `(p + 1, t + 1)`), the second Increment trigger's CR 603.4 intervening-`"if"`
re-check evaluates against `(p + 1, t + 1)`: it FAILS (doing nothing) when
`manaSpent ≤ p + 1 ∧ manaSpent ≤ t + 1` (e.g., a 1/1 with two instances of Increment and a 2-mana
spell), and SUCCEEDS (putting a second `+1/+1` counter) when
`manaSpent > p + 1 ∨ manaSpent > t + 1` (e.g., a 1/1 with two instances of Increment and a 3-mana
spell). -/
theorem triggerInterveningHolds_increment_second_instance_after_first (g : Game)
    (controller : PlayerId) (src spellObj : GameObject) (p t : Int)
    (hliveSrc : g.findLiveSourceObject? src.id = some src)
    (hnotLki : src.isLkiSnapshot = false)
    (hliveSpell : g.findLiveSourceObject? spellObj.id = some spellObj)
    (hcrea : g.isCreature src = true)
    (hP : g.snapshotPower src = p + 1)
    (hT : g.snapshotToughness src = t + 1) :
    let m : Int := Int.ofNat (EvalExpr.manaUnitsSpentOn g.events spellObj.id).size
    (m ≤ p + 1 → m ≤ t + 1 →
      g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some src.id) #[] none
        (some spellObj.id) none = false) ∧
    ((m > p + 1 ∨ m > t + 1) →
      g.triggerInterveningHolds controller KeywordAbility.incrementTrigger (some src.id) #[] none
        (some spellObj.id) none = true) := by
  intro m
  constructor
  · intro hleP hleT
    exact triggerInterveningHolds_increment_pumped_above_false g controller src spellObj #[] none
      hliveSrc hnotLki hliveSpell (hP ▸ hleP) (hT ▸ hleT)
  · intro hgt
    rw [triggerInterveningHolds_increment_live_spell g controller src spellObj #[] none
      hliveSrc hnotLki hliveSpell, hcrea, hP, hT]
    rcases hgt with hgtP | hgtT
    · rw [decide_eq_true hgtP]; rfl
    · rw [decide_eq_true hgtT, Bool.or_true]; rfl

/-- CR 514.2 / CR 702.191a: Expiring continuous effects at cleanup
(`applyContinuousEffectEvent (.expired eid)`) does not touch `g.objects`, so `+1/+1` counters
placed by Increment persist across turns. -/
theorem applyContinuousEffectEvent_expired_preserves_plusOnePlusOne_inc (g : Game) (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 514.2 / CR 702.191a: Clearing saddled designations during cleanup preserves
`status.plusOnePlusOne` on every object in `g.objects`. -/
theorem applyPermanentEvent_clearSaddled_preserves_plusOnePlusOne_inc (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.designation eo .saddled false) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  unfold applyPermanentEvent applyPermanentDesignationEvent
  dsimp only
  split
  next i h =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i h
    let o := g.objects[i]'hi
    let o' : GameObject := { o with status := { o.status with saddled := false } }
    have hj' : j < (g.setObjectAt i o' hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hj]
    refine ⟨hj', ?_⟩
    by_cases hji : j = i
    · subst hji
      change ((g.setObjectAt j o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt, Array.getElem_set_self]
      rfl
    · change ((g.setObjectAt i o' hi rfl rfl).objects[j]'hj').status.plusOnePlusOne =
        (g.objects[j]'hj).status.plusOnePlusOne
      simp only [Game.setObjectAt]
      rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
  next =>
    exact ⟨hj, rfl⟩

private def clearRegenStepInc (acc : Game) (id : ObjectId) : Game :=
  match h : acc.findObjectIdx? id with
  | some i =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    let o := acc.objects[i]
    acc.setObjectAt i { o with status := { o.status with regenerationShields := 0 } } hi rfl rfl
  | none => acc

private theorem clearRegenStepInc_preserves_plusOnePlusOne (acc : Game) (id : ObjectId)
    (j : Nat) (hj : j < acc.objects.size) :
    ∃ hj' : j < (clearRegenStepInc acc id).objects.size,
      ((clearRegenStepInc acc id).objects[j]'hj').status.plusOnePlusOne =
        (acc.objects[j]'hj).status.plusOnePlusOne := by
  unfold clearRegenStepInc
  split
  next i h =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    have hj' : j < (acc.setObjectAt i
        { acc.objects[i]'hi with status := { (acc.objects[i]'hi).status with regenerationShields := 0 } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hj]
    refine ⟨hj', ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [Game.setObjectAt, Array.getElem_set_self]
      rfl
    · simp only [Game.setObjectAt]
      rw [Array.getElem_set_ne hi hj (Ne.symm hji)]
  next => exact ⟨hj, rfl⟩

/-- CR 514.2 / CR 702.191a: Clearing unused regeneration shields during cleanup preserves
`status.plusOnePlusOne` on every object in `g.objects`. -/
theorem applyPermanentEvent_clearRegen_preserves_plusOnePlusOne_inc (g : Game)
    (ids : Array ObjectId) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.regenerationShieldsCleared ids) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  have heq : applyPermanentEvent g (.regenerationShieldsCleared ids) evIdx? =
      ids.toList.foldl clearRegenStepInc g := by
    unfold applyPermanentEvent applyPermanentFaceExertEvent applyPermanentExertRegenEvent
    dsimp only
    rw [← Array.foldl_toList]
    rfl
  dsimp only
  rw [heq]
  suffices ∀ (xs : List ObjectId) (acc : Game) (hjAcc : j < acc.objects.size),
      ∃ hjRes : j < (xs.foldl clearRegenStepInc acc).objects.size,
        ((xs.foldl clearRegenStepInc acc).objects[j]'hjRes).status.plusOnePlusOne =
          (acc.objects[j]'hjAcc).status.plusOnePlusOne from
    this ids.toList g hj
  intro xs
  induction xs with
  | nil => intro acc hjAcc; exact ⟨hjAcc, rfl⟩
  | cons id rest ih =>
    intro acc hjAcc
    simp only [List.foldl_cons]
    rcases clearRegenStepInc_preserves_plusOnePlusOne acc id j hjAcc with ⟨hj1, hsame⟩
    rcases ih (clearRegenStepInc acc id) hj1 with ⟨hjRes, hres⟩
    exact ⟨hjRes, hres.trans hsame⟩

/-- CR 704.5q / CR 122.1a / CR 702.191a: Pairwise CR 704.5q annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters from `s`, leaving at least one count at `0`, preserving the exact net Layer 7c P/T offset,
and preserving every other counter kind untouched. -/
theorem status_counterAnnihilation_704_5q_inc (s : Status) :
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
    by_cases hle : s.plusOnePlusOne ≤ s.minusOneMinusOne
    · have hk : k = s.plusOnePlusOne := Nat.min_eq_left hle
      rw [hk]
      omega
    · have hk : k = s.minusOneMinusOne := Nat.min_eq_right (Nat.le_of_not_le hle)
      rw [hk]
      omega
  · intro ck h1 h2
    dsimp only [s', Status.counterCount, Status.applyCounterDelta]
    rw [CounterBag.sub_count]
    simp only [h2, ↓reduceIte]
    rw [CounterBag.sub_count]
    simp [h1]

private theorem findEventObjectIdx?_setObjectAt_same_id_inc (g : Game) (i : Nat)
    (o' : GameObject) (hi : i < g.objects.size)
    (hid : (g.objects[i]'hi).id = o'.id)
    (hzone : (g.objects[i]'hi).zone = o'.zone)
    (oid? : Option ObjectId) :
    findEventObjectIdx? (g.setObjectAt i o' hi hid hzone) oid? = findEventObjectIdx? g oid? := by
  cases oid? with
  | none => rfl
  | some oid =>
    have hidxEq : (g.setObjectAt i o' hi hid hzone).findObjectIdx? oid = g.findObjectIdx? oid := by
      unfold Game.findObjectIdx? Game.setObjectAt
      dsimp only
      let xs := g.objects.set i o' hi
      have hszSet : xs.size = g.objects.size := Array.size_set ..
      have hidAt : ∀ (j : Nat) (hj1 : j < xs.size) (hj2 : j < g.objects.size),
          (xs[j]'hj1).id = (g.objects[j]'hj2).id := by
        intro j hj1 hj2
        by_cases hji : j = i
        · subst hji; simp [xs, hid]
        · dsimp only [xs]; rw [Array.getElem_set_ne hi hj2 (Ne.symm hji)]
      have hrecEq : xs.findIdx? (fun x => x.id == oid) = g.objects.findIdx? (fun x => x.id == oid) := by
        cases hf1 : xs.findIdx? (fun x => x.id == oid) with
        | none =>
          symm
          rw [Array.findIdx?_eq_none_iff] at hf1 ⊢
          intro x hx
          rcases Array.mem_iff_getElem.mp hx with ⟨j, hj2, rfl⟩
          have hj1 : j < xs.size := by omega
          have hne1 := hf1 (xs[j]'hj1) (Array.getElem_mem hj1)
          simpa [hidAt j hj1 hj2] using hne1
        | some j =>
          symm
          rw [Array.findIdx?_eq_some_iff_getElem] at hf1 ⊢
          rcases hf1 with ⟨hj1, hmatch1, hprev1⟩
          have hj2 : j < g.objects.size := by omega
          refine ⟨hj2, ?_, ?_⟩
          · simpa [hidAt j hj1 hj2] using hmatch1
          · intro l hl
            have hl1 : l < xs.size := by omega
            have hl2 : l < g.objects.size := by omega
            simpa [hidAt l hl1 hl2] using hprev1 l hl
      change (if (g.stateIndex.objCount == xs.size) = true then
          match g.stateIndex.findObjIdx? oid with
          | some idx =>
            if hidx : idx < xs.size then
              if ((xs[idx]'hidx).id == oid) = true then some idx
              else xs.findIdx? (fun o => o.id == oid)
            else xs.findIdx? (fun o => o.id == oid)
          | none => none
        else xs.findIdx? (fun o => o.id == oid)) = _
      simp only [hszSet]
      split
      · cases g.stateIndex.findObjIdx? oid with
        | none => rfl
        | some idx =>
          dsimp only
          split
          · next hidx =>
            have hidx1 : idx < xs.size := by omega
            rw [hidAt idx hidx1 hidx]
            split
            · rfl
            · exact hrecEq
          · exact hrecEq
      · exact hrecEq
    simp only [findEventObjectIdx?, Option.bind_some]
    exact hidxEq

private theorem applyPermanentCounterEvent_removed_step_inc (g : Game) (eo : EventObject)
    (kind : CounterKind) (k : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) kind (.removed k) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status = (g.objects[i]'hi).status.applyCounterDelta kind (.removed k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
  dsimp only
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    dsimp only
    refine ⟨by simp [Game.setObjectAt], ?_, by simp [Game.setObjectAt, hi], ?_, ?_⟩
    · rw [findEventObjectIdx?_setObjectAt_same_id_inc]; exact hfind
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simp [eraseCounterEventIdx_status_inc]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' => exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 704.5q / CR 122.1a / CR 702.191a: Applying the paired CR 704.5q counter-annihilation
permanent reducer events onto object `eo` at index `i` leaves at least one of
`.plusOnePlusOne` / `.minusOneMinusOne` at `0`, preserves the net Layer 7c offset, preserves every
other counter kind on `eo`, and leaves every other object untouched. -/
theorem applyPermanentCounterEvent_annihilate_704_5q_inc (g : Game) (eo : EventObject)
    (evIdx1? evIdx2? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    have hi : i < g.objects.size := findEventObjectIdx?_lt_inc g eo.id i hfind
    let o := g.objects[i]'hi
    let k := Nat.min o.status.plusOnePlusOne o.status.minusOneMinusOne
    let g1 := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.removed k) evIdx1?
    let g2 := applyPermanentCounterEvent g1 (.object eo) .minusOneMinusOne (.removed k) evIdx2?
    g2.objects.size = g.objects.size ∧
    ∃ hi2 : i < g2.objects.size,
      let o2 := g2.objects[i]'hi2
      o2.status.plusOnePlusOne = o.status.plusOnePlusOne - k ∧
      o2.status.minusOneMinusOne = o.status.minusOneMinusOne - k ∧
      (o2.status.plusOnePlusOne = 0 ∨ o2.status.minusOneMinusOne = 0) ∧
      (o2.status.plusOnePlusOne : Int) - (o2.status.minusOneMinusOne : Int) =
        (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int) ∧
      (∀ ck : CounterKind, ck ≠ .plusOnePlusOne → ck ≠ .minusOneMinusOne →
        o2.status.counterCount ck = o.status.counterCount ck) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj2 : j < g2.objects.size),
        j ≠ i → g2.objects[j]'hj2 = g.objects[j]'hj) := by
  intro hi o k g1 g2
  rcases applyPermanentCounterEvent_removed_step_inc g eo .plusOnePlusOne k evIdx1? i hfind with
    ⟨hsz1, hfind1, hi1, hst1, hother1⟩
  rcases applyPermanentCounterEvent_removed_step_inc g1 eo .minusOneMinusOne k evIdx2? i hfind1 with
    ⟨hsz2, _, hi2, hst2, hother2⟩
  have hstComb : (g2.objects[i]'hi2).status =
      (o.status.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
        .minusOneMinusOne (.removed k) := by
    rw [hst2, hst1]
  rcases status_counterAnnihilation_704_5q_inc o.status with ⟨hpl, hmn, hzero, hnet, hck⟩
  refine ⟨hsz2.trans hsz1, hi2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hstComb]; exact hpl
  · rw [hstComb]; exact hmn
  · rw [hstComb]; exact hzero
  · rw [hstComb]; exact hnet
  · intro ck h1 h2; rw [hstComb]; exact hck ck h1 h2
  · intro j hj hj2 hne
    have hj1 : j < g1.objects.size := hsz1.symm ▸ hj
    exact (hother2 j hj1 hj2 hne).trans (hother1 j hj hj1 hne)

end Game
end Mtg.Engine
