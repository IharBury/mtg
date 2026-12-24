import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Continuations
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesTrainingLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.149 Training Trigger-Matching, Resolution, `finishTrain`, `"Trains"` Watchers, Counter, Layer-7, Cleanup & SBA Proofs (`Mtg.Engine.Proofs.RulesTraining`)

Re-exports `Mtg.Engine.Proofs.RulesTrainingLayer6` (CR 702.149a AST / `MechanicKeyword.training` &
`SimpleKeyword.mechanic .training` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `trainingTrigger` / Layer-3 text-change invariance, CR 702.149b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `trainingCount`,
CR 122.1b absence of training keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot
consistency) and proves the full CR 702.149a–c runtime trigger, resolution, `finishTrain` /
`WorkStep.finishTrain` / `"when ... trains"` watcher, counter placement & replacement, Layer 7c–7d
P/T, CR 514.2 cleanup persistence, and CR 704.5q annihilation semantics
(`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`,
`Game/Interpreter/Permanent.lean`, `Game/Designations.lean`, `Game/Continuations.lean`,
`Game/Expiry.lean`, `Game/State/PermanentReducers.lean`, `Game/Layers/Layer7.lean`,
`Game/Turns.lean`, `Game/StateBasedActions.lean`):

- **CR 702.149a / CR 107.1b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a /
  CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10
  (Disjunct flattening, `BatchEventMask`, and `.attacksWithGreaterPower` pattern matching)**:
  - `trainingTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), attack-trigger (`isAttackTrigger = true`,
    CR 508.3a / 603.2d) atomic pattern `.attacksWithGreaterPower (.sameAs .this)`, with
    `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a: creatures
    put onto the battlefield attacking without being declared as attackers never trigger Training),
    `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers` (CR 509.3c),
    `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4) never pass the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`),
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `trainingPattern`:
    - Fires **at most once** per `attackersDeclared` event (even if duplicate entries or multiple
      stronger co-attackers are declared, via `seenSubjects` deduplication per CR 603.2c / 702.149a).
    - Fires **exactly once** whenever `src` (as a creature) is declared attacking alongside at least
      one other declared creature `other` (`other.id ≠ src.id`, `post.isCreature other = true`)
      with strictly greater signed Layer-7 power (`post.snapshotPower other > post.snapshotPower src`,
      including negative powers per CR 107.1b and arbitrary player, planeswalker, or battle attack
      targets per CR 506.3).
    - Returns `#[]` when `src` attacks alone, when every other declared creature has equal or
      lesser power (`snapshotPower other ≤ snapshotPower src`), when stronger co-attackers are not
      creatures, when `src` itself is not a creature, when `src` is not among the declared
      attackers, on `becameAttacking` (CR 508.3a), and on every non-`attackersDeclared` event.
    - General batch soundness: every emitted payload comes from an `attackersDeclared` event in
      `batch` where `src` (as a creature) attacked alongside a distinct strictly stronger creature.
- **CR 702.149a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, no intervening-if, trigger doubling,
  departed-controller filtering & combat reducers)**:
  - `trainingTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4: no intervening-if clause, so removing
    or shrinking the stronger co-attacker while Training is on the stack never prevents resolution).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`) DO add `≥ extra`
    copies; damage-only doublers (`.dealtDamage ..`) contribute `0`; event-agnostic permanent
    doublers (`evPat? = none`) and active `.gameRule (.extraTrigger source.id extra) d` effects
    add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents, and `applyCombatEvent`
    reducers for `.attackersDeclared` and `.removedFromCombat`.
- **CR 702.149a–c / CR 101.2 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 /
  CR 506.4 / CR 603.4 / CR 616.1 / CR 700.7 / CR 702.26b (Resolution `execPermanent (.train .this)`,
  `addPlusOnePlusOneTo`, pause-safe `WorkStep.finishTrain`, & `Game.finishTrain` CR 702.149c)**:
  - Exact `resolveLiveObjects` on `.this` (no-source, departed regardless of LKI snapshots, and
    live) and `execPermanent` reduction on `trainingTrigger.effect.body`:
    - When the source has no `sourceId`, has departed (`findLiveSourceObject? sid = none`, CR 400.7),
      or is not phased in on the battlefield (`isOnBattlefield = false`, CR 400.7 / 702.26b),
      logs `"The triggered ability's source is no longer in play. No counter is put."` and emits
      zero counter and zero `.trained` events.
    - When the source is phased in on the battlefield, runs `addPlusOnePlusOneTo src 1` inside a
      single `withBatch` batch—WITHOUT re-checking Training, co-attackers, power, targeting/Shroud/
      Protection, creature type, combat status, or controller identity (CR 113.7a / 115.10a /
      122.1 / 506.4 / 603.4 / 700.7)—and chains `WorkStep.finishTrain` when paused on non-commuting
      CR 616.1 counter replacements (dispatched directly to `Game.finishTrain` via
      `stepWorkStepWith_finishTrain`), or calls `Game.finishTrain` immediately otherwise.
  - `putCountersCore` / `addPlusOnePlusOneTo` contracts for CR 101.2 `cantHaveCountersPutOn`,
    clean CR 616.1 counter-replacement resolution (`n' > 0`), and interactive replacement pauses.
  - Exact CR 702.149c `Game.finishTrain` iff characterization:
    - Scans `[evIdxBefore : g.events.size]` for any `.rules (.permanent (.counters (.object eo)
      .plusOnePlusOne (.put n) _))` event with `eo.id = some targetId` and `n > 0`.
    - Emits ZERO `GameEvent.trained` events and returns `g` unchanged whenever no `+1/+1` counter
      was placed (`g.events.size ≤ evIdxBefore`, prevented by CR 101.2 `cantHaveCountersPutOn`,
      replaced to `0`, non-`+1/+1` counter kind, or counter placed on another object), or whenever
      `targetId` is no longer live on the battlefield.
    - Emits exact `GameEvent.trained g.turnNumber (g.snapshot cur) ((g.controllerOf cur).getD
      fallbackCtrl) (cause := cause)` whenever one or more `+1/+1` counters were placed on live
      battlefield permanent `cur`.
    - End-to-end prevented-training batch theorem: under `cantHaveCountersPutOn`, the entire batch
      body of `execPermanent (.train .this)` leaves `g` completely unchanged (zero counters and
      zero `.trained` event).
  - `applyPermanentEvent g (.trained obj ctrl) evIdx? = g` (pure trigger event preserves state).
- **CR 702.149c / CR 603.2 / CR 603.2c–d / CR 603.10 / CR 702.26b (`"When this creature trains"`
  watcher triggers — `TriggerPattern.trains`)**:
  - `TriggerPattern.trains subj` is non-look-back (`usesLookBack = false`, CR 603.10) and NOT an
    attack trigger (`isAttackTrigger = false`, CR 702.149c / 603.2d).
  - `patternCouldMatchMask` checks `m.hasTrain`, and `(BatchEventMask.ofBatch batch hcl).hasTrain
    = true` iff `batch` contains a `.rules (.permanent (.trained _ _))` event—so bare counter
    placements (`GameEvent.counters` from non-training sources) and `attackersDeclared` events
    never pass the batch mask or match `TriggerPattern.trains`.
  - Exact `matchPermanentStatePattern` / `matchAtomicPattern` characterizations for
    `TriggerPattern.trains subj`: fires on phased-in `GameEvent.trained obj ctrl` whenever `subj`
    holds on `findTriggerEventObj post obj` (including self `.sameAs .this`), and rejects empty
    batches, phased-out snapshots (`obj.phasedOut = true`, CR 702.26b), non-matching subjects, and
    non-`.trained` events.
  - CR 603.2d `extraTriggerCopies` on `GameEvent.trained`: attack-trigger-only doublers
    (`.attackedWith ..`) contribute `0` extra copies, while event-agnostic permanent doublers and
    active `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
- **CR 702.149a–b / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 704.5q (Permanent counter reducers,
  multi-instance accumulation, Layer 7c–7d P/T, cleanup persistence & counter annihilation)**:
  - `applyPermanentCounterEvent` on `.object eo`, `.plusOnePlusOne`, `.put n` increases
    `status.plusOnePlusOne` by exact `n`, preserves all other counter kinds on `o`, preserves
    `objects.size`, `players`, `activeEffects`, and leaves every other object unchanged.
  - Folding `k` resolved Training triggers (`put 1` repeated `k` times, or arbitrary replacement
    amounts `ns : List Nat`) increases `status.plusOnePlusOne` additively by `k` (or `ns.sum`,
    CR 702.149b).
  - Layer 7c `+1/+1` counter P/T bonus and Layer 7d P/T-switch ordering via `snapshotPT`, `power`,
    and `toughness` (CR 122.1a / 613.4c–d).
  - CR 514.2 cleanup persistence across `applyContinuousEffectEvent (.expired ..)`,
    `applyPermanentEvent (.designation _ .saddled false)`, and
    `applyPermanentEvent (.regenerationShieldsCleared ..)`.
  - CR 704.5q `+1/+1` and `-1 / -1` counter pair annihilation (`status_counterAnnihilation_704_5q_tr`,
    `applyPermanentCounterEvent_annihilate_704_5q_tr`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdTr : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdTr : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdTr : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private theorem forIn_list_foldl_id_tr {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_tr {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_tr arr.toList init f

private theorem foldl_fst_const_rest_tr {α β γ : Type} (l : List α) (a : β) (c : γ) (f : β → α → β) :
    (l.foldl (fun (st : β × γ) x => (f st.1 x, st.2)) (a, c)).1 = l.foldl f a := by
  induction l generalizing a with
  | nil => rfl
  | cons x rest ih => exact ih (f a x)

namespace Game

/-! ### 5. CR 702.149a / CR 107.1b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `.attacksWithGreaterPower` Pattern Matching -/

/-- CR 702.149a / CR 603.2: `trainingTrigger.pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(KeywordAbility.trainingPattern, #[])`. -/
theorem trainingTrigger_flattenDisjuncts :
    KeywordAbility.trainingTrigger.pattern.flattenDisjuncts =
      #[(KeywordAbility.trainingPattern, #[])] := rfl

/-- CR 702.149a / CR 603.2: `trainingTrigger.pattern.flattenOr` yields the singleton
`#[KeywordAbility.trainingPattern]`. -/
theorem trainingTrigger_flattenOr :
    KeywordAbility.trainingTrigger.pattern.flattenOr =
      #[KeywordAbility.trainingPattern] := rfl

/-- CR 702.149a / CR 508.3a / CR 603.2 / CR 603.10: `trainingPattern` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem training_pattern_flags :
    KeywordAbility.trainingPattern.usesLookBack = false ∧
    KeywordAbility.trainingPattern.isAttackTrigger = true ∧
    KeywordAbility.trainingPattern.outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

private theorem foldArrayAttach_eq_init_tr {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

/-- CR 702.149a: `trainingTrigger` does not reference `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_training :
    triggerUsesEventAmount KeywordAbility.trainingTrigger = false := by
  unfold triggerUsesEventAmount KeywordAbility.trainingTrigger KeywordAbility.trainingBody
  dsimp only [AstFold.foldOption, ExprFold.foldOption, Bool.false_or]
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
  change f.foldEffect false { body := .permanent (.train .this) } = false
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_tr ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_tr ef TargetSpec.none.crossSlotConstraints false _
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
  have hthis : ef.foldObjectExpr false .this = false := by
    rw [ExprFold.foldObjectExpr.eq_def]; rfl
  have hperm : f.foldPermanentOp false (.train .this) = false := by
    unfold AstFold.foldPermanentOp
    exact hthis
  have hinstr : f.foldInstruction false (.permanent (.train .this)) = false := by
    rw [AstFold.foldInstruction.eq_def]
    exact hperm
  unfold AstFold.foldEffect
  change (if f.foldTargetSpec false TargetSpec.none = true then f.foldTargetSpec false TargetSpec.none
    else f.foldInstruction (f.foldTargetSpec false TargetSpec.none)
      (.permanent (.train .this))) = false
  rw [hts]
  simpa using hinstr

/-- CR 702.149a / CR 603.2: `patternCouldMatchMask` for `trainingPattern` checks `m.hasAttack`. -/
theorem patternCouldMatchMask_training (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.trainingPattern = m.hasAttack := rfl

private def maskAddRuleSpecTr (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z =>
    match z with
    | .created obj _ =>
      if obj.zone == .battlefield && !obj.phasedOut then
        { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true,
                 hasAttach := m.hasAttach || obj.attachedTo.isSome }
      else m
    | .moved before after fromZ toZ verb _ _ _ _ =>
      let isEnter := fromZ != .battlefield && toZ == .battlefield
      let isAttach := isEnter && !after.phasedOut && after.attachedTo.isSome
      let isLeave := fromZ == .battlefield && toZ != .battlefield && !before.phasedOut
      let isSac := isLeave && verb == .sacrifice
      let isDraw := match fromZ, toZ, verb with | .library _, .hand _, .draw _ _ => true | _, _, _ => false
      let isDisc := match fromZ, verb with | .hand p, .discard => toZ != .hand p | _, _ => false
      let isCtr := fromZ == .stack && verb == .counter
      let isPlayLand := isEnter && verb == .playLand
      { m with
        hasZoneMove := true
        hasZoneEnter := m.hasZoneEnter || isEnter
        hasZoneLeave := m.hasZoneLeave || isLeave
        hasAttach := m.hasAttach || isAttach
        hasSacrifice := m.hasSacrifice || isSac
        hasDraw := m.hasDraw || isDraw
        hasDiscard := m.hasDiscard || isDisc
        hasCountered := m.hasCountered || isCtr
        hasPlayLand := m.hasPlayLand || isPlayLand }
    | .ceasedToExist snap =>
      if snap.zone == .battlefield && !snap.phasedOut then
        { m with hasZoneLeave := true, hasZoneMove := true }
      else m
  | .permanent p =>
    match p with
    | .tapped _ _ _ => { m with hasTap := true }
    | .untapped _ => { m with hasUntap := true }
    | .transformed _ _ => { m with hasTransform := true }
    | .exerted _ _ => { m with hasExert := true }
    | .connived _ _ => { m with hasConnive := true }
    | .explored .. => { m with hasExplore := true }
    | .exiledWhileActivating .. => { m with hasExiledWhileActivating := true }
    | .evolved _ _ => { m with hasEvolve := true }
    | .trained _ _ => { m with hasTrain := true }
    | .mentored _ _ _ => { m with hasMentor := true }
    | .exploited _ _ _ => { m with hasExploit := true }
    | .phasedOut _ _ => { m with hasPhaseOut := true }
    | .phasedIn _ _ => { m with hasPhaseIn := true }
    | .unattached _ _ => { m with hasUnattach := true }
    | .attached _ host (some prev) => { m with hasAttach := true, hasUnattach := m.hasUnattach || (prev != host) }
    | .attached _ _ none => { m with hasAttach := true }
    | .becamePlotted .. => { m with hasPlotted := true }
    | .designation .. => { m with hasDesignation := true }
    | .counters .. => { m with hasCounters := true }
    | .turnedFaceUp _ _ => { m with hasTurnedFaceUp := true }
    | .doorChanged .. => { m with hasDoorChange := true }
    | .mutated .. => { m with hasMutate := true }
    | _ => m
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage (.prevented _ _ _) => { m with hasDamagePrevented := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
  | .player (.timeTraveled ..)
  | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..)
  | .player (.randomAction ..) | .player (.searched ..) | .player (.bent ..)
  | .player (.committedCrime ..) | .player (.becameMonarch ..) | .player (.coinFlipped ..)
  | .player (.manifestedDread ..) | .player (.schemeSetInMotion ..) | .player (.schemeAbandoned ..)
  | .player (.expended ..) | .player (.foraged ..) | .player (.collectedEvidence ..) | .player (.gaveGift ..)
  | .player (.investigated ..) | .player (.wonClash ..) | .player (.discovered ..) | .player (.finishedVoting ..)
  | .player (.planeswalked ..) | .player (.chaosEnsued ..)
  | .player (.rolledPlanarDie ..) | .player (.encounteredPhenomenon ..) =>
    { m with hasPlayerAction := true }
  | .player (.manaSpent ..) => { m with hasManaSpent := true }
  | .player (.dieRolled ..) => { m with hasDieRoll := true }
  | .player _ => m
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecTr (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecTr m r

private theorem batchEventMask_ofBatch_eq_foldl_tr (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecTr { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

private theorem maskAddRuleSpecTr_hasAttack (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecTr m r).hasAttack = true ↔
      m.hasAttack = true ∨ ∃ p decls, r = .combat (.attackersDeclared p decls) := by
  have hiff : ∀ {b : Bool} {P : Prop}, b = m.hasAttack → ¬P → (b = true ↔ m.hasAttack = true ∨ P) :=
    fun hb hnp => by rw [hb]; exact ⟨Or.inl, fun | Or.inl h => h | Or.inr hp => absurd hp hnp⟩
  cases r with
  | zone z =>
    cases z with
    | created obj _ =>
      dsimp only [maskAddRuleSpecTr]
      split <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | moved _ _ _ _ _ _ _ _ _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | ceasedToExist snap =>
      dsimp only [maskAddRuleSpecTr]
      split <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | combat c =>
    cases c with
    | attackersDeclared p decls => exact ⟨fun _ => Or.inr ⟨p, decls, rfl⟩, fun _ => rfl⟩
    | _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | damage d => cases d <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | life l => cases l <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | cast c => cases c <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | player p => cases p <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | turn t => cases t <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | stackObject s => cases s <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | triggerQueue tq => cases tq <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | continuousEffect _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | delayedTrigger _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)

private theorem maskAddRuleSpecTr_hasTrain (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecTr m r).hasTrain = true ↔
      m.hasTrain = true ∨ ∃ eo ctrl, r = .permanent (.trained eo ctrl) := by
  have hiff : ∀ {b : Bool} {P : Prop}, b = m.hasTrain → ¬P → (b = true ↔ m.hasTrain = true ∨ P) :=
    fun hb hnp => by rw [hb]; exact ⟨Or.inl, fun | Or.inl h => h | Or.inr hp => absurd hp hnp⟩
  cases r with
  | zone z =>
    cases z with
    | created obj _ =>
      dsimp only [maskAddRuleSpecTr]
      split <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | moved _ _ _ _ _ _ _ _ _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | ceasedToExist snap =>
      dsimp only [maskAddRuleSpecTr]
      split <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | permanent p =>
    cases p with
    | trained eo ctrl => exact ⟨fun _ => Or.inr ⟨eo, ctrl, rfl⟩, fun _ => rfl⟩
    | attached _ _ prev =>
      cases prev <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
    | _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | combat c => cases c <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | damage d => cases d <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | life l => cases l <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | cast c => cases c <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | player p => cases p <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | turn t => cases t <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | stackObject s => cases s <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | triggerQueue tq => cases tq <;> exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | continuousEffect _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)
  | delayedTrigger _ => exact hiff rfl (by rintro ⟨_, _, h⟩; cases h)

/-- CR 702.149a / CR 508.1m / CR 508.3a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasAttack = true` if and only if `batch` contains at least one
`.rules (.combat (.attackersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasAttack_iff_tr (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
  rw [batchEventMask_ofBatch_eq_foldl_tr]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecTr m).hasAttack = true ↔
        m.hasAttack = true ∨
          ∃ e ∈ xs, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep :
        (maskStepSpecTr m e).hasAttack = true ↔
          m.hasAttack = true ∨
            ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
      unfold maskStepSpecTr
      have hcnt :
          (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasAttack =
            m.hasAttack := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hcnt]
        simp
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecTr_hasAttack, hcnt]
        simp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨p, decls, heq⟩) | ⟨e', he', p, decls, heq⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, p, decls, heq⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', p, decls, heq⟩
    · rintro (hm | ⟨e', he', p, decls, heq⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨p, decls, heq⟩)
        · exact Or.inr ⟨e', hmem', p, decls, heq⟩

/-- CR 702.149c / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasTrain = true` if and only if `batch` contains at least one
`.rules (.permanent (.trained _ _))` event. -/
theorem batchEventMask_ofBatch_hasTrain_iff (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasTrain = true ↔
      ∃ e ∈ batch, ∃ eo ctrl, e.change = .rules (.permanent (.trained eo ctrl)) := by
  rw [batchEventMask_ofBatch_eq_foldl_tr]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecTr m).hasTrain = true ↔
        m.hasTrain = true ∨
          ∃ e ∈ xs, ∃ eo ctrl, e.change = .rules (.permanent (.trained eo ctrl)) by
    have h := this batch.toList { hasControlLost := hcl }
    simpa [Array.mem_toList_iff] using h
  intro xs
  induction xs with
  | nil => intro m; simp
  | cons e rest ih =>
    intro m
    simp only [List.foldl_cons]
    rw [ih]
    have hstep :
        (maskStepSpecTr m e).hasTrain = true ↔
          m.hasTrain = true ∨
            ∃ eo ctrl, e.change = .rules (.permanent (.trained eo ctrl)) := by
      unfold maskStepSpecTr
      have hcnt :
          (if !e.countersPutInEvent.isEmpty || !e.playerCountersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasTrain =
            m.hasTrain := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hcnt]
        simp
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecTr_hasTrain, hcnt]
        simp
    rw [hstep]
    constructor
    · rintro ((hm | ⟨eo, ctrl, heq⟩) | ⟨e', he', eo, ctrl, heq⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨e, List.mem_cons_self, eo, ctrl, heq⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem e he', eo, ctrl, heq⟩
    · rintro (hm | ⟨e', he', eo, ctrl, heq⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp he' with rfl | hmem'
        · exact Or.inl (Or.inr ⟨eo, ctrl, heq⟩)
        · exact Or.inr ⟨e', hmem', eo, ctrl, heq⟩

/-- CR 508.3a / CR 702.149a: A batch containing only `GameEvent.becameAttacking` (e.g., Myriad or
Sneak putting a creature onto the battlefield attacking without declaring it) fails
`patternCouldMatchMask` for `trainingPattern`. -/
theorem patternCouldMatchMask_training_becameAttacking_false (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl)
      KeywordAbility.trainingPattern = false := by
  rw [patternCouldMatchMask_training]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (batchEventMask_ofBatch_hasAttack_iff_tr _ hcl).mp h with ⟨e, he, p, decls, hch⟩
  simp at he
  subst he
  cases hch

/-- CR 509.1g / CR 702.149a: A batch containing only `GameEvent.blockersDeclared` fails
`patternCouldMatchMask` for `trainingPattern`. -/
theorem patternCouldMatchMask_training_blockersDeclared_false (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl)
      KeywordAbility.trainingPattern = false := by
  rw [patternCouldMatchMask_training]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (batchEventMask_ofBatch_hasAttack_iff_tr _ hcl).mp h with ⟨e, he, q, ds, hch⟩
  simp at he
  subst he
  cases hch

private theorem array_singleton_contains_objId_tr (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases a; cases b; rename_i i j
  change (j == i) = (i == j)
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [beq_false_of_ne h, beq_false_of_ne h']

/-- CR 702.149a: Evaluating `ObjectPred.sameAs .this` in `evalTriggerPred` reduces directly to
`src.id == target.id` (for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_training_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_tr src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_tr src.id target.id

/-- CR 603.2c / CR 702.149a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_tr (hits : Array TriggerMatchPayload)
    (countHitsIntoLk : Bool := false) :
    applyBatchGrouping .perOccurrence hits countHitsIntoLk = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.149a: `matchAtomicPattern` for `trainingTrigger` reduces directly to
`matchCombatPattern` on `trainingPattern` with `grouping = .perOccurrence` and
`countIntoLk = false`. -/
theorem matchAtomicPattern_training_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.trainingTrigger
        KeywordAbility.trainingPattern controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.trainingPattern false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only [KeywordAbility.trainingTrigger, KeywordAbility.trainingPattern]
  rw [applyBatchGrouping_perOccurrence_tr]

/-- Resolved live-or-LKI attacking object for an `attackersDeclared` declaration entry `(eo, tgt)`. -/
def resolveTrainingAttacker (post : Game) (eo : EventObject) : GameObject :=
  (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)

/-- True when `liveDecls` contains at least one other declared creature (`otherObj.id ≠ aObj.id`,
`post.isCreature otherObj = true`) whose signed Layer-7 power is strictly greater than
`post.snapshotPower aObj` (CR 702.149a / CR 107.1b). -/
def hasStrongerCoAttacker (post : Game) (liveDecls : Array (GameObject × AttackTarget))
    (aObj : GameObject) : Bool :=
  liveDecls.any fun (otherObj, _) =>
    otherObj.id != aObj.id && post.isCreature otherObj &&
      post.snapshotPower otherObj > post.snapshotPower aObj

/-- Exact `hasStrongerCoAttacker` existential characterization (CR 702.149a / CR 107.1b). -/
theorem hasStrongerCoAttacker_iff (post : Game) (liveDecls : Array (GameObject × AttackTarget))
    (aObj : GameObject) :
    hasStrongerCoAttacker post liveDecls aObj = true ↔
      ∃ p ∈ liveDecls,
        p.1.id ≠ aObj.id ∧ post.isCreature p.1 = true ∧
          post.snapshotPower p.1 > post.snapshotPower aObj := by
  unfold hasStrongerCoAttacker
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨⟨otherObj, tgt⟩, hmem, hcond⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hcond
    exact ⟨(otherObj, tgt), Array.mem_toList_iff.mp hmem, hcond.1.1, hcond.1.2, hcond.2⟩
  · rintro ⟨⟨otherObj, tgt⟩, hmem, hne, hcr, hgt⟩
    refine ⟨(otherObj, tgt), Array.mem_toList_iff.mpr hmem, ?_⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    exact ⟨⟨hne, hcr⟩, hgt⟩

/-- Single inner-loop step for `matchCombatPattern` on `KeywordAbility.trainingPattern`. -/
private def trainingAttackInnerStep (post : Game) (src : GameObject) (eIdx : Nat)
    (liveDecls : Array (GameObject × AttackTarget))
    (st : Array ObjectId × Array TriggerMatchPayload)
    (item : GameObject × AttackTarget) :
    Array ObjectId × Array TriggerMatchPayload :=
  let (seenSubjects, hits) := st
  let (aObj, tgt) := item
  if !seenSubjects.contains aObj.id then
    let seenSubjects' := seenSubjects.push aObj.id
    if post.isCreature aObj && (src.id == aObj.id) then
      let aPow := post.snapshotPower aObj
      if hasStrongerCoAttacker post liveDecls aObj then
        let defP? := match tgt with | .player d => some d | _ => none
        (seenSubjects', hits.push {
          eventIdx := eIdx, cause := some aObj, causeController := defP?,
          lastKnownPower := if aObj.id == src.id then some aPow else none,
          lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
          groupSourceId? := some aObj.id })
      else (seenSubjects', hits)
    else (seenSubjects', hits)
  else (seenSubjects, hits)

private theorem trainingAttackInnerStep_hits_shift (post : Game) (src : GameObject) (eIdx : Nat)
    (liveDecls : Array (GameObject × AttackTarget))
    (items : List (GameObject × AttackTarget))
    (seen : Array ObjectId) (hits : Array TriggerMatchPayload) :
    (items.foldl (trainingAttackInnerStep post src eIdx liveDecls) (seen, hits)).2 =
      hits ++ (items.foldl (trainingAttackInnerStep post src eIdx liveDecls) (seen, #[])).2 := by
  induction items generalizing seen hits with
  | nil => simp
  | cons item rest ih =>
    rcases item with ⟨aObj, tgt⟩
    simp only [List.foldl_cons, trainingAttackInnerStep]
    by_cases hseen : (!seen.contains aObj.id) = true
    · simp only [hseen, ↓reduceIte]
      by_cases hcr : (post.isCreature aObj && (src.id == aObj.id)) = true
      · simp only [hcr, ↓reduceIte]
        by_cases hstr : hasStrongerCoAttacker post liveDecls aObj = true
        · simp only [hstr, ↓reduceIte]
          rw [ih, ih (seen.push aObj.id) (#[].push _)]
          simp only [Array.push_eq_append, Array.append_assoc, Array.empty_append]
        · simp only [hstr, Bool.false_eq_true, ↓reduceIte]
          exact ih (seen.push aObj.id) hits
      · simp only [hcr, Bool.false_eq_true, ↓reduceIte]
        exact ih (seen.push aObj.id) hits
    · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
      exact ih seen hits

/-- Per-event matching payloads produced by `matchCombatPattern` for Training's
`.attacksWithGreaterPower (.sameAs .this)` pattern at event index `eIdx`. -/
private def trainingAttackHitsAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.attackersDeclared _ decls)) =>
    let liveDecls := decls.map fun (eo, tgt) => (resolveTrainingAttacker post eo, tgt)
    (liveDecls.foldl (trainingAttackInnerStep post src eIdx liveDecls) (#[], #[])).2
  | _ => #[]

private theorem foldl_swap_pair_tr {α β γ : Type _} (f : α × β → γ → α × β)
    (l : List γ) (a : α) (b : β) :
    l.foldl (fun (p : β × α) x => let r := f (p.2, p.1) x; (r.2, r.1)) (b, a) =
      let r := l.foldl f (a, b); (r.2, r.1) := by
  induction l generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ _

private theorem matchCombatPattern_training_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.trainingPattern false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ trainingAttackHitsAt post src i e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_tr (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ trainingAttackHitsAt post src i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [trainingAttackHitsAt]
      unfold KeywordAbility.trainingPattern
      cases hch : e.change with
      | engine _ => simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | attackersDeclared p decls =>
            dsimp only
            let liveDecls := decls.map fun x => (resolveTrainingAttacker post x.1, x.2)
            let swappedStep := fun (st : Array TriggerMatchPayload × Array ObjectId)
                (item : GameObject × AttackTarget) =>
              let r := trainingAttackInnerStep post src eIdx liveDecls (st.2, st.1) item
              (r.2, r.1)
            have hpred : ∀ (aObj : GameObject),
                post.evalTriggerPred src srcCtrl aObj (.sameAs .this) none matchCtx? =
                  (src.id == aObj.id) := fun aObj =>
              evalTriggerPred_training_sameAs_this post src aObj srcCtrl none matchCtx?
            have hinner :
                (forIn (m := Id) liveDecls (hits, (#[] : Array ObjectId)) fun x __s =>
                  if (!__s.2.contains x.1.id) = true then
                    if (post.isCreature x.1 &&
                        post.evalTriggerPred src srcCtrl x.1 (.sameAs .this) none matchCtx?) = true then
                      if (liveDecls.any fun x_1 =>
                          x_1.1.id != x.1.id && post.isCreature x_1.1 &&
                            decide (post.snapshotPower x_1.1 > post.snapshotPower x.1)) = true then
                        ForInStep.yield (__s.1.push {
                          eventIdx := eIdx, cause := some x.1,
                          causeController := match x.2 with | .player d => some d | _ => none,
                          lastKnownPower := if (x.1.id == src.id) = true then some (post.snapshotPower x.1) else none,
                          lastKnownToughness := if (x.1.id == src.id) = true then some (post.snapshotToughness x.1) else none,
                          groupSourceId? := some x.1.id }, __s.2.push x.1.id)
                      else ForInStep.yield (__s.1, __s.2.push x.1.id)
                    else ForInStep.yield (__s.1, __s.2.push x.1.id)
                  else ForInStep.yield (__s.1, __s.2)) =
                liveDecls.foldl swappedStep (hits, #[]) := by
              have harr := forIn_array_foldl_id_tr liveDecls (hits, (#[] : Array ObjectId)) swappedStep
              dsimp only [pure] at harr
              rw [← harr]
              congr 1
              funext item st
              rcases item with ⟨aObj, tgt⟩
              rcases st with ⟨curHits, seen⟩
              dsimp only [swappedStep, trainingAttackInnerStep, hasStrongerCoAttacker]
              rw [hpred aObj]
              by_cases hseen : (!seen.contains aObj.id) = true
              · simp only [hseen, ↓reduceIte]
                by_cases hcr : (post.isCreature aObj && (src.id == aObj.id)) = true
                · simp only [hcr, ↓reduceIte]
                  by_cases hstr :
                      (liveDecls.any fun x_1 =>
                        x_1.1.id != aObj.id && post.isCreature x_1.1 &&
                          decide (post.snapshotPower x_1.1 > post.snapshotPower aObj)) = true
                  · simp only [hstr, ↓reduceIte]
                  · simp only [hstr, Bool.false_eq_true, ↓reduceIte]
                · simp only [hcr, Bool.false_eq_true, ↓reduceIte]
              · simp only [hseen, Bool.false_eq_true, ↓reduceIte]
            congr 1
            refine (congrArg Prod.fst hinner).trans ?_
            rw [← Array.foldl_toList, ← Array.foldl_toList,
              foldl_swap_pair_tr (trainingAttackInnerStep post src eIdx liveDecls) liveDecls.toList #[] hits]
            exact trainingAttackInnerStep_hits_shift post src eIdx liveDecls liveDecls.toList #[] hits
          | _ => simp
        | _ => simp

private theorem trainingAttackInnerStep_contains_mono (post : Game) (src : GameObject) (eIdx : Nat)
    (liveDecls : Array (GameObject × AttackTarget))
    (seen : Array ObjectId) (hits : Array TriggerMatchPayload)
    (item : GameObject × AttackTarget) (oid : ObjectId)
    (hmem : seen.contains oid = true) :
    (trainingAttackInnerStep post src eIdx liveDecls (seen, hits) item).1.contains oid = true := by
  rcases item with ⟨aObj, tgt⟩
  dsimp only [trainingAttackInnerStep]
  have hpush : (seen.push aObj.id).contains oid = true := by
    rw [Array.contains_iff_exists_mem_beq] at hmem ⊢
    rcases hmem with ⟨x, hx, hbeq⟩
    exact ⟨x, Array.mem_push_of_mem aObj.id hx, hbeq⟩
  by_cases hseen : (!seen.contains aObj.id) = true
  · simp only [hseen, ↓reduceIte]
    by_cases hcr : (post.isCreature aObj && (src.id == aObj.id)) = true
    · simp only [hcr, ↓reduceIte]
      by_cases hstr : hasStrongerCoAttacker post liveDecls aObj = true
      · simp only [hstr, ↓reduceIte, hpush]
      · simp only [hstr, Bool.false_eq_true, ↓reduceIte, hpush]
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte, hpush]
  · simp only [hseen, Bool.false_eq_true, ↓reduceIte, hmem]

private theorem trainingAttackInnerFold_seen_src_noop (post : Game) (src : GameObject) (eIdx : Nat)
    (liveDecls : Array (GameObject × AttackTarget))
    (items : List (GameObject × AttackTarget))
    (seen : Array ObjectId) (hits : Array TriggerMatchPayload)
    (hseen : seen.contains src.id = true) :
    (items.foldl (trainingAttackInnerStep post src eIdx liveDecls) (seen, hits)).2 = hits := by
  induction items generalizing seen hits with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨aObj, tgt⟩
    simp only [List.foldl_cons]
    have hstep :
        (trainingAttackInnerStep post src eIdx liveDecls (seen, hits) (aObj, tgt)).2 = hits := by
      dsimp only [trainingAttackInnerStep]
      by_cases hnot : (!seen.contains aObj.id) = true
      · simp only [hnot, ↓reduceIte]
        have hne : (src.id == aObj.id) = false := by
          apply Bool.eq_false_iff.mpr
          intro heq
          have hid : src.id = aObj.id := beq_iff_eq.mp heq
          rw [← hid, hseen] at hnot
          exact Bool.noConfusion hnot
        simp [hne]
      · have hf : (!seen.contains aObj.id) = false := Bool.eq_false_iff.mpr hnot
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have hseen' := trainingAttackInnerStep_contains_mono post src eIdx liveDecls seen hits (aObj, tgt)
      src.id hseen
    have hnext := ih (trainingAttackInnerStep post src eIdx liveDecls (seen, hits) (aObj, tgt)).1
      (trainingAttackInnerStep post src eIdx liveDecls (seen, hits) (aObj, tgt)).2 hseen'
    exact hnext.trans hstep

private theorem trainingAttackInnerFold_size_le_one (post : Game) (src : GameObject) (eIdx : Nat)
    (liveDecls : Array (GameObject × AttackTarget))
    (items : List (GameObject × AttackTarget))
    (seen : Array ObjectId) :
    (items.foldl (trainingAttackInnerStep post src eIdx liveDecls) (seen, #[])).2.size ≤ 1 := by
  induction items generalizing seen with
  | nil => simp
  | cons item rest ih =>
    rcases item with ⟨aObj, tgt⟩
    simp only [List.foldl_cons, trainingAttackInnerStep]
    by_cases hnot : (!seen.contains aObj.id) = true
    · simp only [hnot, ↓reduceIte]
      by_cases hcr : (post.isCreature aObj && (src.id == aObj.id)) = true
      · simp only [hcr, ↓reduceIte]
        have hid : src.id = aObj.id := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hcr).2
        have hseenSrc : (seen.push aObj.id).contains src.id = true := by
          rw [Array.contains_iff_exists_mem_beq]
          exact ⟨aObj.id, Array.mem_push_self, by rw [hid]; exact beq_self_eq_true _⟩
        by_cases hstr : hasStrongerCoAttacker post liveDecls aObj = true
        · simp only [hstr, ↓reduceIte]
          rw [trainingAttackInnerFold_seen_src_noop post src eIdx liveDecls rest _ _ hseenSrc]
          simp
        · simp only [hstr, Bool.false_eq_true, ↓reduceIte]
          exact ih (seen.push aObj.id)
      · simp only [hcr, Bool.false_eq_true, ↓reduceIte]
        exact ih (seen.push aObj.id)
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact ih seen

/-- CR 603.2c / CR 702.149a: Each Training instance triggers **at most once** per
`attackersDeclared` event, no matter how many stronger co-attackers attack alongside `src`. -/
theorem matchAtomicPattern_training_singleton_size_le_one (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    (matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause] board
      src srcCtrl KeywordAbility.trainingTrigger KeywordAbility.trainingPattern
      controlLostList matchCtx?).size ≤ 1 := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  have h1 : (List.range' 0 (#[GameEvent.attackersDeclared turn p decls cause]).size 1) = [0] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause])[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  rw [hget]
  dsimp only
  rw [Array.empty_append]
  unfold trainingAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  rw [← Array.foldl_toList]
  exact trainingAttackInnerFold_size_le_one post src 0 _ _ #[]

private theorem trainingAttackInnerFold_empty_of_all_miss (post : Game) (src : GameObject) (eIdx : Nat)
    (liveDecls : Array (GameObject × AttackTarget))
    (items : List (GameObject × AttackTarget))
    (seen : Array ObjectId)
    (hmiss : ∀ item ∈ items,
      ¬(post.isCreature item.1 = true ∧ src.id = item.1.id ∧
        hasStrongerCoAttacker post liveDecls item.1 = true)) :
    (items.foldl (trainingAttackInnerStep post src eIdx liveDecls) (seen, #[])).2 = #[] := by
  induction items generalizing seen with
  | nil => rfl
  | cons item rest ih =>
    rcases item with ⟨aObj, tgt⟩
    have hcur := hmiss (aObj, tgt) List.mem_cons_self
    have hrest : ∀ q ∈ rest,
        ¬(post.isCreature q.1 = true ∧ src.id = q.1.id ∧
          hasStrongerCoAttacker post liveDecls q.1 = true) :=
      fun q hq => hmiss q (List.mem_cons_of_mem _ hq)
    simp only [List.foldl_cons, trainingAttackInnerStep]
    by_cases hnot : (!seen.contains aObj.id) = true
    · simp only [hnot, ↓reduceIte]
      by_cases hcr : (post.isCreature aObj && (src.id == aObj.id)) = true
      · simp only [hcr, ↓reduceIte]
        have ⟨hcr', hid'⟩ := Bool.and_eq_true _ _ |>.mp hcr
        have hstrF : hasStrongerCoAttacker post liveDecls aObj = false :=
          Bool.eq_false_iff.mpr fun hstr => hcur ⟨hcr', beq_iff_eq.mp hid', hstr⟩
        simp only [hstrF, Bool.false_eq_true, ↓reduceIte]
        exact ih (seen.push aObj.id) hrest
      · simp only [hcr, Bool.false_eq_true, ↓reduceIte]
        exact ih (seen.push aObj.id) hrest
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact ih seen hrest

private theorem trainingAttackInnerFold_mem_sound (post : Game) (src : GameObject) (eIdx : Nat)
    (liveDecls : Array (GameObject × AttackTarget))
    (items : List (GameObject × AttackTarget))
    (seen : Array ObjectId) (hits : Array TriggerMatchPayload)
    (h : TriggerMatchPayload)
    (hmem : h ∈ (items.foldl (trainingAttackInnerStep post src eIdx liveDecls) (seen, hits)).2) :
    h ∈ hits ∨
      ∃ aObj tgt, (aObj, tgt) ∈ items ∧
        post.isCreature aObj = true ∧ aObj.id = src.id ∧
        hasStrongerCoAttacker post liveDecls aObj = true ∧
        h = {
          eventIdx := eIdx
          cause := some aObj
          causeController := match tgt with | .player d => some d | _ => none
          lastKnownPower := some (post.snapshotPower aObj)
          lastKnownToughness := some (post.snapshotToughness aObj)
          groupSourceId? := some aObj.id } := by
  induction items generalizing seen hits with
  | nil => exact Or.inl hmem
  | cons item rest ih =>
    rcases item with ⟨aObj, tgt⟩
    simp only [List.foldl_cons] at hmem
    let st' := trainingAttackInnerStep post src eIdx liveDecls (seen, hits) (aObj, tgt)
    have hmem' : h ∈ (rest.foldl (trainingAttackInnerStep post src eIdx liveDecls) (st'.1, st'.2)).2 := hmem
    rcases ih st'.1 st'.2 hmem' with hcur | ⟨a', t', hmem', hcr', hid', hstr', heq'⟩
    · dsimp only [st', trainingAttackInnerStep] at hcur
      by_cases hnot : (!seen.contains aObj.id) = true
      · simp only [hnot, ↓reduceIte] at hcur
        by_cases hcr : (post.isCreature aObj && (src.id == aObj.id)) = true
        · simp only [hcr, ↓reduceIte] at hcur
          by_cases hstr : hasStrongerCoAttacker post liveDecls aObj = true
          · simp only [hstr, ↓reduceIte] at hcur
            rcases Array.mem_push.mp hcur with hold | rfl
            · exact Or.inl hold
            · have ⟨hcr1, hid1⟩ := (Bool.and_eq_true _ _).mp hcr
              have hid : aObj.id = src.id := (beq_iff_eq.mp hid1).symm
              refine Or.inr ⟨aObj, tgt, List.mem_cons_self, hcr1, hid, hstr, ?_⟩
              simp [hid]
          · simp only [hstr, Bool.false_eq_true, ↓reduceIte] at hcur
            exact Or.inl hcur
        · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hcur
          exact Or.inl hcur
      · simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hcur
        exact Or.inl hcur
    · exact Or.inr ⟨a', t', List.mem_cons_of_mem _ hmem', hcr', hid', hstr', heq'⟩

private theorem trainingAttackInnerFold_hit_of_first_match (post : Game) (src : GameObject)
    (eIdx : Nat) (liveDecls : Array (GameObject × AttackTarget))
    (items : List (GameObject × AttackTarget))
    (seen : Array ObjectId)
    (hnotSeen : seen.contains src.id = false)
    (aObj : GameObject) (tgt : AttackTarget)
    (hmem : (aObj, tgt) ∈ items)
    (hfirst : ∀ p ∈ items, p.1.id = src.id → p.1 = aObj)
    (hcr : post.isCreature aObj = true)
    (hid : aObj.id = src.id)
    (hstr : hasStrongerCoAttacker post liveDecls aObj = true) :
    ∃ tgt', (aObj, tgt') ∈ items ∧
      (items.foldl (trainingAttackInnerStep post src eIdx liveDecls) (seen, #[])).2 =
        #[{ eventIdx := eIdx
            cause := some aObj
            causeController := match tgt' with | .player d => some d | _ => none
            lastKnownPower := some (post.snapshotPower aObj)
            lastKnownToughness := some (post.snapshotToughness aObj)
            groupSourceId? := some aObj.id }] := by
  induction items generalizing seen with
  | nil => cases hmem
  | cons item rest ih =>
    rcases item with ⟨xObj, xTgt⟩
    simp only [List.foldl_cons, trainingAttackInnerStep]
    by_cases hxid : xObj.id = src.id
    · have hxEq : xObj = aObj := hfirst (xObj, xTgt) List.mem_cons_self hxid
      subst hxEq
      have hnotX : (!seen.contains xObj.id) = true := by rw [hid, hnotSeen]; rfl
      have hcrX : (post.isCreature xObj && (src.id == xObj.id)) = true := by
        rw [hcr, hid, beq_self_eq_true]; rfl
      have hseenAfter : (seen.push xObj.id).contains src.id = true := by
        rw [Array.contains_iff_exists_mem_beq]
        exact ⟨xObj.id, Array.mem_push_self, by rw [hid]; exact beq_self_eq_true _⟩
      simp only [hnotX, ↓reduceIte, hcrX, hstr]
      rw [trainingAttackInnerFold_seen_src_noop post src eIdx liveDecls rest _ _ hseenAfter]
      refine ⟨xTgt, List.mem_cons_self, ?_⟩
      simp [hid]
    · have hmemRest : (aObj, tgt) ∈ rest := by
        rcases List.mem_cons.mp hmem with heq | hrest
        · injection heq with h1 _
          exact absurd (h1 ▸ hid) hxid
        · exact hrest
      have hfirstRest : ∀ p ∈ rest, p.1.id = src.id → p.1 = aObj :=
        fun p hp => hfirst p (List.mem_cons_of_mem _ hp)
      have hbeqFalse : (src.id == xObj.id) = false :=
        Bool.eq_false_iff.mpr fun h => hxid (beq_iff_eq.mp h).symm
      by_cases hnotX : (!seen.contains xObj.id) = true
      · simp only [hnotX, ↓reduceIte, hbeqFalse, Bool.and_false, Bool.false_eq_true]
        have hnotSeen' : (seen.push xObj.id).contains src.id = false := by
          apply Bool.eq_false_iff.mpr
          intro hc
          rw [Array.contains_iff_exists_mem_beq] at hc
          rcases hc with ⟨y, hy, hbeq⟩
          rcases Array.mem_push.mp hy with hyOld | rfl
          · have hOld : seen.contains src.id = true :=
              Array.contains_iff_exists_mem_beq.mpr ⟨y, hyOld, hbeq⟩
            rw [hnotSeen] at hOld
            exact Bool.noConfusion hOld
          · exact hxid (beq_iff_eq.mp hbeq).symm
        rcases ih (seen.push xObj.id) hnotSeen' hmemRest hfirstRest with ⟨tgt', ht', hres⟩
        exact ⟨tgt', List.mem_cons_of_mem _ ht', hres⟩
      · simp only [hnotX, Bool.false_eq_true, ↓reduceIte]
        rcases ih seen hnotSeen hmemRest hfirstRest with ⟨tgt', ht', hres⟩
        exact ⟨tgt', List.mem_cons_of_mem _ ht', hres⟩

/-- CR 702.149a / CR 107.1b / CR 506.3 / CR 508.3a / CR 603.2c: Whenever `src` (as a creature) is
declared as an attacker in `attackersDeclared` alongside at least one other declared creature
`other` with strictly greater signed Layer-7 power (`post.snapshotPower other > post.snapshotPower src`,
covering negative powers per CR 107.1b, arbitrary player/planeswalker/battle targets per CR 506.3,
and multiple stronger co-attackers), `matchAtomicPattern` for `trainingTrigger` produces
**exactly one** trigger payload for `src` (recording `cause = some src`,
`lastKnownPower = some (post.snapshotPower src)`, `lastKnownToughness = some (post.snapshotToughness src)`,
and `groupSourceId? = some src.id`). -/
theorem matchAtomicPattern_training_attackersDeclared_hit (pre : GameSnapshot) (post board : Game)
    (src other : GameObject) (srcCtrl : PlayerId) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (eoSrc eoOther : EventObject) (tgtSrc tgtOther : AttackTarget)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hmemSrc : (eoSrc, tgtSrc) ∈ decls)
    (hresSrc : resolveTrainingAttacker post eoSrc = src)
    (huniqSrc : ∀ q ∈ decls, (resolveTrainingAttacker post q.1).id = src.id →
      resolveTrainingAttacker post q.1 = src)
    (hcrSrc : post.isCreature src = true)
    (hmemOther : (eoOther, tgtOther) ∈ decls)
    (hresOther : resolveTrainingAttacker post eoOther = other)
    (hne : other.id ≠ src.id)
    (hcrOther : post.isCreature other = true)
    (hgt : post.snapshotPower other > post.snapshotPower src) :
    ∃ tgt', (src, tgt') ∈ decls.map (fun (eo, tgt) => (resolveTrainingAttacker post eo, tgt)) ∧
      matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause] board
        src srcCtrl KeywordAbility.trainingTrigger KeywordAbility.trainingPattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some src
          causeController := match tgt' with | .player d => some d | _ => none
          lastKnownPower := some (post.snapshotPower src)
          lastKnownToughness := some (post.snapshotToughness src)
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  have h1 : (List.range' 0 (#[GameEvent.attackersDeclared turn p decls cause]).size 1) = [0] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause])[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  rw [hget]
  dsimp only
  rw [Array.empty_append]
  unfold trainingAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  rw [← Array.foldl_toList]
  let liveDecls := decls.map fun (eo, tgt) => (resolveTrainingAttacker post eo, tgt)
  have hmemSrcL : (src, tgtSrc) ∈ liveDecls.toList := by
    rw [Array.mem_toList_iff]
    exact Array.mem_map.mpr ⟨(eoSrc, tgtSrc), hmemSrc, by simp [hresSrc]⟩
  have hmemOtherA : (other, tgtOther) ∈ liveDecls :=
    Array.mem_map.mpr ⟨(eoOther, tgtOther), hmemOther, by simp [hresOther]⟩
  have hstr : hasStrongerCoAttacker post liveDecls src = true :=
    (hasStrongerCoAttacker_iff post liveDecls src).mpr ⟨(other, tgtOther), hmemOtherA, hne, hcrOther, hgt⟩
  have hfirst : ∀ q ∈ liveDecls.toList, q.1.id = src.id → q.1 = src := by
    intro q hq hqid
    rw [Array.mem_toList_iff] at hq
    rcases Array.mem_map.mp hq with ⟨⟨eo, tgt⟩, hmem, rfl⟩
    exact huniqSrc (eo, tgt) hmem hqid
  rcases trainingAttackInnerFold_hit_of_first_match post src 0 liveDecls liveDecls.toList #[] (by simp)
      src tgtSrc hmemSrcL hfirst hcrSrc rfl hstr with ⟨tgt', ht', heq⟩
  exact ⟨tgt', Array.mem_toList_iff.mp ht', heq⟩

/-- CR 702.149a: When `src` attacks **alone** (`decls = #[(eo, tgt)]`), Training does NOT trigger
(`matchAtomicPattern` returns `#[]`), regardless of `src`'s power. -/
theorem matchAtomicPattern_training_solo_empty (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (p : PlayerId)
    (eo : EventObject) (tgt : AttackTarget) (cause : Option EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(eo, tgt)] cause] board
      src srcCtrl KeywordAbility.trainingTrigger KeywordAbility.trainingPattern
      controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  have h1 : (List.range' 0 (#[GameEvent.attackersDeclared turn p #[(eo, tgt)] cause]).size 1) = [0] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.attackersDeclared turn p #[(eo, tgt)] cause])[0]? =
      some (GameEvent.attackersDeclared turn p #[(eo, tgt)] cause) := rfl
  rw [hget]
  dsimp only
  rw [Array.empty_append]
  unfold trainingAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  rw [← Array.foldl_toList]
  apply trainingAttackInnerFold_empty_of_all_miss
  intro item hmem ⟨_, _, hstr⟩
  rw [hasStrongerCoAttacker_iff] at hstr
  rcases hstr with ⟨q, hq, hne, _, _⟩
  simp only [Array.toList_map, List.map_cons, List.map_nil, List.mem_singleton] at hmem
  rcases Array.mem_map.mp hq with ⟨x, hx, rfl⟩
  simp at hx
  subst hx
  subst hmem
  exact hne rfl

/-- CR 702.149a / CR 107.1b: When every other declared creature has equal or lesser power than
`src` (i.e., no distinct declared creature has `post.snapshotPower other > post.snapshotPower aObj`),
Training does NOT trigger (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_training_no_stronger_empty (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hnoStr : ∀ q ∈ decls, (resolveTrainingAttacker post q.1).id = src.id →
      ∀ r ∈ decls,
        let aObj := resolveTrainingAttacker post q.1
        let other := resolveTrainingAttacker post r.1
        other.id ≠ aObj.id → post.isCreature other = true →
          post.snapshotPower other ≤ post.snapshotPower aObj) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause] board
      src srcCtrl KeywordAbility.trainingTrigger KeywordAbility.trainingPattern
      controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  have h1 : (List.range' 0 (#[GameEvent.attackersDeclared turn p decls cause]).size 1) = [0] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause])[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  rw [hget]
  dsimp only
  rw [Array.empty_append]
  unfold trainingAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  rw [← Array.foldl_toList]
  apply trainingAttackInnerFold_empty_of_all_miss
  intro item hmem ⟨_, hid, hstr⟩
  rw [Array.mem_toList_iff] at hmem
  rcases Array.mem_map.mp hmem with ⟨q, hq, rfl⟩
  rw [hasStrongerCoAttacker_iff] at hstr
  rcases hstr with ⟨r', hr', hne, hcr, hgt⟩
  rcases Array.mem_map.mp hr' with ⟨r, hr, rfl⟩
  dsimp only at hne hcr hgt
  have hle := hnoStr q hq hid.symm r hr hne hcr
  omega

/-- CR 702.149a: When `src` is not among the declared attackers in `decls`, Training does NOT
trigger (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_training_other_attackers_empty (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hnone : ∀ q ∈ decls, (resolveTrainingAttacker post q.1).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause] board
      src srcCtrl KeywordAbility.trainingTrigger KeywordAbility.trainingPattern
      controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  have h1 : (List.range' 0 (#[GameEvent.attackersDeclared turn p decls cause]).size 1) = [0] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause])[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  rw [hget]
  dsimp only
  rw [Array.empty_append]
  unfold trainingAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  rw [← Array.foldl_toList]
  apply trainingAttackInnerFold_empty_of_all_miss
  intro item hmem ⟨_, hid, _⟩
  rw [Array.mem_toList_iff] at hmem
  rcases Array.mem_map.mp hmem with ⟨q, hq, rfl⟩
  exact hnone q hq hid.symm

/-- CR 702.149a / CR 506.3: When the resolved object for `src` is not a creature
(`post.isCreature aObj = false`), Training does NOT trigger (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_training_noncreature_empty (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hnoncr : ∀ q ∈ decls, (resolveTrainingAttacker post q.1).id = src.id →
      post.isCreature (resolveTrainingAttacker post q.1) = false) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause] board
      src srcCtrl KeywordAbility.trainingTrigger KeywordAbility.trainingPattern
      controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  have h1 : (List.range' 0 (#[GameEvent.attackersDeclared turn p decls cause]).size 1) = [0] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause])[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  rw [hget]
  dsimp only
  rw [Array.empty_append]
  unfold trainingAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  rw [← Array.foldl_toList]
  apply trainingAttackInnerFold_empty_of_all_miss
  intro item hmem ⟨hcr, hid, _⟩
  rw [Array.mem_toList_iff] at hmem
  rcases Array.mem_map.mp hmem with ⟨q, hq, rfl⟩
  have hf := hnoncr q hq hid.symm
  rw [hf] at hcr
  exact Bool.noConfusion hcr

/-- CR 508.3a / CR 702.149a: `GameEvent.becameAttacking` (e.g., Myriad or Sneak putting a creature
onto the battlefield attacking without declaring it) never triggers Training. -/
theorem matchAtomicPattern_training_becameAttacking_empty (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause] board
      src srcCtrl KeywordAbility.trainingTrigger KeywordAbility.trainingPattern
      controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  rfl

/-- CR 506.4 / CR 509.1g–h / CR 509.3c / CR 702.149a: Any singleton batch whose event is not
`.rules (.combat (.attackersDeclared _ _))` (covering `blockersDeclared`, `becameBlocked`,
`addedBlockers`, `remainedUnblocked`, `removedFromCombat`, and all non-combat events) never
triggers Training. -/
theorem matchAtomicPattern_training_nonAttack_empty (pre : GameSnapshot) (post board : Game)
    (src : GameObject) (srcCtrl : PlayerId) (e : GameEvent)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hnotAtk : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchAtomicPattern pre post #[e] board src srcCtrl KeywordAbility.trainingTrigger
      KeywordAbility.trainingPattern controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl]
  have h1 : (List.range' 0 (#[e] : Array GameEvent).size 1) = [0] := rfl
  rw [h1, List.foldl_cons, List.foldl_nil]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  rw [hget]
  dsimp only
  rw [Array.empty_append]
  unfold trainingAttackHitsAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | attackersDeclared p decls => exact absurd hch (hnotAtk p decls)
      | _ => rfl
    | _ => rfl

/-- CR 702.149a / CR 107.1b / CR 508.3a / CR 603.2: General batch soundness — every trigger
payload emitted by `matchAtomicPattern` for `trainingTrigger` across ANY `batch` comes from an
`attackersDeclared` event in `batch` where `src` (as a creature) was declared attacking alongside
at least one other declared creature with strictly greater signed Layer-7 power. -/
theorem matchAtomicPattern_training_mem_sound (pre : GameSnapshot) (post board : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) (h : TriggerMatchPayload)
    (hmem : h ∈ matchAtomicPattern pre post batch board src srcCtrl
      KeywordAbility.trainingTrigger KeywordAbility.trainingPattern controlLostList matchCtx?) :
    ∃ e ∈ batch, ∃ p decls eoSrc tgtSrc eoOther tgtOther,
      e.change = .rules (.combat (.attackersDeclared p decls)) ∧
      (eoSrc, tgtSrc) ∈ decls ∧
      (eoOther, tgtOther) ∈ decls ∧
      let aObj := resolveTrainingAttacker post eoSrc
      let other := resolveTrainingAttacker post eoOther
      post.isCreature aObj = true ∧
      aObj.id = src.id ∧
      other.id ≠ aObj.id ∧
      post.isCreature other = true ∧
      post.snapshotPower other > post.snapshotPower aObj ∧
      h.cause = some aObj ∧
      h.groupSourceId? = some src.id := by
  rw [matchAtomicPattern_training_eq_matchCombatPattern, matchCombatPattern_training_eq_foldl] at hmem
  suffices ∀ (idxs : List Nat) (acc : Array TriggerMatchPayload),
      h ∈ idxs.foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ trainingAttackHitsAt post src i e
        | none => hits) acc →
      h ∈ acc ∨
        ∃ e ∈ batch, ∃ p decls eoSrc tgtSrc eoOther tgtOther,
          e.change = .rules (.combat (.attackersDeclared p decls)) ∧
          (eoSrc, tgtSrc) ∈ decls ∧
          (eoOther, tgtOther) ∈ decls ∧
          let aObj := resolveTrainingAttacker post eoSrc
          let other := resolveTrainingAttacker post eoOther
          post.isCreature aObj = true ∧
          aObj.id = src.id ∧
          other.id ≠ aObj.id ∧
          post.isCreature other = true ∧
          post.snapshotPower other > post.snapshotPower aObj ∧
          h.cause = some aObj ∧
          h.groupSourceId? = some src.id by
    rcases this (List.range' 0 batch.size 1) #[] hmem with hnil | hex
    · simp at hnil
    · exact hex
  intro idxs
  induction idxs with
  | nil => intro acc hacc; exact Or.inl hacc
  | cons idx rest ih =>
    intro acc hacc
    simp only [List.foldl_cons] at hacc
    rcases ih _ hacc with hstep | hex
    · cases hget : batch[idx]? with
      | none =>
        rw [hget] at hstep
        exact Or.inl hstep
      | some e =>
        rw [hget] at hstep
        rcases Array.mem_append.mp hstep with hold | hnew
        · exact Or.inl hold
        · have heMem : e ∈ batch := Array.mem_of_getElem? hget
          unfold trainingAttackHitsAt at hnew
          cases hch : e.change with
          | engine _ => rw [hch] at hnew; simp at hnew
          | rules r =>
            cases r with
            | combat c =>
              cases c with
              | attackersDeclared p decls =>
                rw [hch] at hnew
                dsimp only at hnew
                rw [← Array.foldl_toList] at hnew
                rcases trainingAttackInnerFold_mem_sound post src idx _ _ #[] #[] h hnew with h0 | ⟨aObj, tgt, haMem, hcr, hid, hstr, rfl⟩
                · simp at h0
                · rw [Array.mem_toList_iff] at haMem
                  rcases Array.mem_map.mp haMem with ⟨⟨eoSrc, tgtSrc⟩, hmemSrc, hpairSrc⟩
                  cases hpairSrc
                  rw [hasStrongerCoAttacker_iff] at hstr
                  rcases hstr with ⟨⟨other, tgtOther⟩, hmemOther, hne, hcrO, hgtO⟩
                  rcases Array.mem_map.mp hmemOther with ⟨⟨eoOther, tgtOther'⟩, hmemOtherD, hpairO⟩
                  cases hpairO
                  exact Or.inr ⟨e, heMem, p, decls, eoSrc, tgtSrc, eoOther, tgtOther',
                    hch, hmemSrc, hmemOtherD, hcr, hid, hne, hcrO, hgtO, rfl, by simp [hid]⟩
              | _ => rw [hch] at hnew; simp at hnew
            | _ => rw [hch] at hnew; simp at hnew
    · exact Or.inr hex

/-! ### 6. CR 702.149a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Trigger Doubling, Departed-Controller Filtering & Combat Reducers -/

/-- CR 113.6 / CR 702.149a: `trainingTrigger.activeZones` contains `zk` if and only if
`zk = .battlefield`. -/
theorem trainingTrigger_activeZones_iff (zk : ZoneKind) :
    KeywordAbility.trainingTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  have hzones : KeywordAbility.trainingTrigger.activeZones = #[.battlefield] := rfl
  rw [hzones]
  unfold Array.contains
  rw [← Array.any_toList]
  cases zk <;> decide

/-- CR 603.4 / CR 702.149a: Training has no intervening-`"if"` clause, so `triggerConditionHolds`
is unconditionally `true` (removing or shrinking the stronger co-attacker while the trigger is on
the stack never prevents resolution). -/
theorem triggerConditionHolds_training (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.trainingTrigger cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.trainingTrigger, KeywordAbility.trainingPattern, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_tr (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 508.3a / CR 603.2d / CR 702.149a: Because Training IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_training_attackDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount false)) incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true)
    (hatkMatch : decls.any (fun (eo, _) =>
      g.evalStaticPredFull doubler controller (lkiEventObjectAsGameObject eo) pred) = true) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.attackersDeclared turn p decls cause))
      (matchedPat? := some KeywordAbility.trainingPattern) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some KeywordAbility.trainingPattern)
    sc extra (some (.attackedWith pred minCount false)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_attackersDeclared g doubler controller pred
      minCount turn p decls cause (some KeywordAbility.trainingPattern) hatkMatch)
    hscope

/-- CR 603.2d / CR 702.149a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ...)) incEmb)`) contributes `0` extra
trigger copies when the triggering event is `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_training_damageDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (sc : ObjectFilter) (extra : Nat) (combatOnly noncombatOnly : Bool) (minAmt : Nat)
    (srcPred? : Option ObjectPred) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb))])
    (hnoEff : ∀ q ∈ g.activeEffects, ∀ oid ex d, q.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.attackersDeclared turn p decls cause))
      (matchedPat? := some KeywordAbility.trainingPattern) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some KeywordAbility.trainingPattern)
    sc extra (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb hsrcBf hperms
    hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_attackersDeclared g doubler controller
      combatOnly noncombatOnly minAmt srcPred? turn p decls cause
      (some KeywordAbility.trainingPattern))
    hnoEff

/-- CR 603.2d / CR 702.149a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.attackersDeclared` or `GameEvent.trained`. -/
theorem extraTriggerCopies_training_unfilteredDoubler_adds (g : Game)
    (controller : PlayerId) (source doubler : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_unfilteredDoubler_adds g controller source doubler
    causeEv? matchedPat? sc extra incEmb hsrcBf hnotEmb hperms hstat hscope

/-- CR 603.2d / CR 702.149a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_training_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.149a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_tr (g : Game) (wts : Array WaitingTrigger)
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

/-- CR 110.1 / CR 702.26b: An object belongs to `g.battlefield` iff it belongs to
`g.zoneObjects .battlefield` and is not phased out. -/
theorem mem_battlefield_iff_tr (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_tr (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_tr]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

private theorem zoneKind_beq_battlefield_iff_tr (zk : ZoneKind) :
    (zk == ZoneKind.battlefield) = true ↔ zk = .battlefield := by
  cases zk <;> decide

private theorem zone_eq_battlefield_of_mem_zoneObjects_battlefield_tr (g : Game) (o : GameObject)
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
            exact (zoneKind_beq_battlefield_iff_tr _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_battlefield_iff_tr _).mp (Array.mem_filter.mp ho).2
    · exact (zoneKind_beq_battlefield_iff_tr _).mp (Array.mem_filter.mp ho).2
  cases hz : o.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 110.1 / CR 702.26b: Every object in `g.battlefield` satisfies `o.isOnBattlefield = true`. -/
theorem isOnBattlefield_of_mem_battlefield_tr (g : Game) (o : GameObject)
    (ho : o ∈ g.battlefield) :
    o.isOnBattlefield = true := by
  rcases (mem_battlefield_iff_tr g o).mp ho with ⟨hz, hph⟩
  have hzone := zone_eq_battlefield_of_mem_zoneObjects_battlefield_tr g o hz
  simp [GameObject.isOnBattlefield, hzone, hph]
  rfl

/-- CR 508.1m / CR 702.149a: Applying a singleton `CombatEvent.attackersDeclared p #[(atk, tgt)]`
to an attacker found at index `i` in `g.objects` sets `status.attackingTarget = some tgt` and
`status.attacking = true`. -/
theorem applyCombatEvent_attackersDeclared_singleton_sets_attacking_tr (g : Game) (p : PlayerId)
    (atk : EventObject) (tgt : AttackTarget) (i : Nat)
    (hfind : atk.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.attackersDeclared p #[(atk, tgt)])
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = some tgt ∧
      (g'.objects[i]'hi').status.attacking = true := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt atk.id i hfind
  have hstep :
      g.applyCombatEvent (.attackersDeclared p #[(atk, tgt)]) =
        g.setObjectAt i
          { g.objects[i]'hi with status :=
            { (g.objects[i]'hi).status with attackingTarget := some tgt } }
          hi rfl rfl := by
    unfold applyCombatEvent
    dsimp only
    rw [← Array.foldl_toList]
    have hlist : (#[(atk, tgt)] : Array (EventObject × AttackTarget)).toList = [(atk, tgt)] := rfl
    rw [hlist, List.foldl_cons, List.foldl_nil]
    split
    next i' h' =>
      have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
      subst heq
      rfl
    next h' =>
      exact absurd (h'.symm.trans hfind) (by simp)
  dsimp only
  rw [hstep]
  have hi' : i < (g.setObjectAt i
      { g.objects[i]'hi with status :=
        { (g.objects[i]'hi).status with attackingTarget := some tgt } }
      hi rfl rfl).objects.size := by
    simp [Game.setObjectAt, hi]
  refine ⟨hi', ?_, ?_⟩
  · simp [Game.setObjectAt]
  · simp [Game.setObjectAt, Status.attacking]

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none` (`status.attacking = false`), `blocking = #[]`, and
`blocked = false`, while leaving `status.plusOnePlusOne` untouched. -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_tr (g : Game) (eo : EventObject)
    (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat eo)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = none ∧
      (g'.objects[i]'hi').status.attacking = false ∧
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'(g.option_bind_findObjectIdx?_lt eo.id i hfind)).status.plusOnePlusOne := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
  unfold applyCombatEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    have hi' : i' < (g.setObjectAt i'
        { g.objects[i']'hi with status :=
          { (g.objects[i']'hi).status with
            attackingTarget := none, blocking := #[], blocked := false } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hi]
    refine ⟨hi', ?_, ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt, Status.attacking]
    · simp [Game.setObjectAt, Status.plusOnePlusOne]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-! ### 7. CR 702.149a–c / CR 101.2 / CR 110.1 / CR 113.7a / CR 115.10a / CR 122.1 / CR 400.7 / CR 506.4 / CR 603.4 / CR 616.1 / CR 700.7 / CR 702.26b — Trigger Resolution, Counter Placement, Prevention, Replacements & `finishTrain` -/

/-- CR 110.1 / CR 702.149a: With no `sourceId`, `resolveLiveObjects` on `.this` returns `#[]`
(even if `ctx.sourceSnapshot` is populated with an LKI snapshot). -/
theorem resolveLiveObjects_this_noSource_tr (g : Game) (ctx : InterpCtx)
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

/-- CR 110.1 / CR 113.7a / CR 400.7 / CR 702.149a: When the Training source permanent has already
left the battlefield before resolution (`g.findLiveSourceObject? sid = none`), `resolveLiveObjects`
on `.this` returns `#[]` regardless of any LKI snapshots in `g.currentTriggerLkiObjects`,
`ctx.sourceSnapshot`, or `g.lastKnownBefore?`. -/
theorem resolveLiveObjects_this_departed_tr (g : Game) (ctx : InterpCtx) (sid : ObjectId)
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

/-- CR 110.1 / CR 702.149a: When the Training source permanent is still live
(`g.findLiveSourceObject? sid = some src`) and not overridden by a trigger LKI entry,
`resolveLiveObjects` on `.this` resolves to `#[src]`. -/
theorem resolveLiveObjects_this_live_tr (g : Game) (ctx : InterpCtx) (sid : ObjectId)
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

/-- CR 110.1 / CR 702.149a,c: Resolving `trainingTrigger`'s `PermanentOp.train .this` with no
`sourceId` logs `"The triggered ability's source is no longer in play. No counter is put."` and
emits zero counter and zero `.trained` events. -/
theorem execPermanent_training_noSource (g : Game) (ctx : InterpCtx)
    (hsrc : ctx.sourceId = none) :
    execPermanent g ctx (.train .this) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_train]
  dsimp only
  rw [resolveLiveObjects_this_noSource_tr g ctx hsrc]
  rfl

/-- CR 400.7 / CR 113.7a / CR 702.149a,c: Resolving `trainingTrigger`'s `PermanentOp.train .this`
after the source creature has left the battlefield (`findLiveSourceObject? sid = none`) places NO
counter and emits NO `.trained` event (regardless of LKI snapshots). -/
theorem execPermanent_training_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hsrc : ctx.sourceId = some sid)
    (hgone : g.findLiveSourceObject? sid = none) :
    execPermanent g ctx (.train .this) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_train]
  dsimp only
  rw [resolveLiveObjects_this_departed_tr g ctx sid hsrc hgone]
  rfl

/-- CR 400.7 / CR 702.26b / CR 702.149a,c: Resolving `trainingTrigger`'s `PermanentOp.train .this`
when the source permanent is no longer phased in on the battlefield (`src.isOnBattlefield = false`,
covering both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) places
NO counter and emits NO `.trained` event. -/
theorem execPermanent_training_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execPermanent g ctx (.train .this) =
      (g.logMsg "The triggered ability's source is no longer in play. No counter is put.", none, #[]) := by
  rw [execPermanent_train]
  dsimp only
  rw [resolveLiveObjects_this_live_tr g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[] := by
    apply Array.ext'
    simp [hnotBf]
  rw [hfilt]
  rfl

/-- CR 702.149a,c / CR 113.7a / CR 115.10a / CR 122.1 / CR 506.4 / CR 603.4 / CR 616.1 / CR 700.7:
Full end-to-end `execPermanent` reduction for `trainingTrigger` when the source permanent `src` is
live and phased in on the battlefield: runs `addPlusOnePlusOneTo src 1` inside a single
`withBatch (some (interpCause g ctx))` batch WITHOUT re-checking Training, co-attackers, power,
targeting/Shroud/Protection, creature type, combat status, or controller identity, then chains
`WorkStep.finishTrain` if paused on a CR 616.1 replacement choice or calls `finishTrain` directly
otherwise. -/
theorem execPermanent_training_live_on_battlefield (g : Game) (ctx : InterpCtx)
    (sid : ObjectId) (src : GameObject)
    (hsrc : ctx.sourceId = some sid)
    (hlki : g.currentTriggerLkiObjects.find? (·.1 == sid) = none)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execPermanent g ctx (.train .this) =
      let cause := interpCause g ctx
      let evIdxBefore := g.events.size
      let g1 := g.withBatch (some cause) fun g' =>
        let g' := g'.addPlusOnePlusOneTo src 1 (byPlayer := some ctx.controller) (cause := some cause)
        if g'.sbaPaused || (match g'.pending with | .chooseReplacement .. => true | _ => false) then
          g'.chainWork (.finishTrain src.id ctx.controller evIdxBefore cause)
        else
          g'.finishTrain src.id ctx.controller evIdxBefore cause
      (g1, none, #[]) := by
  rw [execPermanent_train]
  dsimp only
  rw [resolveLiveObjects_this_live_tr g ctx sid src hsrc hlki hlive]
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    apply Array.ext'
    simp [hbf]
  rw [hfilt]
  rfl

/-- CR 101.2 / CR 702.149a: When `g.cantHaveCountersPutOn target .plusOnePlusOne = true`
(e.g., *Solemnity*), `replaceCountersPutChoice` returns `0` counters and no replacement prompt. -/
theorem replaceCountersPutChoice_cantHaveCountersPutOn_tr (g : Game) (target : GameObject)
    (n : Nat) (putter : Option PlayerId) (entersWith : Bool) (cause : Option EventCause) :
    g.cantHaveCountersPutOn target .plusOnePlusOne = true →
    g.replaceCountersPutChoice target .plusOnePlusOne n (putter := putter)
        (entersWith := entersWith) (cause := cause) =
      (0, #[], cause, none, g.replacementOrder) := by
  intro hcant
  unfold replaceCountersPutChoice
  simp [hcant]

/-- CR 101.2 / CR 702.149a: When `g.cantHaveCountersPutOn src .plusOnePlusOne = true` (and
`g.sbaPaused = false`, `g.findObject? src.id = some src`), `addPlusOnePlusOneTo src 1` places zero
counters and leaves `g` completely unchanged. -/
theorem addPlusOnePlusOneTo_training_cantHaveCountersPutOn (g : Game) (src : GameObject)
    (byPlayer : Option PlayerId) (cause : Option EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hfind : g.findObject? src.id = some src)
    (hcant : g.cantHaveCountersPutOn src .plusOnePlusOne = true) :
    g.addPlusOnePlusOneTo src 1 (entersWith := false) (byPlayer := byPlayer) (cause := cause) = g := by
  unfold addPlusOnePlusOneTo putCountersCore
  simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, hnotPaused, Bool.false_eq_true, hfind,
    Bool.false_and]
  rw [replaceCountersPutChoice_cantHaveCountersPutOn_tr g src 1 _ false cause hcant]
  simp [consumeReplacementOrder]

/-- CR 122.1 / CR 616.1 / CR 702.149a: When `g.sbaPaused = false`, `g.findObject? src.id = some src`,
and `replaceCountersPutChoice` resolves without opening a choice to `(n', applied, cause', none, rem)`
with `n' > 0` (either `n' = 1` with no replacements or scaled `n'` under CR 616.1 counter
replacements such as *Hardened Scales* or *Doubling Season*), `addPlusOnePlusOneTo src 1`
records `n'` `+1/+1` counters via `recordCounterPutAndReconcile` and logs the placement. -/
theorem addPlusOnePlusOneTo_training_resolves (g : Game) (src : GameObject)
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

/-- CR 616.1 / CR 702.149a: When non-commuting CR 616.1 counter replacements cause
`replaceCountersPutChoice` to return `choice? = some (chooser, choices)`, `addPlusOnePlusOneTo src 1`
pauses via `promptChooseReplacement` to let `chooser` order the replacements. -/
theorem addPlusOnePlusOneTo_training_replacement_pause (g : Game) (src : GameObject)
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

/-- CR 122.1 / CR 702.149a: When no active `.whileSourceHasCounter` control or copy effect watches
`(src.id, .plusOnePlusOne)`, `recordCounterPutAndReconcile` for `.plusOnePlusOne` reduces directly
to a single `g.record (GameEvent.counters g.turnNumber putter (g.snapshot src) .plusOnePlusOne n' (cause := finalCause))`. -/
theorem recordCounterPutAndReconcile_plusOnePlusOne_clean_tr (g : Game) (src : GameObject)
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

/-- CR 702.149c: True iff event `ev` records putting one or more `+1/+1` counters onto object
`targetId`. -/
def eventPutPlusOneOn (targetId : ObjectId) (ev : GameEvent) : Bool :=
  match ev.change with
  | .rules (.permanent (.counters (.object eo) .plusOnePlusOne (.put n) _)) =>
    eo.id == some targetId && n > 0
  | _ => false

/-- CR 702.149c: Exact `eventPutPlusOneOn` characterization. -/
theorem eventPutPlusOneOn_iff (targetId : ObjectId) (ev : GameEvent) :
    eventPutPlusOneOn targetId ev = true ↔
      ∃ eo n actor?,
        ev.change = .rules (.permanent (.counters (.object eo) .plusOnePlusOne (.put n) actor?)) ∧
        eo.id = some targetId ∧ n > 0 := by
  unfold eventPutPlusOneOn
  cases hch : ev.change with
  | engine _ => simp
  | rules r =>
    cases r with
    | permanent p =>
      cases p with
      | counters tgt kind delta actor? =>
        cases tgt with
        | object eo =>
          cases kind with
          | plusOnePlusOne =>
            cases delta with
            | put n =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
              constructor
              · intro ⟨hid, hpos⟩; exact ⟨eo, n, actor?, rfl, hid, hpos⟩
              · rintro ⟨eo', n', actor'?, heq, hid, hpos⟩
                injection heq with h1
                injection h1 with h2
                injection h2 with h3 _ h4 _
                injection h3 with heo
                injection h4 with hn
                subst heo; subst hn
                exact ⟨hid, hpos⟩
            | _ => simp
          | _ => simp
        | _ => simp
      | _ => simp
    | _ => simp

private theorem putPlusOne_step_eq (targetId : ObjectId) (ch : GameChange) :
    (match ch with
    | .rules (.permanent (.counters (.object eo) .plusOnePlusOne (.put n) _)) =>
      if (eo.id == some targetId && decide (n > 0)) = true then
        ForInStep.done (some true, ())
      else
        ForInStep.yield (none, ())
    | _ => ForInStep.yield (none, ()) : Id (ForInStep (Option Bool × Unit))) =
    if (match ch with
        | .rules (.permanent (.counters (.object eo) .plusOnePlusOne (.put n) _)) =>
          eo.id == some targetId && decide (n > 0)
        | _ => false) = true then
      ForInStep.done (some true, ())
    else
      ForInStep.yield (none, ()) := by
  cases ch with
  | engine _ => rfl
  | rules re =>
    cases re with
    | permanent pe =>
      cases pe with
      | counters tgt kind delta _ =>
        cases tgt with
        | object eo =>
          cases kind with
          | plusOnePlusOne =>
            cases delta with
            | put n => rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

private theorem forIn'_list_putPlusOne_iff (events : Array GameEvent) (targetId : ObjectId)
    (l : List Nat) (hl : ∀ j ∈ l, j < events.size)
    (step : (j : Nat) → j ∈ l → (Option Bool × Unit) → Id (ForInStep (Option Bool × Unit)))
    (hstep : ∀ (j : Nat) (hj : j ∈ l) (s : Option Bool × Unit),
      step j hj s =
        if eventPutPlusOneOn targetId (events[j]'(hl j hj)) = true then
          ForInStep.done (some true, ())
        else
          ForInStep.yield (none, ())) :
    (match (forIn' (m := Id) l ((none : Option Bool), ()) step).run.1 with
    | some r => r
    | none => false) = true ↔
    ∃ (j : Nat) (hj : j ∈ l), eventPutPlusOneOn targetId (events[j]'(hl j hj)) = true := by
  induction l with
  | nil =>
    simp only [List.forIn'_nil, pure, Id.run, Bool.false_eq_true, false_iff, not_exists]
    intro j hj _
    exact List.not_mem_nil hj
  | cons i rest ih =>
    have hi : i < events.size := hl i List.mem_cons_self
    have hrest : ∀ j ∈ rest, j < events.size := fun j hj => hl j (List.mem_cons_of_mem i hj)
    simp only [List.forIn'_cons]
    rw [hstep i List.mem_cons_self (none, ())]
    by_cases hhit : eventPutPlusOneOn targetId (events[i]'hi) = true
    · simp only [hhit, ↓reduceIte, bind, pure, Id.run]
      exact ⟨fun _ => ⟨i, List.mem_cons_self, hhit⟩, fun _ => trivial⟩
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte, bind]
      rw [ih hrest (fun j hj s => step j (List.mem_cons_of_mem i hj) s)
        (fun j hj s => hstep j (List.mem_cons_of_mem i hj) s)]
      constructor
      · rintro ⟨j, hj, hev⟩
        exact ⟨j, List.mem_cons_of_mem i hj, hev⟩
      · rintro ⟨j, hj, hev⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact absurd hev hhit
        · exact ⟨j, hj', hev⟩

private theorem finishTrain_putAny_step_iff (g : Game) (targetId : ObjectId) (evIdxBefore : Nat)
    (step : (j : Nat) → j ∈ [evIdxBefore : g.events.size] → (Option Bool × Unit) →
      Id (ForInStep (Option Bool × Unit)))
    (hstep : ∀ (j : Nat) (hj : j ∈ [evIdxBefore : g.events.size]) (s : Option Bool × Unit),
      step j hj s =
        if eventPutPlusOneOn targetId (g.events[j]'hj.upper) = true then
          ForInStep.done (some true, ())
        else
          ForInStep.yield (none, ())) :
    (match (forIn' (m := Id) [evIdxBefore : g.events.size] ((none : Option Bool), ()) step).run.1 with
    | some r => r
    | none => false) = true ↔
    ∃ (j : Nat) (hj : j < g.events.size),
      evIdxBefore ≤ j ∧ eventPutPlusOneOn targetId (g.events[j]'hj) = true := by
  have hsz : Std.Legacy.Range.size [evIdxBefore : g.events.size] = g.events.size - evIdxBefore := by
    simp [Std.Legacy.Range.size]
  have hl : ∀ j ∈ List.range' evIdxBefore (g.events.size - evIdxBefore) 1, j < g.events.size := by
    intro j hj
    rw [List.mem_range'_1] at hj
    omega
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  simp only [hsz]
  rw [forIn'_list_putPlusOne_iff g.events targetId _ hl _ (fun j hj s => hstep j _ s)]
  constructor
  · rintro ⟨j, hj, hev⟩
    have hj' := List.mem_range'_1.mp hj
    exact ⟨j, by omega, hj'.1, hev⟩
  · rintro ⟨j, hj, hge, hev⟩
    exact ⟨j, List.mem_range'_1.mpr ⟨hge, by omega⟩, hev⟩

private theorem finishTrain_putAny_of_eq_some_true {g : Game} {targetId : ObjectId}
    {evIdxBefore : Nat}
    {step : (j : Nat) → j ∈ [evIdxBefore : g.events.size] → (Option Bool × Unit) →
      Id (ForInStep (Option Bool × Unit))}
    (heq : (forIn' (m := Id) [evIdxBefore : g.events.size] ((none : Option Bool), ()) step).1 =
      some true)
    (hstep : ∀ (j : Nat) (hj : j ∈ [evIdxBefore : g.events.size]) (s : Option Bool × Unit),
      step j hj s =
        if eventPutPlusOneOn targetId (g.events[j]'hj.upper) = true then
          ForInStep.done (some true, ())
        else
          ForInStep.yield (none, ())) :
    ∃ (j : Nat) (hj : j < g.events.size),
      evIdxBefore ≤ j ∧ eventPutPlusOneOn targetId (g.events[j]'hj) = true :=
  (finishTrain_putAny_step_iff g targetId evIdxBefore step hstep).mp (by
    change (match (forIn' (m := Id) [evIdxBefore : g.events.size] ((none : Option Bool), ()) step).1 with
      | some r => r | none => false) = true
    rw [heq])

private theorem finishTrain_putAny_ne_of_exists {g : Game} {targetId : ObjectId}
    {evIdxBefore : Nat}
    {step : (j : Nat) → j ∈ [evIdxBefore : g.events.size] → (Option Bool × Unit) →
      Id (ForInStep (Option Bool × Unit))}
    {o : Option Bool}
    (heq : (forIn' (m := Id) [evIdxBefore : g.events.size] ((none : Option Bool), ()) step).1 = o)
    (hne : (match o with | some r => r | none => false) = false)
    (hstep : ∀ (j : Nat) (hj : j ∈ [evIdxBefore : g.events.size]) (s : Option Bool × Unit),
      step j hj s =
        if eventPutPlusOneOn targetId (g.events[j]'hj.upper) = true then
          ForInStep.done (some true, ())
        else
          ForInStep.yield (none, ()))
    (hex : ∃ (j : Nat) (hj : j < g.events.size),
      evIdxBefore ≤ j ∧ eventPutPlusOneOn targetId (g.events[j]'hj) = true) :
    False := by
  have ht := (finishTrain_putAny_step_iff g targetId evIdxBefore step hstep).mpr hex
  change (match (forIn' (m := Id) [evIdxBefore : g.events.size] ((none : Option Bool), ()) step).1 with
    | some r => r | none => false) = true at ht
  rw [heq] at ht
  cases o with
  | none => exact Bool.noConfusion ht
  | some b =>
    cases b with
    | false => exact Bool.noConfusion ht
    | true => exact Bool.noConfusion hne

/-- CR 702.149c: When no events were appended since `evIdxBefore` (`g.events.size ≤ evIdxBefore`),
`Game.finishTrain` emits zero events and returns `g` unchanged. -/
theorem finishTrain_noop_of_le_size (g : Game) (targetId : ObjectId) (fallbackCtrl : PlayerId)
    (evIdxBefore : Nat) (cause : EventCause)
    (hle : g.events.size ≤ evIdxBefore) :
    g.finishTrain targetId fallbackCtrl evIdxBefore cause = g := by
  unfold finishTrain
  dsimp only [Id.run, bind, pure]
  split
  · rename_i a heq
    cases a with
    | false => rfl
    | true =>
      rcases finishTrain_putAny_of_eq_some_true heq
        (fun j hj _ => putPlusOne_step_eq targetId (g.events[j]'hj.upper).change) with
        ⟨j, hj, hge, _⟩
      omega
  · rfl

/-- CR 702.149c: When no event in `g.events[evIdxBefore : g.events.size]` put one or more `+1/+1`
counters on `targetId` (e.g., counter placement was prevented by CR 101.2 `cantHaveCountersPutOn`,
replaced to `0` counters, replaced with a non-`+1/+1` counter kind, or placed on a different object),
`Game.finishTrain` emits zero `.trained` events and returns `g` unchanged. -/
theorem finishTrain_noop_of_no_putPlusOne (g : Game) (targetId : ObjectId)
    (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause)
    (hnone : ∀ (j : Nat) (hj : j < g.events.size), evIdxBefore ≤ j →
      eventPutPlusOneOn targetId (g.events[j]'hj) = false) :
    g.finishTrain targetId fallbackCtrl evIdxBefore cause = g := by
  unfold finishTrain
  dsimp only [Id.run, bind, pure]
  split
  · rename_i a heq
    cases a with
    | false => rfl
    | true =>
      rcases finishTrain_putAny_of_eq_some_true heq
        (fun j hj _ => putPlusOne_step_eq targetId (g.events[j]'hj.upper).change) with
        ⟨j, hj, hge, hev⟩
      rw [hnone j hj hge] at hev
      exact Bool.noConfusion hev
  · rfl

/-- CR 702.149c / CR 400.7: When `targetId` is no longer present in `g` (`g.findObject? targetId = none`),
`Game.finishTrain` emits zero `.trained` events and returns `g` unchanged. -/
theorem finishTrain_noop_of_findObject_none (g : Game) (targetId : ObjectId)
    (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause)
    (hnone : g.findObject? targetId = none) :
    g.finishTrain targetId fallbackCtrl evIdxBefore cause = g := by
  unfold finishTrain
  dsimp only
  split
  · rfl
  · simp [hnone]

/-- CR 702.149c / CR 110.1 / CR 702.26b: When `targetId` is no longer phased in on the battlefield
(`cur.isOnBattlefield = false`), `Game.finishTrain` emits zero `.trained` events and returns `g`
unchanged. -/
theorem finishTrain_noop_of_not_on_battlefield (g : Game) (targetId : ObjectId)
    (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause)
    (cur : GameObject)
    (hfind : g.findObject? targetId = some cur)
    (hnotBf : cur.isOnBattlefield = false) :
    g.finishTrain targetId fallbackCtrl evIdxBefore cause = g := by
  unfold finishTrain
  dsimp only
  split
  · rfl
  · simp [hfind, hnotBf]

/-- CR 702.149c: When at least one event in
`g.events[evIdxBefore : g.events.size]` put `n > 0` `+1/+1` counters onto `targetId` and `targetId`
is live and phased in on the battlefield (`g.findObject? targetId = some cur`,
`cur.isOnBattlefield = true`), `Game.finishTrain` records
`GameEvent.trained g.turnNumber (g.snapshot cur) ((g.controllerOf cur).getD fallbackCtrl) (cause := cause)`
and logs `s!"{g.name cur} trains"`. -/
theorem finishTrain_records_trained (g : Game) (targetId : ObjectId)
    (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause)
    (cur : GameObject) (j : Nat) (hj : j < g.events.size)
    (hge : evIdxBefore ≤ j)
    (hput : eventPutPlusOneOn targetId (g.events[j]'hj) = true)
    (hfind : g.findObject? targetId = some cur)
    (hbf : cur.isOnBattlefield = true) :
    g.finishTrain targetId fallbackCtrl evIdxBefore cause =
      let ctrl := (g.controllerOf cur).getD fallbackCtrl
      (g.record (GameEvent.trained g.turnNumber (g.snapshot cur) ctrl (cause := cause)))
        |>.logMsg s!"{g.name cur} trains" := by
  unfold finishTrain
  dsimp only [Id.run, bind, pure]
  split
  · rename_i a heq
    cases a with
    | false =>
      exact False.elim (finishTrain_putAny_ne_of_exists heq rfl
        (fun j hj _ => putPlusOne_step_eq targetId (g.events[j]'hj.upper).change)
        ⟨j, hj, hge, hput⟩)
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfind, hbf]
  · rename_i heq
    exact False.elim (finishTrain_putAny_ne_of_exists heq rfl
      (fun j hj _ => putPlusOne_step_eq targetId (g.events[j]'hj.upper).change)
      ⟨j, hj, hge, hput⟩)

/-- CR 101.2 / CR 702.149a,c: End-to-end prevented-training batch body contract — when
`g.cantHaveCountersPutOn src .plusOnePlusOne = true` (e.g., *Solemnity*), `g.sbaPaused = false`,
`g.pending` is not `.chooseReplacement`, and `g.findObject? src.id = some src`, executing the batch
body of `PermanentOp.train .this` starting from `evIdxBefore = g.events.size` leaves `g` completely
unchanged (places zero counters, chains no `WorkStep.finishTrain`, and emits zero `.trained` events). -/
theorem execPermanent_training_batch_cantHaveCountersPutOn (g : Game) (src : GameObject)
    (ctrl : PlayerId) (cause : EventCause)
    (hnotPaused : g.sbaPaused = false)
    (hnotRepl : (match g.pending with | .chooseReplacement .. => true | _ => false) = false)
    (hfind : g.findObject? src.id = some src)
    (hcant : g.cantHaveCountersPutOn src .plusOnePlusOne = true) :
    let g1 := g.addPlusOnePlusOneTo src 1 (byPlayer := some ctrl) (cause := some cause)
    (if g1.sbaPaused || (match g1.pending with | .chooseReplacement .. => true | _ => false) then
      g1.chainWork (.finishTrain src.id ctrl g.events.size cause)
    else
      g1.finishTrain src.id ctrl g.events.size cause) = g := by
  dsimp only
  rw [addPlusOnePlusOneTo_training_cantHaveCountersPutOn g src (some ctrl) (some cause)
    hnotPaused hfind hcant]
  simp only [hnotPaused, hnotRepl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  exact finishTrain_noop_of_le_size g src.id ctrl g.events.size cause (Nat.le_refl _)

/-- CR 702.149c: Resuming `WorkStep.finishTrain` on the trampoline dispatches directly to
`Game.finishTrain`. -/
theorem stepWorkStepWith_finishTrain_tr (g : Game) (drain : TrampolineDrain)
    (targetId : ObjectId) (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause) :
    g.stepWorkStepWith drain (.finishTrain targetId fallbackCtrl evIdxBefore cause) =
      g.finishTrain targetId fallbackCtrl evIdxBefore cause :=
  g.stepWorkStepWith_finishTrain drain targetId fallbackCtrl evIdxBefore cause

/-- CR 702.149c: `PermanentEvent.trained` is a pure trigger-witness event: reducing it via
`applyPermanentEvent` leaves the entire `Game` state untouched. -/
theorem applyPermanentEvent_trained_noop (g : Game) (obj : EventObject) (ctrl : PlayerId)
    (evIdx? : Option Nat) :
    applyPermanentEvent g (.trained obj ctrl) evIdx? = g := rfl

/-! ### 8. CR 702.149c / CR 603.2 / CR 603.2c–d / CR 603.10 / CR 702.26b — `"When This Creature Trains"` Watcher Triggers (`TriggerPattern.trains`) -/

/-- CR 702.149c / CR 603.2d / CR 603.10: `TriggerPattern.trains subj` is a non-look-back
(`usesLookBack = false`), non-attack (`isAttackTrigger = false`) trigger pattern with no outer
`when` conditions. -/
theorem trains_pattern_flags (subj : ObjectPred) :
    (TriggerPattern.trains subj).usesLookBack = false ∧
    (TriggerPattern.trains subj).isAttackTrigger = false ∧
    (TriggerPattern.trains subj).outerWhenConds = #[] ∧
    (TriggerPattern.trains subj).flattenDisjuncts = #[(.trains subj, #[])] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 702.149c / CR 603.2: `patternCouldMatchMask` for `TriggerPattern.trains subj` checks
`m.hasTrain`. -/
theorem patternCouldMatchMask_trains (m : BatchEventMask) (subj : ObjectPred) :
    patternCouldMatchMask m (.trains subj) = m.hasTrain := rfl

/-- CR 702.149c / CR 603.2: A batch containing only a non-training `+1/+1` counter placement
(`GameEvent.counters` without a `GameEvent.trained` event—e.g., from Mentor, Dethrone, or a spell)
fails `patternCouldMatchMask` for `TriggerPattern.trains subj`. -/
theorem patternCouldMatchMask_trains_countersOnly_false (turn : Nat) (byPlayer : Option PlayerId)
    (eo : EventObject) (kind : CounterKind) (n : Nat) (removed : Bool) (cause : EventCause)
    (hcl : Bool) (subj : ObjectPred) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[GameEvent.counters turn byPlayer eo kind n removed cause] hcl)
      (.trains subj) = false := by
  rw [patternCouldMatchMask_trains]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (batchEventMask_ofBatch_hasTrain_iff _ hcl).mp h with ⟨e, he, _, _, hch⟩
  simp at he
  subst he
  cases hch

/-- CR 702.149c / CR 603.2: A batch containing only `GameEvent.attackersDeclared` fails
`patternCouldMatchMask` for `TriggerPattern.trains subj`. -/
theorem patternCouldMatchMask_trains_attackersDeclared_false (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause) (hcl : Bool)
    (subj : ObjectPred) :
    patternCouldMatchMask
      (BatchEventMask.ofBatch #[GameEvent.attackersDeclared turn p decls cause] hcl)
      (.trains subj) = false := by
  rw [patternCouldMatchMask_trains]
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (batchEventMask_ofBatch_hasTrain_iff _ hcl).mp h with ⟨e, he, _, _, hch⟩
  simp at he
  subst he
  cases hch

private def trainsEventStep (post : Game) (src : GameObject) (srcCtrl : PlayerId)
    (subj : ObjectPred) (matchCtx? : Option TriggerMatchCtx)
    (batch : Array GameEvent) (hits : Array TriggerMatchPayload) (eIdx : Nat) :
    Array TriggerMatchPayload :=
  match batch[eIdx]? with
  | none => hits
  | some e =>
    match e.change with
    | .rules (.permanent (.trained obj ctrl)) =>
      if !obj.phasedOut then
        let tObj := findTriggerEventObj post obj
        if post.evalTriggerPred src srcCtrl tObj subj (matchCtx? := matchCtx?) then
          hits.push {
            eventIdx := eIdx
            cause := some tObj
            causeController := (post.controllerOf tObj).orElse (fun _ => some ctrl)
            groupPlayer? := (post.controllerOf tObj).orElse (fun _ => some ctrl)
            groupSourceId? := some tObj.id }
        else hits
      else hits
    | _ => hits

private theorem matchPermanentStatePattern_trains_eq_foldl
    (pre : GameSnapshot) (post board : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post batch board src srcCtrl ab
      (.trains subj) controlLostList countIntoLk matchCtx? =
      (List.range' 0 batch.size 1).foldl
        (trainsEventStep post src srcCtrl subj matchCtx? batch) #[] := by
  unfold matchPermanentStatePattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hrange0 : List.range' [0:batch.size].start [0:batch.size].size [0:batch.size].step =
      List.range' 0 batch.size 1 := by
    simp [Std.Legacy.Range.size]
  rw [hrange0]
  let step3 := fun (st : Array TriggerMatchPayload × Array ObjectId × Array ObjectId) (eIdx : Nat) =>
    (trainsEventStep post src srcCtrl subj matchCtx? batch st.1 eIdx, st.2)
  have hbind : ∀ {α β : Type} (m : Id α) (a : α) (k : α → Id β),
      m = pure a → (Bind.bind m k).run = (k a).run := fun _ _ _ hm => by
    rw [hm]; rfl
  refine (hbind _ ((List.range' 0 batch.size 1).foldl step3 (#[], #[], #[])) _ ?_).trans
    (foldl_fst_const_rest_tr _ #[] (#[], #[]) _)
  rw [← forIn_list_foldl_id_tr]
  congr 1
  funext eIdx st
  rcases st with ⟨hits, tapped, counterPut⟩
  dsimp only [step3, trainsEventStep]
  cases batch[eIdx]? with
  | none => rfl
  | some e =>
    dsimp only
    cases e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | permanent pe =>
        cases pe with
        | trained obj ctrl =>
          dsimp only
          split
          · split <;> rfl
          · rfl
        | _ => rfl
      | _ => rfl

/-- CR 702.149c / CR 603.2: On an empty batch, `matchPermanentStatePattern` and
`matchAtomicPattern` for `TriggerPattern.trains subj` return `#[]`. -/
theorem matchPermanentStatePattern_trains_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[] board src srcCtrl ab
      (.trains subj) controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_trains_eq_foldl]
  rfl

theorem matchAtomicPattern_trains_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post #[] board src srcCtrl ab
      (.trains subj) controlLostList matchCtx? = #[] := by
  unfold matchAtomicPattern
  dsimp only
  rw [matchPermanentStatePattern_trains_empty]
  cases ab.grouping <;> rfl

private theorem matchPermanentStatePattern_trains_singleton
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (e : GameEvent)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx) :
    matchPermanentStatePattern pre post #[e] board src srcCtrl ab
      (.trains subj) controlLostList countIntoLk matchCtx? =
      trainsEventStep post src srcCtrl subj matchCtx? #[e] #[] 0 := by
  rw [matchPermanentStatePattern_trains_eq_foldl]
  rfl

/-- CR 702.149c / CR 603.2: On a singleton batch recording a phased-in `GameEvent.trained obj ctrl`
event whose post-event object satisfies `subj`, `matchPermanentStatePattern` for `.trains subj`
yields exactly one trigger payload pointing to `tObj := findTriggerEventObj post obj`. -/
theorem matchPermanentStatePattern_trains_singleton_hit
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (obj : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hphased : obj.phasedOut = false)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post obj) subj
      (matchCtx? := matchCtx?) = true) :
    let tObj := findTriggerEventObj post obj
    matchPermanentStatePattern pre post
      #[GameEvent.trained turn obj ctrl cause]
      board src srcCtrl ab (.trains subj)
      controlLostList countIntoLk matchCtx? =
      #[{ eventIdx := 0
          cause := some tObj
          causeController := (post.controllerOf tObj).orElse (fun _ => some ctrl)
          groupPlayer? := (post.controllerOf tObj).orElse (fun _ => some ctrl)
          groupSourceId? := some tObj.id }] := by
  rw [matchPermanentStatePattern_trains_singleton]
  unfold trainsEventStep
  have h0 : (#[GameEvent.trained turn obj ctrl cause])[0]? =
      some (GameEvent.trained turn obj ctrl cause) := rfl
  rw [h0]
  dsimp only [GameEvent.trained, GameEvent.change]
  simp only [hphased, Bool.not_false, ↓reduceIte, hpred]
  rfl

/-- CR 702.149c / CR 603.2: For a `.perOccurrence` `"when this creature trains"` ability,
`matchAtomicPattern` on a phased-in `GameEvent.trained obj ctrl` matching `subj` yields that exact
singleton payload. -/
theorem matchAtomicPattern_trains_singleton_hit
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (obj : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hgrp : ab.grouping = .perOccurrence)
    (hphased : obj.phasedOut = false)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post obj) subj
      (matchCtx? := matchCtx?) = true) :
    let tObj := findTriggerEventObj post obj
    matchAtomicPattern pre post #[GameEvent.trained turn obj ctrl cause]
      board src srcCtrl ab (.trains subj) controlLostList matchCtx? =
      #[{ eventIdx := 0
          cause := some tObj
          causeController := (post.controllerOf tObj).orElse (fun _ => some ctrl)
          groupPlayer? := (post.controllerOf tObj).orElse (fun _ => some ctrl)
          groupSourceId? := some tObj.id }] := by
  unfold matchAtomicPattern
  dsimp only
  rw [hgrp, applyBatchGrouping_perOccurrence_tr _ _]
  exact matchPermanentStatePattern_trains_singleton_hit pre post board src srcCtrl ab subj
    turn obj ctrl cause controlLostList _ matchCtx? hphased hpred

/-- CR 702.149c / CR 603.2: When the subject predicate `subj` fails on the post-event trained
object, `matchPermanentStatePattern` for `.trains subj` returns `#[]`. -/
theorem matchPermanentStatePattern_trains_singleton_miss
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (obj : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hpred : post.evalTriggerPred src srcCtrl (findTriggerEventObj post obj) subj
      (matchCtx? := matchCtx?) = false) :
    matchPermanentStatePattern pre post #[GameEvent.trained turn obj ctrl cause]
      board src srcCtrl ab (.trains subj) controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_trains_singleton]
  unfold trainsEventStep
  have h0 : (#[GameEvent.trained turn obj ctrl cause])[0]? =
      some (GameEvent.trained turn obj ctrl cause) := rfl
  rw [h0]
  dsimp only [GameEvent.trained, GameEvent.change]
  cases hph : obj.phasedOut with
  | true => rfl
  | false => simp only [Bool.not_false, ↓reduceIte, hpred, Bool.false_eq_true]

/-- CR 702.149c / CR 702.26b / CR 603.2: A phased-out trained snapshot (`obj.phasedOut = true`)
never matches `TriggerPattern.trains subj`. -/
theorem matchPermanentStatePattern_trains_phasedOut_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred)
    (turn : Nat) (obj : EventObject) (ctrl : PlayerId) (cause : EventCause)
    (controlLostList : Array (GameObject × PlayerId))
    (countIntoLk : Bool) (matchCtx? : Option TriggerMatchCtx)
    (hphased : obj.phasedOut = true) :
    matchPermanentStatePattern pre post #[GameEvent.trained turn obj ctrl cause]
      board src srcCtrl ab (.trains subj) controlLostList countIntoLk matchCtx? = #[] := by
  rw [matchPermanentStatePattern_trains_singleton]
  unfold trainsEventStep
  have h0 : (#[GameEvent.trained turn obj ctrl cause])[0]? =
      some (GameEvent.trained turn obj ctrl cause) := rfl
  rw [h0]
  dsimp only [GameEvent.trained, GameEvent.change]
  simp [hphased]

/-- CR 702.149c / CR 603.2: Non-`.trained` events (including bare `GameEvent.counters` from
non-training counter placement) never match `TriggerPattern.trains subj`. -/
theorem matchAtomicPattern_trains_nonTrained_empty
    (pre : GameSnapshot) (post board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (ab : TriggeredAbility) (subj : ObjectPred) (e : GameEvent)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx)
    (hnotTr : ∀ obj ctrl, e.change ≠ .rules (.permanent (.trained obj ctrl))) :
    matchAtomicPattern pre post #[e] board src srcCtrl ab
      (.trains subj) controlLostList matchCtx? = #[] := by
  have hraw :
      matchPermanentStatePattern pre post #[e] board src srcCtrl ab
        (.trains subj) controlLostList (triggerUsesEventAmount ab) matchCtx? = #[] := by
    rw [matchPermanentStatePattern_trains_singleton]
    unfold trainsEventStep
    have h0 : (#[e] : Array GameEvent)[0]? = some e := rfl
    rw [h0]
    dsimp only
    cases hch : e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | permanent pe =>
        cases pe with
        | trained obj ctrl => exact absurd hch (hnotTr obj ctrl)
        | _ => rfl
      | _ => rfl
  unfold matchAtomicPattern
  dsimp only
  rw [hraw]
  cases ab.grouping <;> rfl

/-- CR 603.2d / CR 702.149c: An attack-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
contributes `0` extra copies when the triggering event is `GameEvent.trained` (so attack-trigger
doublers double Training itself without attack-doubling `"when this creature trains"` triggers). -/
theorem extraTriggerCopies_trains_attackDoubler_zero (g : Game) (controller : PlayerId)
    (source doubler : GameObject) (turn : Nat) (obj : EventObject) (ctrl : PlayerId)
    (cause : EventCause) (subj : ObjectPred)
    (sc : ObjectFilter) (extra : Nat) (pred : ObjectPred)
    (minCount : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra
          (some (.attackedWith pred minCount false)) incEmb))])
    (hnoEff : ∀ q ∈ g.activeEffects, ∀ oid ex d, q.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.extraTriggerCopies controller source
      (causeEv? := some (GameEvent.trained turn obj ctrl cause))
      (matchedPat? := some (.trains subj)) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.trained turn obj ctrl cause)) (some (.trains subj))
    sc extra (some (.attackedWith pred minCount false)) incEmb hsrcBf hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_trained g doubler controller pred minCount
      false turn obj ctrl cause (some (.trains subj)))
    hnoEff

/-! ### 9. CR 702.149a–b / CR 122.1a / CR 514.2 / CR 613.4c–d / CR 704.5q — Counter Reducers, Multi-Instance Accumulation, Layer 7c–7d P/T, Cleanup Persistence & Annihilation -/

private theorem setCounterEventIdx_status_tr (o : GameObject) (k : CounterKind) (idx : Nat) :
    (o.setCounterEventIdx k idx).status = o.status := by
  unfold GameObject.setCounterEventIdx
  split <;> rfl

private theorem eraseCounterEventIdx_status_tr (o : GameObject) (k : CounterKind) :
    (o.eraseCounterEventIdx k).status = o.status := by
  unfold GameObject.eraseCounterEventIdx
  split <;> rfl

private theorem findEventObjectIdx?_lt_tr (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : findEventObjectIdx? g id? = some i) : i < g.objects.size :=
  g.option_bind_findObjectIdx?_lt id? i h

private theorem findEventObjectIdx?_setObjectAt_same_id_tr (g : Game) (i : Nat)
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

/-- CR 122.1 / CR 702.149a: Applying `applyPermanentCounterEvent` for
`(.object eo, .plusOnePlusOne, .put n)` when `findEventObjectIdx? g eo.id = some i` increases
`status.plusOnePlusOne` at index `i` by exact `n`, preserves every other counter kind `k ≠ .plusOnePlusOne`
on that permanent, preserves `objects.size`, `players`, `activeEffects`, and leaves every other
object `j ≠ i` completely unchanged. -/
theorem applyPermanentCounterEvent_put_plusOnePlusOne_tr (g : Game) (eo : EventObject)
    (n : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    g'.players = g.players ∧
    g'.activeEffects = g.activeEffects ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + n ∧
      (∀ k : CounterKind, k ≠ .plusOnePlusOne →
        (g'.objects[i]'hi').status.counterCount k = (g.objects[i]'hi).status.counterCount k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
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
          simp [setCounterEventIdx_status_tr, Status.plusOnePlusOne, Status.applyCounterDelta, CounterBag.add_count]
    · intro k hk
      simp only [Game.setObjectAt, Array.getElem_set_self]
      cases evIdx? with
      | none =>
        simp [Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
      | some idx =>
        dsimp only
        split <;>
          simp [setCounterEventIdx_status_tr, Status.counterCount, Status.applyCounterDelta, CounterBag.add_count, hk]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 702.149b: Folding a list of resolved Training `+1/+1` counter placements `ns : List Nat`
onto permanent `eo` at index `i` (such as `List.replicate k 1` for `k` cumulative Training
instances, or replacement-scaled amounts) adds exact `ns.sum` `+1/+1` counters onto
`(g.objects[i]).status.plusOnePlusOne`. -/
theorem foldl_applyPermanentCounterEvent_training_multi (g : Game) (eo : EventObject)
    (ns : List Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := ns.foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put n) none) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + ns.sum := by
  induction ns generalizing g with
  | nil =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
    exact ⟨hfind, hi, by simp⟩
  | cons n rest ih =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
    let g1 := applyPermanentCounterEvent g (.object eo) .plusOnePlusOne (.put n) none
    have hstep := applyPermanentCounterEvent_put_plusOnePlusOne_tr g eo n none i hfind
    rcases hstep with ⟨hsz1, _, _, hi1, hplus1, _, _⟩
    have hfind1 : findEventObjectIdx? g1 eo.id = some i := by
      dsimp only [g1]
      unfold applyPermanentCounterEvent
      dsimp only
      split
      next i' h' =>
        have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
        subst heq
        rw [findEventObjectIdx?_setObjectAt_same_id_tr]
        exact hfind
      next h' => exact absurd (h'.symm.trans hfind) (by simp)
    have hrec := ih g1 hfind1
    rcases hrec with ⟨hfind2, hi2, hplus2⟩
    refine ⟨hfind2, hi2, ?_⟩
    simp only [List.foldl_cons, List.sum_cons]
    change ((rest.foldl (fun acc m =>
        applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put m) none) g1).objects[i]'hi2).status.plusOnePlusOne =
      (g.objects[i]'hi).status.plusOnePlusOne + (n + rest.sum)
    rw [hplus2, hplus1, Nat.add_assoc]

/-- CR 702.149b: Resolving `k` cumulative Training triggers (`put 1` repeated `k` times) adds
exact `k` `+1/+1` counters to the attacking creature. -/
theorem foldl_applyPermanentCounterEvent_training_replicate (g : Game) (eo : EventObject)
    (k i : Nat) (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := (List.replicate k 1).foldl (fun acc n =>
      applyPermanentCounterEvent acc (.object eo) .plusOnePlusOne (.put n) none) g
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.plusOnePlusOne = (g.objects[i]'hi).status.plusOnePlusOne + k := by
  have h := foldl_applyPermanentCounterEvent_training_multi g eo (List.replicate k 1) i hfind
  rcases h with ⟨_, hi', hplus⟩
  have hsum : (List.replicate k 1).sum = k := by
    induction k with
    | zero => rfl
    | succ m _ => simp [List.replicate_succ, Nat.add_comm]
  rw [hsum] at hplus
  exact ⟨hi', hplus⟩

/-- CR 702.149a–b / CR 122.1a / CR 613.4c–d: Each `+1/+1` counter placed by Training contributes
`+1/+1` in Layer 7c BEFORE any Layer 7d P/T-switching effect (`snapshotPT`, `power`, `toughness`). -/
theorem snapshotPT_training_layer7c_7d (g : Game) (o : GameObject)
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

/-- CR 514.2 / CR 702.149a: Expiring continuous effects at cleanup
(`applyContinuousEffectEvent (.expired eid)`) does not touch `g.objects`, so `+1/+1` counters
placed by Training persist across turns. -/
theorem applyContinuousEffectEvent_expired_preserves_plusOnePlusOne_tr (g : Game) (eid : EffectId) :
    (g.applyContinuousEffectEvent (.expired eid)).objects = g.objects := by
  unfold applyContinuousEffectEvent
  dsimp only
  split <;> rfl

/-- CR 514.2 / CR 702.149a: Clearing saddled designations during cleanup
(`applyPermanentEvent (.designation eo .saddled false)`) preserves `status.plusOnePlusOne` on
every object in `g.objects`. -/
theorem applyPermanentEvent_clearSaddled_preserves_plusOnePlusOne_tr (g : Game)
    (eo : EventObject) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.designation eo .saddled false) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  unfold applyPermanentEvent applyPermanentDesignationEvent
  dsimp only
  split
  next i h =>
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i h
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

private def clearRegenStepTr (acc : Game) (id : ObjectId) : Game :=
  match h : acc.findObjectIdx? id with
  | some i =>
    have hi : i < acc.objects.size := acc.findObjectIdx?_lt id i h
    let o := acc.objects[i]
    acc.setObjectAt i { o with status := { o.status with regenerationShields := 0 } } hi rfl rfl
  | none => acc

private theorem clearRegenStepTr_preserves_plusOnePlusOne (acc : Game) (id : ObjectId)
    (j : Nat) (hj : j < acc.objects.size) :
    ∃ hj' : j < (clearRegenStepTr acc id).objects.size,
      ((clearRegenStepTr acc id).objects[j]'hj').status.plusOnePlusOne =
        (acc.objects[j]'hj).status.plusOnePlusOne := by
  unfold clearRegenStepTr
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

/-- CR 514.2 / CR 702.149a: Clearing unused regeneration shields during cleanup
(`applyPermanentEvent (.regenerationShieldsCleared ids)`) preserves `status.plusOnePlusOne` on
every object in `g.objects`. -/
theorem applyPermanentEvent_clearRegen_preserves_plusOnePlusOne_tr (g : Game)
    (ids : Array ObjectId) (evIdx? : Option Nat) (j : Nat) (hj : j < g.objects.size) :
    let g' := applyPermanentEvent g (.regenerationShieldsCleared ids) evIdx?
    ∃ hj' : j < g'.objects.size,
      (g'.objects[j]'hj').status.plusOnePlusOne = (g.objects[j]'hj).status.plusOnePlusOne := by
  have heq : applyPermanentEvent g (.regenerationShieldsCleared ids) evIdx? =
      ids.toList.foldl clearRegenStepTr g := by
    unfold applyPermanentEvent applyPermanentFaceExertEvent applyPermanentExertRegenEvent
    dsimp only
    rw [← Array.foldl_toList]
    rfl
  dsimp only
  rw [heq]
  suffices ∀ (xs : List ObjectId) (acc : Game) (hjAcc : j < acc.objects.size),
      ∃ hjRes : j < (xs.foldl clearRegenStepTr acc).objects.size,
        ((xs.foldl clearRegenStepTr acc).objects[j]'hjRes).status.plusOnePlusOne =
          (acc.objects[j]'hjAcc).status.plusOnePlusOne from
    this ids.toList g hj
  intro xs
  induction xs with
  | nil => intro acc hjAcc; exact ⟨hjAcc, rfl⟩
  | cons id rest ih =>
    intro acc hjAcc
    simp only [List.foldl_cons]
    rcases clearRegenStepTr_preserves_plusOnePlusOne acc id j hjAcc with ⟨hj1, hsame⟩
    rcases ih (clearRegenStepTr acc id) hj1 with ⟨hjRes, hres⟩
    exact ⟨hjRes, hres.trans hsame⟩

/-- CR 704.5q / CR 122.1a / CR 702.149a: Pairwise CR 704.5q annihilation removes
`k = Nat.min s.plusOnePlusOne s.minusOneMinusOne` of both `.plusOnePlusOne` and `.minusOneMinusOne`
counters from `s`, leaving at least one count at `0`, preserving the exact net Layer 7c P/T offset
`(plus' : Int) - (minus' : Int) = (plus : Int) - (minus : Int)`, and preserving every other counter
kind untouched. -/
theorem status_counterAnnihilation_704_5q_tr (s : Status) :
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

private theorem applyPermanentCounterEvent_removed_step_tr (g : Game) (eo : EventObject)
    (kind : CounterKind) (k : Nat) (evIdx? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    let g' := applyPermanentCounterEvent g (.object eo) kind (.removed k) evIdx?
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
    g'.objects.size = g.objects.size ∧
    findEventObjectIdx? g' eo.id = some i ∧
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status = (g.objects[i]'hi).status.applyCounterDelta kind (.removed k) ∧
      (∀ (j : Nat) (hj : j < g.objects.size) (hj' : j < g'.objects.size),
        j ≠ i → g'.objects[j]'hj' = g.objects[j]'hj) := by
  have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
  dsimp only
  unfold applyPermanentCounterEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    dsimp only
    refine ⟨by simp [Game.setObjectAt], ?_, by simp [Game.setObjectAt, hi], ?_, ?_⟩
    · rw [findEventObjectIdx?_setObjectAt_same_id_tr]; exact hfind
    · simp only [Game.setObjectAt, Array.getElem_set_self]
      split <;> simp [eraseCounterEventIdx_status_tr]
    · intro j hj hj' hne
      simp only [Game.setObjectAt]
      exact Array.getElem_set_ne hi hj (Ne.symm hne)
  next h' => exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 704.5q / CR 122.1a / CR 702.149a: Applying the paired CR 704.5q counter-annihilation
permanent reducer events emitted by `StateBasedActions.finishSbaSweep` /
`Game.recordRemoveCountersMulti`—first `(.plusOnePlusOne, .removed k)` and then
`(.minusOneMinusOne, .removed k)` with `k = Nat.min s.plusOnePlusOne s.minusOneMinusOne`—onto
object `eo` at index `i` leaves at least one of `.plusOnePlusOne` / `.minusOneMinusOne` at `0`,
preserves the net Layer 7c offset `(plus' : Int) - (minus' : Int)`, preserves every other counter
kind on `eo`, and leaves every other object untouched. -/
theorem applyPermanentCounterEvent_annihilate_704_5q_tr (g : Game) (eo : EventObject)
    (evIdx1? evIdx2? : Option Nat) (i : Nat)
    (hfind : findEventObjectIdx? g eo.id = some i) :
    have hi : i < g.objects.size := findEventObjectIdx?_lt_tr g eo.id i hfind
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
  rcases applyPermanentCounterEvent_removed_step_tr g eo .plusOnePlusOne k evIdx1? i hfind with
    ⟨hsz1, hfind1, hi1, hst1, hother1⟩
  rcases applyPermanentCounterEvent_removed_step_tr g1 eo .minusOneMinusOne k evIdx2? i hfind1 with
    ⟨hsz2, _, hi2, hst2, hother2⟩
  have hstComb : (g2.objects[i]'hi2).status =
      (o.status.applyCounterDelta .plusOnePlusOne (.removed k)).applyCounterDelta
        .minusOneMinusOne (.removed k) := by
    rw [hst2, hst1]
  rcases status_counterAnnihilation_704_5q_tr o.status with ⟨hpl, hmn, hzero, hnet, hck⟩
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
