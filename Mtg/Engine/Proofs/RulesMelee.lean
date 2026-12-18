import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesMeleeLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.121 Melee Trigger-Matching, Attacked-Opponent Bonus, Resolution, Lock-In, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesMelee`)

Re-exports `Mtg.Engine.Proofs.RulesMeleeLayer6` (CR 702.121a AST / `MechanicKeyword.melee` &
`SimpleKeyword.mechanic .melee` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `meleeTrigger` / Layer-3 text-change invariance, CR 702.121b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `meleeCount`,
CR 122.1b absence of melee keyword counters, and CR 613.1f Layer-6 / LKI / face-down /
snapshot consistency) and proves the full CR 702.121a–b runtime trigger, combat, resolution-time
distinct attacked-opponent bonus evaluation, CR 611.2c lock-in, Layer 7c–7d P/T, and cleanup
semantics (`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`, `Game/Turns.lean`,
`Game/State/ZoneReducers.lean`, `Game/Layers/LkiHelpers.lean`, `Game/Layers/EvalExprCore.lean`,
`Game/Interpreter/InstallEffect.lean`, `Game/Pumps.lean`, `Game/Layers/Layer7.lean`,
`Game/Layers/Layer13.lean`, `Game/Event/Specs.lean`):

- **CR 702.121a / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h /
  CR 509.3d / CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening, `BatchEventMask`, and
  `"attacks"` pattern matching)**:
  - `meleeTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), attack-trigger (`isAttackTrigger = true`,
    CR 508.3a / 603.2d) atomic pattern `.attacks (.sameAs .this)`, with
    `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a / 508.4:
    creatures put onto the battlefield attacking without being declared as attackers never trigger
    Melee), `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers`
    (CR 509.3d), `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4) never pass
    the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`),
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `.attacks (.sameAs .this)`:
    - Fires once on `attackersDeclared` whenever `src` is declared as an attacker—across arbitrary
      `AttackTarget` values (player, planeswalker, or battle per CR 506.3 / 508.1m / 508.3a /
      702.121a), whether attacking alone or alongside any number of other declared attackers.
    - Returns `#[]` when `src.id` is not among the declared attackers, on `becameAttacking`
      (CR 508.3a / 508.4), and on every non-`attackersDeclared` event.
    - Across any batch, hit count equals the exact number of matching declarations across all
      `attackersDeclared` events in `batch`.
- **CR 702.121a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, trigger
  doubling, departed-player filtering & combat reducers)**:
  - `meleeTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`, CR 508.3a / 603.2d)
    add `≥ extra` copies when a declared attacker matches; damage-only doublers (`.dealtDamage ..`)
    contribute `0` extra copies; event-agnostic permanent doublers (`evPat? = none`) and active
    `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents (and every member satisfies
    `isOnBattlefield = true`), and `applyCombatEvent` reducers for `.attackersDeclared`
    (CR 508.1m), `.becameAttacking` (CR 508.4), and `.removedFromCombat` (CR 506.4).
- **CR 702.121a / CR 102.2–3 / CR 109.5 / CR 506.4 / CR 508.1b / CR 508.3a / CR 508.4 /
  CR 800.4i (Resolution-time distinct attacked-opponent counting in `opponentsAttackedThisCombat`
  and `EvalExpr.evalValue`)**:
  - `collectDeclaredAttackedOpponents` preserves `Nodup` and has exact membership iff: `d` is
    already in `seen`, or `d ≠ p`, `g.areTeammates p d = false`, and some `(eo, .player d)` appears
    in `decls`—excluding planeswalkers and battles (CR 702.121a / 508.1b), self (CR 102.2), and
    teammates (CR 102.3), while deduplicating multiple creatures attacking the same opponent
    (yielding `1` for any non-empty group attacking a single opponent, `2` for two distinct
    opponents, and `ds.size` for any `Nodup` array of distinct non-self non-teammate opponents).
  - `opponentsAttackedThisCombat` returns `0` on empty events or immediately after any combat-scan
    boundary (prior-turn event, `.phaseBegan .combat`, `.phaseEnded .combat`,
    `.stepBegan .beginningOfCombat _`, or `.turnBegan _ _`), isolating the current combat phase
    from prior turns, prior combat phases in the same turn, and post-combat states.
  - Appending any non-boundary non-`attackersDeclared p _` events—including `becameAttacking`
    (CR 508.3a / 508.4), `removedFromCombat` (CR 506.4), `moved` (attackers leaving the
    battlefield), `leftGame` / `lost` (attacked opponents leaving the game per CR 702.121a /
    800.4i), and another player's `attackersDeclared q _` (`q ≠ p`, CR 109.5)—leaves
    `opponentsAttackedThisCombat` identically unchanged.
  - `EvalExpr.evalValueWith ops g env KeywordAbility.meleeBonusExpr` evaluates unconditionally to
    `if g.stillInGame env.controller then Int.ofNat (g.opponentsAttackedThisCombat env.controller) else 0`
    (when `env.lookBackState? = none`), independently of `ops`, and is always non-negative (`≥ 0`).
- **CR 702.121a–b / CR 113.7a / CR 400.7 / CR 506.4 / CR 514.2 / CR 611.2a,c /
  CR 613.4c–d / CR 700.7 / CR 702.26b (Resolution `execInstallEffect`, CR 611.2c lock-in,
  Layer 7c–7d & cleanup expiry)**:
  - Exact `execInstallEffect` reduction on `meleeTrigger.effect.body`: when `src` is live and
    phased in on the battlefield (`src.isOnBattlefield = true`), evaluates `meleeBonusExpr` once on
    resolution inside a single batch and installs `ContinuousEffectSpec.pump cur.id val val`
    (`val = Int.ofNat (g'.opponentsAttackedThisCombat ctx.controller)` when `ctx.controller` is
    still in the game) with `succeeded = true`—without re-checking Melee, abilities, creature type,
    or attacking status (CR 113.7a / 506.4 / 700.7); when `src` has departed (CR 400.7) or
    phased out (CR 702.26b), installs NO continuous effect and logs
    `"The source is no longer in play"`.
  - Explicit **CR 611.2c lock-in invariance** (`pumpOf_melee_locked_in_combat_invariance`): once
    installed in `activeEffects`, subsequent changes to combat state, attackers, opponents, or
    events preserving `activeEffects` NEVER alter `g.pumpOf o`.
  - Exact Layer 7c `Game.pumpOf` theorems: `(Int.ofNat k, Int.ofNat k)` on `o.id = oid`,
    `(0, 0)` on `o'.id ≠ oid`, `(0, 0)` when `k = 0` (planeswalker/battle-only attack), additive
    multi-instance accumulation `(Int.ofNat sum, Int.ofNat sum)` across multiple resolved Melee
    triggers (CR 702.121b), and incremental additivity onto existing object-locked until-EOT P/T or
    switch effects.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `power` / `toughness` theorems (Layer 7c Melee
    `+k/+k` applied BEFORE Layer 7d P/T switch per CR 613.4c–d).
  - CR 514.2 cleanup expiry (`endsAtCleanup`, `effectEndsAtCleanup`, `effectObject?`,
    `cleanupExpirePreds_meleePump`, and
    `applyContinuousEffectEvent_expired_meleePump_restores`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdMl : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdMl : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdMl : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private theorem forIn_list_foldl_id_ml {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_ml {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_ml arr.toList init f

namespace Game

/-! ### 5. CR 702.121a / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 509.1g–h / CR 509.3d / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `"Attacks"` Pattern Matching -/

/-- CR 702.121a / CR 603.2: `meleeTrigger.pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(.attacks (.sameAs .this), #[])`. -/
theorem meleeTrigger_flattenDisjuncts :
    KeywordAbility.meleeTrigger.pattern.flattenDisjuncts =
      #[(.attacks (.sameAs .this), #[])] := rfl

/-- CR 702.121a / CR 603.2: `meleeTrigger.pattern.flattenOr` yields the singleton
`#[.attacks (.sameAs .this)]`. -/
theorem meleeTrigger_flattenOr :
    KeywordAbility.meleeTrigger.pattern.flattenOr =
      #[.attacks (.sameAs .this)] := rfl

/-- CR 702.121a / CR 508.3a / CR 603.2 / CR 603.10: `.attacks (.sameAs .this)` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem melee_pattern_flags :
    (TriggerPattern.attacks (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.attacks (.sameAs .this)).isAttackTrigger = true ∧
    (TriggerPattern.attacks (.sameAs .this)).outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

private theorem foldArrayAttach_eq_init_ml {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

/-- CR 702.121a: `meleeTrigger` does not reference `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_melee :
    triggerUsesEventAmount KeywordAbility.meleeTrigger = false := by
  unfold triggerUsesEventAmount KeywordAbility.meleeTrigger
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
  change f.foldEffect false
    { body := .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)) } = false
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_ml ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_ml ef TargetSpec.none.crossSlotConstraints false _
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
  have hval : ef.foldValueExpr false KeywordAbility.meleeBonusExpr = false := by
    unfold KeywordAbility.meleeBonusExpr
    rw [ExprFold.foldValueExpr.eq_def]
    dsimp only [ef, id]
    rw [ExprFold.foldPlayerExpr.eq_def]
    rfl
  have hmod : f.foldContinuousModification false
      (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr) = false := by
    rw [AstFold.foldContinuousModification.eq_def]
    dsimp only [AstFold.foldContinuousModificationLeaf, f]
    change (if ef.foldValueExpr false KeywordAbility.meleeBonusExpr = true then
      ef.foldValueExpr false KeywordAbility.meleeBonusExpr
      else ef.foldValueExpr (ef.foldValueExpr false KeywordAbility.meleeBonusExpr)
        KeywordAbility.meleeBonusExpr) = false
    rw [hval]
    simpa using hval
  have hthis : ef.foldObjectExpr false .this = false := by
    rw [ExprFold.foldObjectExpr.eq_def]; rfl
  have hinstr : f.foldInstruction false
      (.installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr))) = false := by
    rw [AstFold.foldInstruction.eq_def]
    change f.foldInstallEffectOp false
      (.applyContinuous .untilEndOfTurn .this
        (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)) = false
    rw [AstFold.foldInstallEffectOp.eq_def]
    have hdur : ef.foldDurationExpr false .untilEndOfTurn = false := by
      rw [ExprFold.foldDurationExpr.eq_def]
    change (let acc := ef.foldDurationExpr false .untilEndOfTurn
      let acc := if acc = true then acc else ef.foldObjectExpr acc .this
      if acc = true then acc
      else f.foldContinuousModification acc
        (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)) = false
    dsimp only
    rw [hdur]
    simp only [Bool.false_eq_true, ↓reduceIte, hthis, hmod]
  rw [AstFold.foldEffect.eq_def]
  change (let acc := f.foldTargetSpec false TargetSpec.none
    if acc = true then acc
    else f.foldInstruction acc
      (.installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)))) = false
  dsimp only
  rw [hts]
  simpa using hinstr

/-- CR 702.121a / CR 508.1m: `patternCouldMatchMask` for `.attacks (.sameAs .this)` checks
`m.hasAttack`. -/
theorem patternCouldMatchMask_melee (m : BatchEventMask) :
    patternCouldMatchMask m (.attacks (.sameAs .this)) = m.hasAttack := rfl

/-- CR 702.121a / CR 508.1m: A singleton `GameEvent.attackersDeclared` batch sets `hasAttack = true`
and passes `patternCouldMatchMask` for Melee. -/
theorem batchEventMask_ofBatch_attackersDeclared_ml (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.attackersDeclared turn p decls cause] hcl
    m.hasAttack = true ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = true :=
  ⟨rfl, rfl⟩

/-- CR 508.3a / CR 508.4 / CR 702.121a: A singleton `GameEvent.becameAttacking` batch (entering
the battlefield attacking without being declared as an attacker) leaves `hasAttack = false` and
never passes `patternCouldMatchMask` for Melee. -/
theorem batchEventMask_ofBatch_becameAttacking_no_melee (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.121a: A singleton `GameEvent.blockersDeclared` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Melee. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_melee (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.121a: A singleton `GameEvent.becameBlocked` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Melee. -/
theorem batchEventMask_ofBatch_becameBlocked_no_melee (turn : Nat) (eo : EventObject)
    (blks : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 508.3a / CR 509.3d / CR 702.121a: A singleton `addedBlockers` batch leaves `hasAttack = false` and never
passes `patternCouldMatchMask` for Melee. -/
theorem batchEventMask_ofBatch_addedBlockers_no_melee (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.121a: A singleton `GameEvent.remainedUnblocked` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Melee. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_melee (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.121a: A singleton `GameEvent.removedFromCombat` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Melee. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_melee (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.removedFromCombat turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 702.121a / CR 508.1m / CR 508.3a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasAttack = true` if and only if `batch` contains at least one
`.rules (.combat (.attackersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasAttack_iff_ml (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) :=
  TriggerCombatShared.batchEventMask_ofBatch_hasAttack_iff batch hcl

private theorem array_singleton_contains_objId_ml (a b : ObjectId) :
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

/-- CR 702.121a: Evaluating `ObjectPred.sameAs .this` in `evalTriggerPred` reduces directly to
`src.id == target.id` (for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_melee_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ml src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_ml src.id target.id

/-- CR 603.2c / CR 702.121a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_ml (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.121a: `matchAtomicPattern` for `meleeTrigger` reduces directly to `matchCombatPattern`
on `.attacks (.sameAs .this)` with `grouping = .perOccurrence` and `countIntoLk = false`. -/
theorem matchAtomicPattern_melee_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.meleeTrigger
        (.attacks (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [triggerUsesEventAmount_melee]
  rfl

/-- Per-event matching payloads produced by `matchCombatPattern` for Melee's
`.attacks (.sameAs .this)` pattern at event index `eIdx`. -/
private def meleeAttackHitsAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
    Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.attackersDeclared _ decls)) =>
    let matched : Array (GameObject × AttackTarget) :=
      decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, tgt) else none
    matched.map fun (aObj, tgt) =>
      let lkp := if aObj.id == src.id then some (post.snapshotPower aObj) else none
      let lkt := if aObj.id == src.id then some (post.snapshotToughness aObj) else none
      let defP? := match tgt with | .player d => some d | _ => none
      { eventIdx := eIdx, cause := some aObj, causeController := defP?,
        lastKnownPower := lkp, lastKnownToughness := lkt,
        groupSourceId? := some aObj.id }
  | _ => #[]

private theorem foldl_push_eq_append_map_ml {α β : Type} (xs : Array α) (init : Array β)
    (f : α → β) :
    xs.foldl (fun acc x => acc.push (f x)) init = init ++ xs.map f := by
  rw [← Array.foldl_toList]
  apply Array.ext'
  rw [Array.toList_append, Array.toList_map]
  suffices ∀ (ls : List α) (acc : Array β),
      (ls.foldl (fun a x => a.push (f x)) acc).toList = acc.toList ++ ls.map f from
    this xs.toList init
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons a rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons]
    rw [ih (acc.push (f a)), Array.toList_push, List.append_assoc, List.singleton_append]

private theorem matchCombatPattern_melee_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ meleeAttackHitsAt post src i e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_ml (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ meleeAttackHitsAt post src i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [meleeAttackHitsAt]
      cases hch : e.change with
      | engine _ => simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | attackersDeclared p decls =>
            dsimp only
            have hpred : ∀ (eo : EventObject),
                post.evalTriggerPred src srcCtrl
                  ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo))
                  (.sameAs .this) none matchCtx? =
                (src.id == ((eo.id.bind post.findLiveSourceObject?).getD
                  (damageSourceObjectFromLki eo)).id) := fun eo =>
              evalTriggerPred_melee_sameAs_this post src _ srcCtrl none matchCtx?
            have hg1 :
                (BatchGrouping.perOccurrence == BatchGrouping.perPlayerInBatch ||
                  decide (1 ≥ 2) && false) = false := rfl
            have hg2 : (BatchGrouping.perOccurrence == BatchGrouping.oncePerBatch) = false := rfl
            simp only [Bool.not_false, Bool.true_or, Bool.and_true, ↓reduceIte, hpred, hg1, hg2,
              Bool.false_eq_true]
            let m : Array (GameObject × AttackTarget) :=
              decls.filterMap fun (eo, tgt) =>
                let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                if (src.id == aObj.id) = true then some (aObj, tgt) else none
            change (if (!m.isEmpty) = true then
              if (decide (m.size ≥ 1)) = true then
                ForInStep.yield
                  ((forIn m hits fun (aObj, tgt) h =>
                    pure (ForInStep.yield (h.push {
                      eventIdx := eIdx, cause := some aObj,
                      causeController := match tgt with | .player d => some d | _ => none,
                      lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                      lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                      groupSourceId? := some aObj.id })) : Id (Array TriggerMatchPayload)).run)
              else ForInStep.yield hits
            else ForInStep.yield hits) = ForInStep.yield (hits ++ m.map _)
            cases hemp : m.isEmpty with
            | true =>
              have hnil : m = #[] := Array.isEmpty_iff.mp hemp
              simp [hnil]
            | false =>
              have hge1 : m.size ≥ 1 := by
                cases hsz : m.size with
                | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) (by simp [hemp])
                | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
              simp only [Bool.not_false, ↓reduceIte, hge1, decide_true]
              congr 1
              have hinner := forIn_array_foldl_id_ml m hits (fun h (aObj, tgt) =>
                h.push {
                  eventIdx := eIdx, cause := some aObj,
                  causeController := match tgt with | .player d => some d | _ => none,
                  lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                  lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                  groupSourceId? := some aObj.id })
              dsimp only [Id.run, pure] at hinner ⊢
              rw [hinner, foldl_push_eq_append_map_ml]
          | _ => simp
        | _ => simp

/-- CR 702.121a / CR 506.3 / CR 508.1m / CR 508.3a: Exact characterization of `matchCombatPattern`
on a singleton `GameEvent.attackersDeclared turn p decls cause` batch for Melee's
`.attacks (.sameAs .this)` pattern: produces one hit for each declaration in `decls` whose
resolved attacker has `id = src.id` across arbitrary `AttackTarget` values (player, planeswalker,
or battle). -/
theorem matchCombatPattern_melee_singleton_event (post : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    matchCombatPattern post #[GameEvent.attackersDeclared turn p decls cause]
        src srcCtrl .perOccurrence (.attacks (.sameAs .this)) false matchCtx? =
      (decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, tgt) else none).map fun (aObj, tgt) =>
        { eventIdx := 0, cause := some aObj,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
          lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
          groupSourceId? := some aObj.id } := by
  rw [matchCombatPattern_melee_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  rfl

/-- CR 702.121a / CR 506.3 / CR 508.1m / CR 508.3a: When `src` is declared as a sole attacker
(whether attacking a player, a planeswalker, or a battle), `matchAtomicPattern` for `meleeTrigger`
produces exactly one hit with `cause = some src`. -/
theorem matchAtomicPattern_melee_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (tgt : AttackTarget)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, tgt)] cause]
        board src srcCtrl KeywordAbility.meleeTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_melee_eq_matchCombatPattern,
    matchCombatPattern_melee_singleton_event post turn p #[(atkSnap, tgt)] cause src srcCtrl matchCtx?]
  have hfm :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[(src, tgt)] := by
    apply Array.ext'
    simp [hres]
  rw [hfm]
  apply Array.ext'
  simp

/-- CR 702.121a / CR 508.1m / CR 508.3a: When `src` is declared attacking alongside any number of
other creatures (`before` and `after` whose resolved attackers all have `id ≠ src.id`),
`matchAtomicPattern` for `meleeTrigger` fires exactly ONCE for `src` (once per Melee instance per
attack declaration, regardless of ally count). -/
theorem matchAtomicPattern_melee_with_allies (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (before after : Array (EventObject × AttackTarget))
    (atkSnap : EventObject) (tgt : AttackTarget) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src)
    (hbefore : ∀ x ∈ before,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id)
    (hafter : ∀ x ∈ after,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) :
    matchAtomicPattern pre post
        #[GameEvent.attackersDeclared turn p (before ++ #[(atkSnap, tgt)] ++ after) cause]
        board src srcCtrl KeywordAbility.meleeTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_melee_eq_matchCombatPattern,
    matchCombatPattern_melee_singleton_event post turn p (before ++ #[(atkSnap, tgt)] ++ after) cause src srcCtrl matchCtx?]
  have hnone : ∀ (xs : Array (EventObject × AttackTarget)),
      (∀ x ∈ xs, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
      (xs.filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[] := by
    intro xs hxs
    apply Array.ext'
    rw [Array.toList_filterMap]
    suffices ∀ (ls : List (EventObject × AttackTarget)),
        (∀ x ∈ ls, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
        ls.filterMap (fun (eo, t) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          if src.id == aObj.id then some (aObj, t) else none) = [] from
      this xs.toList (fun x hx => hxs x (Array.mem_toList_iff.mp hx))
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      have hne := hls x List.mem_cons_self
      have hbeq : (src.id == ((x.1.id.bind post.findLiveSourceObject?).getD
          (damageSourceObjectFromLki x.1)).id) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.filterMap_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  have hfmApp : ∀ (u v : Array (EventObject × AttackTarget))
      (f : EventObject × AttackTarget → Option (GameObject × AttackTarget)),
      (u ++ v).filterMap f = u.filterMap f ++ v.filterMap f := fun u v f => by
    apply Array.ext'
    simp
  rw [hfmApp, hfmApp, hnone before hbefore, hnone after hafter]
  have hmid :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[(src, tgt)] := by
    apply Array.ext'
    simp [hres]
  rw [hmid]
  apply Array.ext'
  simp

/-- CR 702.121a / CR 508.3a: When no declared attacker in `decls` resolves to `src.id`, another
creature attacking never triggers `src`'s Melee (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_melee_other_only (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hother : ∀ x ∈ decls,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.meleeTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_melee_eq_matchCombatPattern,
    matchCombatPattern_melee_singleton_event post turn p decls cause src srcCtrl matchCtx?]
  have hfm :
      (decls.filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[] := by
    apply Array.ext'
    rw [Array.toList_filterMap]
    suffices ∀ (ls : List (EventObject × AttackTarget)),
        (∀ x ∈ ls, ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) →
        ls.filterMap (fun (eo, t) =>
          let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
          if src.id == aObj.id then some (aObj, t) else none) = [] from
      this decls.toList (fun x hx => hother x (Array.mem_toList_iff.mp hx))
    intro ls
    induction ls with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hls
      have hne := hls x List.mem_cons_self
      have hbeq : (src.id == ((x.1.id.bind post.findLiveSourceObject?).getD
          (damageSourceObjectFromLki x.1)).id) = false := beq_false_of_ne (Ne.symm hne)
      simp only [List.filterMap_cons, hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun y hy => hls y (List.mem_cons_of_mem x hy))
  rw [hfm]
  simp

/-- CR 508.3a / CR 508.4 / CR 702.121a: A creature entering the battlefield attacking
(`GameEvent.becameAttacking`, without being declared as an attacker) never triggers Melee
(`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_melee_becameAttacking_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause]
        board src srcCtrl KeywordAbility.meleeTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_melee_eq_matchCombatPattern, matchCombatPattern_melee_eq_foldl]
  rfl

/-- CR 702.121a / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3d: On any singleton batch whose event
is NOT `.rules (.combat (.attackersDeclared _ _))` (including `becameAttacking`, `blockersDeclared`,
`becameBlocked`, `addedBlockers`, `remainedUnblocked`, and `removedFromCombat`),
`matchCombatPattern` on `.attacks (.sameAs .this)` returns `#[]`. -/
theorem matchCombatPattern_melee_singleton_non_attackersDeclared (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchCombatPattern post #[e] src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? = #[] := by
  rw [matchCombatPattern_melee_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  unfold meleeAttackHitsAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | attackersDeclared p decls => exact absurd hch (hnot p decls)
      | _ => rfl
    | _ => rfl

/-- CR 702.121a / CR 508.1m / CR 508.3a: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `.attacks (.sameAs .this)` produces exact hit count equal to the sum of
matching `src.id` declarations across all `attackersDeclared` events in `batch`. -/
theorem matchCombatPattern_melee_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx?).size =
      batch.foldl (fun acc e =>
        acc + (meleeAttackHitsAt post src 0 e).size) 0 := by
  rw [matchCombatPattern_melee_eq_foldl]
  have hszIndep : ∀ (i : Nat) (e : GameEvent),
      (meleeAttackHitsAt post src i e).size = (meleeAttackHitsAt post src 0 e).size := by
    intro i e
    unfold meleeAttackHitsAt
    cases e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | combat c =>
        cases c with
        | attackersDeclared _ decls => simp
        | _ => rfl
      | _ => rfl
  have hrange : ∀ (k : Nat) (hk : k ≤ batch.size) (init : Array TriggerMatchPayload),
      ((List.range' 0 k 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ meleeAttackHitsAt post src i e
        | none => hits) init).size =
      init.size + ((batch.toList.take k).foldl (fun acc e =>
        acc + (meleeAttackHitsAt post src 0 e).size) 0) := by
    intro k
    induction k with
    | zero => intro _ init; simp
    | succ m ih =>
      intro hlt init
      have hm : m ≤ batch.size := Nat.le_of_succ_le hlt
      have hmLt : m < batch.size := hlt
      have hrangeStep : List.range' 0 (m + 1) 1 = List.range' 0 m 1 ++ [m] := by
        simpa using (List.range'_concat (s := 0) (n := m) (step := 1))
      rw [hrangeStep, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hget : batch[m]? = some (batch[m]'hmLt) := Array.getElem?_eq_getElem hmLt
      rw [hget, Array.size_append, ih hm init, hszIndep m (batch[m]'hmLt)]
      have htake : batch.toList.take (m + 1) = batch.toList.take m ++ [batch[m]'hmLt] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hmLt)]
        rfl
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      omega
  have h0 := hrange batch.size (Nat.le_refl _) #[]
  have htakeAll : batch.toList.take batch.size = batch.toList := by
    rw [show batch.size = batch.toList.length from rfl, List.take_length]
  rw [Array.size_empty, Nat.zero_add, htakeAll] at h0
  rw [← Array.foldl_toList]
  exact h0

/-! ### 6. CR 702.121a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling, Departed Players & Combat Reducers -/

/-- CR 113.6 / CR 702.121a: `meleeTrigger` is active exclusively on the battlefield. -/
theorem meleeTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.meleeTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.121a / CR 603.4: `meleeTrigger` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution). -/
theorem triggerConditionHolds_melee (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.meleeTrigger cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.meleeTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_ml (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hnotSpell : (source.zone == .stack && source.abilityEffect.isNone && source.triggeredAbility.isNone) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb hnotSpell

/-- CR 508.3a / CR 603.2d / CR 702.121a: Because Melee IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_melee_attackDoubler_adds (g : Game) (controller : PlayerId)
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
      (matchedPat? := some (.attacks (.sameAs .this))) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some (.attacks (.sameAs .this)))
    sc extra (some (.attackedWith pred minCount false)) incEmb hsrcBf hnotEmb hperms hstat
    (TriggerCombatShared.extraTriggerEvOk_attackedWith_attackersDeclared g doubler controller pred
      minCount turn p decls cause (some (.attacks (.sameAs .this))) hatkMatch)
    hscope

/-- CR 603.2d / CR 702.121a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ...)) incEmb)`) contributes `0` extra
trigger copies when the triggering event is `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_melee_damageDoubler_zero (g : Game) (controller : PlayerId)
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
      (matchedPat? := some (.attacks (.sameAs .this))) = 0 :=
  TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source doubler
    (some (GameEvent.attackersDeclared turn p decls cause)) (some (.attacks (.sameAs .this)))
    sc extra (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb hsrcBf hperms
    hstat
    (TriggerCombatShared.extraTriggerEvOk_dealtDamage_attackersDeclared g doubler controller
      combatOnly noncombatOnly minAmt srcPred? turn p decls cause (some (.attacks (.sameAs .this))))
    hnoEff

/-- CR 603.2d / CR 702.121a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_melee_unfilteredDoubler_adds (g : Game)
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

/-- CR 603.2d / CR 702.121a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_melee_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv?
    matchedPat? eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.121a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_ml (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_ml (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_ml (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_ml]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

private theorem zoneKind_beq_battlefield_iff_ml (zk : ZoneKind) :
    (zk == ZoneKind.battlefield) = true ↔ zk = .battlefield := by
  cases zk <;> decide

private theorem zone_eq_battlefield_of_mem_zoneObjects_battlefield_ml (g : Game) (o : GameObject)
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
            exact (zoneKind_beq_battlefield_iff_ml _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_battlefield_iff_ml _).mp (Array.mem_filter.mp ho).2
    · exact (zoneKind_beq_battlefield_iff_ml _).mp (Array.mem_filter.mp ho).2
  cases hz : o.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 110.1 / CR 702.26b: Every object in `g.battlefield` satisfies `o.isOnBattlefield = true`. -/
theorem isOnBattlefield_of_mem_battlefield_ml (g : Game) (o : GameObject)
    (ho : o ∈ g.battlefield) :
    o.isOnBattlefield = true := by
  rcases (mem_battlefield_iff_ml g o).mp ho with ⟨hz, hph⟩
  have hzone := zone_eq_battlefield_of_mem_zoneObjects_battlefield_ml g o hz
  simp [GameObject.isOnBattlefield, hzone, hph]
  rfl

/-- CR 508.1m / CR 702.121a: Applying a singleton `CombatEvent.attackersDeclared p #[(atk, tgt)]`
to an attacker found at index `i` in `g.objects` sets `status.attackingTarget = some tgt` and
`status.attacking = true`. -/
theorem applyCombatEvent_attackersDeclared_singleton_sets_attacking_ml (g : Game) (p : PlayerId)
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

/-- CR 508.4 / CR 702.121a: Applying `CombatEvent.becameAttacking atk tgt` to an object found at
index `i` marks it attacking (`status.attackingTarget = some tgt`, `status.attacking = true`)
without emitting an `attackersDeclared` event. -/
theorem applyCombatEvent_becameAttacking_sets_attacking_ml (g : Game) (atk : EventObject)
    (tgt : AttackTarget) (i : Nat)
    (hfind : atk.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.becameAttacking atk tgt)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = some tgt ∧
      (g'.objects[i]'hi').status.attacking = true := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt atk.id i hfind
  have hstep :
      g.applyCombatEvent (.becameAttacking atk tgt) =
        g.setObjectAt i
          { g.objects[i]'hi with status :=
            { (g.objects[i]'hi).status with attackingTarget := some tgt } }
          hi rfl rfl := by
    unfold applyCombatEvent
    dsimp only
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

/-- CR 506.4 / CR 702.121a: Applying `CombatEvent.removedFromCombat eo` clears `attackingTarget`
(`none`) and `status.attacking` (`false`) on the removed permanent. -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_ml (g : Game) (eo : EventObject)
    (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat eo)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = none ∧
      (g'.objects[i]'hi').status.attacking = false := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
  have hstep :
      g.applyCombatEvent (.removedFromCombat eo) =
        g.setObjectAt i
          { g.objects[i]'hi with status :=
            { (g.objects[i]'hi).status with
              attackingTarget := none, blocking := #[], blocked := false } }
          hi rfl rfl := by
    unfold applyCombatEvent
    dsimp only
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
        { (g.objects[i]'hi).status with
          attackingTarget := none, blocking := #[], blocked := false } }
      hi rfl rfl).objects.size := by
    simp [Game.setObjectAt, hi]
  refine ⟨hi', ?_, ?_⟩
  · simp [Game.setObjectAt]
  · simp [Game.setObjectAt, Status.attacking]

/-! ### 7. CR 702.121a / CR 102.2–3 / CR 109.5 / CR 506.4 / CR 508.1b / CR 508.3a / CR 508.4 / CR 800.4i — Resolution-Time Distinct Attacked-Opponent Counting (`opponentsAttackedThisCombat` & `EvalExpr.evalValue`) -/

private def collectDeclaredStep (g : Game) (p : PlayerId) (acc : Array PlayerId)
    (entry : EventObject × AttackTarget) : Array PlayerId :=
  match entry.2 with
  | .player d =>
    if d != p && !g.areTeammates p d && !acc.contains d then
      acc.push d
    else acc
  | _ => acc

private theorem collectDeclaredAttackedOpponents_eq_foldl (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (seen : Array PlayerId) :
    g.collectDeclaredAttackedOpponents p decls seen =
      decls.toList.foldl (collectDeclaredStep g p) seen := by
  unfold collectDeclaredAttackedOpponents
  rw [← Array.foldl_toList]
  rfl

private theorem array_contains_playerId_iff (arr : Array PlayerId) (d : PlayerId) :
    arr.contains d = true ↔ d ∈ arr.toList := by
  unfold Array.contains
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have heq : d = x := eq_of_beq hbeq
    subst heq
    exact hx
  · intro hmem
    exact ⟨d, hmem, beq_self_eq_true d⟩

/-- CR 702.121a: Empty `attackersDeclared` declaration list leaves `seen` unchanged. -/
theorem collectDeclaredAttackedOpponents_empty (g : Game) (p : PlayerId) (seen : Array PlayerId) :
    g.collectDeclaredAttackedOpponents p #[] seen = seen := rfl

/-- CR 702.121a: `collectDeclaredAttackedOpponents` distributes sequentially over array
concatenation (`decls₁ ++ decls₂`). -/
theorem collectDeclaredAttackedOpponents_append (g : Game) (p : PlayerId)
    (decls₁ decls₂ : Array (EventObject × AttackTarget)) (seen : Array PlayerId) :
    g.collectDeclaredAttackedOpponents p (decls₁ ++ decls₂) seen =
      g.collectDeclaredAttackedOpponents p decls₂
        (g.collectDeclaredAttackedOpponents p decls₁ seen) := by
  rw [collectDeclaredAttackedOpponents_eq_foldl, collectDeclaredAttackedOpponents_eq_foldl,
    collectDeclaredAttackedOpponents_eq_foldl, Array.toList_append, List.foldl_append]

/-- CR 702.121a: Pushing a direct player attack `(eo, .player d)` onto `decls` adds `d` iff `d ≠ p`,
`g.areTeammates p d = false`, and `d` is not already in the accumulated `seen` array. -/
theorem collectDeclaredAttackedOpponents_push_player (g : Game) (p d : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (eo : EventObject) (seen : Array PlayerId) :
    let prev := g.collectDeclaredAttackedOpponents p decls seen
    g.collectDeclaredAttackedOpponents p (decls.push (eo, .player d)) seen =
      if d != p && !g.areTeammates p d && !prev.contains d then prev.push d else prev := by
  rw [Array.push_eq_append, collectDeclaredAttackedOpponents_append]
  rfl

/-- CR 702.121a / CR 508.1b: Pushing a planeswalker attack `(eo, .planeswalker pwId)` does not
count as attacking an opponent and leaves `collectDeclaredAttackedOpponents` unchanged. -/
theorem collectDeclaredAttackedOpponents_push_planeswalker (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (eo : EventObject) (pwId : ObjectId)
    (seen : Array PlayerId) :
    g.collectDeclaredAttackedOpponents p (decls.push (eo, .planeswalker pwId)) seen =
      g.collectDeclaredAttackedOpponents p decls seen := by
  rw [Array.push_eq_append, collectDeclaredAttackedOpponents_append]
  rfl

/-- CR 702.121a / CR 508.1b: Pushing a battle attack `(eo, .battle bId)` does not count as
attacking an opponent and leaves `collectDeclaredAttackedOpponents` unchanged. -/
theorem collectDeclaredAttackedOpponents_push_battle (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (eo : EventObject) (bId : ObjectId)
    (seen : Array PlayerId) :
    g.collectDeclaredAttackedOpponents p (decls.push (eo, .battle bId)) seen =
      g.collectDeclaredAttackedOpponents p decls seen := by
  rw [Array.push_eq_append, collectDeclaredAttackedOpponents_append]
  rfl

/-- CR 702.121a: `collectDeclaredAttackedOpponents` preserves `Nodup` (no opponent is ever counted
more than once). -/
theorem collectDeclaredAttackedOpponents_nodup (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (seen : Array PlayerId)
    (hnodup : seen.toList.Nodup) :
    (g.collectDeclaredAttackedOpponents p decls seen).toList.Nodup := by
  rw [collectDeclaredAttackedOpponents_eq_foldl]
  suffices ∀ (xs : List (EventObject × AttackTarget)) (acc : Array PlayerId),
      acc.toList.Nodup → (xs.foldl (collectDeclaredStep g p) acc).toList.Nodup from
    this decls.toList seen hnodup
  intro xs
  induction xs with
  | nil => intro acc h; exact h
  | cons x rest ih =>
    intro acc hacc
    simp only [List.foldl_cons]
    apply ih
    unfold collectDeclaredStep
    cases x.2 with
    | planeswalker _ => exact hacc
    | battle _ => exact hacc
    | player d =>
      dsimp only
      split
      next hcond =>
        have hnotIn : d ∉ acc.toList := by
          intro hmem
          have hc : acc.contains d = true := (array_contains_playerId_iff acc d).mpr hmem
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
          rw [hc] at hcond
          exact Bool.noConfusion hcond.2
        rw [Array.toList_push, List.nodup_append]
        exact ⟨hacc, by simp, fun a ha b hb => by
          have hbd : b = d := List.mem_singleton.mp hb
          subst hbd
          intro hab
          subst hab
          exact hnotIn ha⟩
      next => exact hacc

/-- CR 702.121a / CR 102.2–3 / CR 508.1b: Exact membership characterization of
`collectDeclaredAttackedOpponents`: a player `d` belongs to the result iff `d` was already in
`seen`, or `d` is a non-self, non-teammate player directly targeted by `.player d` in `decls`
(with no `stillInGame` check, so opponents who later leave the game remain counted). -/
theorem mem_collectDeclaredAttackedOpponents_iff (g : Game) (p d : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (seen : Array PlayerId) :
    d ∈ (g.collectDeclaredAttackedOpponents p decls seen).toList ↔
      d ∈ seen.toList ∨
        (d ≠ p ∧ g.areTeammates p d = false ∧ ∃ eo, (eo, .player d) ∈ decls.toList) := by
  rw [collectDeclaredAttackedOpponents_eq_foldl]
  suffices ∀ (xs : List (EventObject × AttackTarget)) (acc : Array PlayerId),
      d ∈ (xs.foldl (collectDeclaredStep g p) acc).toList ↔
        d ∈ acc.toList ∨
          (d ≠ p ∧ g.areTeammates p d = false ∧ ∃ eo, (eo, .player d) ∈ xs) from
    this decls.toList seen
  intro xs
  induction xs with
  | nil =>
    intro acc
    simp
  | cons x rest ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [ih]
    have hstep :
        d ∈ (collectDeclaredStep g p acc x).toList ↔
          d ∈ acc.toList ∨
            (d ≠ p ∧ g.areTeammates p d = false ∧ ∃ eo, x = (eo, .player d)) := by
      rcases x with ⟨eo0, tgt⟩
      unfold collectDeclaredStep
      cases tgt with
      | planeswalker pwId =>
        simp
      | battle bId =>
        simp
      | player d0 =>
        dsimp only
        by_cases hcond : (d0 != p && !g.areTeammates p d0 && !acc.contains d0) = true
        · simp only [hcond, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton]
          have hne0 : d0 ≠ p := by
            have h1 : (d0 != p) = true := by simp_all
            intro heq; subst heq; simp at h1
          have hnt0 : g.areTeammates p d0 = false := by
            have h1 : (!g.areTeammates p d0) = true := by simp_all
            cases ht : g.areTeammates p d0 with
            | false => rfl
            | true => simp [ht] at h1
          constructor
          · rintro (hm | rfl)
            · exact Or.inl hm
            · exact Or.inr ⟨hne0, hnt0, eo0, rfl⟩
          · rintro (hm | ⟨_, _, eo, heq⟩)
            · exact Or.inl hm
            · injection heq with _ htgt
              injection htgt with hd
              exact Or.inr hd.symm
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          constructor
          · exact Or.inl
          · rintro (hm | ⟨hne, hnt, eo, heq⟩)
            · exact hm
            · injection heq with _ htgt
              injection htgt with hd
              subst hd
              have hneB : (d0 != p) = true := by
                simp only [bne_iff_ne, ne_eq]
                exact hne
              by_cases hc : acc.contains d0 = true
              · exact (array_contains_playerId_iff acc d0).mp hc
              · have hcF : acc.contains d0 = false := Bool.eq_false_iff.mpr hc
                exfalso
                apply hcond
                simp only [hneB, hnt, hcF, Bool.not_false, Bool.and_self]
    rw [hstep]
    constructor
    · rintro ((hm | ⟨hne, hnt, eo, hx⟩) | ⟨hne, hnt, eo, hmem⟩)
      · exact Or.inl hm
      · exact Or.inr ⟨hne, hnt, eo, hx ▸ List.mem_cons_self⟩
      · exact Or.inr ⟨hne, hnt, eo, List.mem_cons_of_mem x hmem⟩
    · rintro (hm | ⟨hne, hnt, eo, hmem⟩)
      · exact Or.inl (Or.inl hm)
      · rcases List.mem_cons.mp hmem with heq | hrest
        · exact Or.inl (Or.inr ⟨hne, hnt, eo, heq.symm⟩)
        · exact Or.inr ⟨hne, hnt, eo, hrest⟩

/-- CR 702.121a / CR 508.1b: If every declared attacker in `decls` attacks a planeswalker or a
battle (no `.player _` target), `collectDeclaredAttackedOpponents` adds nothing (yielding `0` from
`#[]`). -/
theorem collectDeclaredAttackedOpponents_only_nonPlayers (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (seen : Array PlayerId)
    (hnonPl : ∀ x ∈ decls, ∀ d, x.2 ≠ .player d) :
    g.collectDeclaredAttackedOpponents p decls seen = seen := by
  rw [collectDeclaredAttackedOpponents_eq_foldl]
  suffices ∀ (xs : List (EventObject × AttackTarget)) (acc : Array PlayerId),
      (∀ x ∈ xs, ∀ d, x.2 ≠ .player d) →
      xs.foldl (collectDeclaredStep g p) acc = acc from
    this decls.toList seen (fun x hx => hnonPl x (Array.mem_toList_iff.mp hx))
  intro xs
  induction xs with
  | nil => intro acc _; rfl
  | cons x rest ih =>
    intro acc hxs
    simp only [List.foldl_cons]
    have hstep : collectDeclaredStep g p acc x = acc := by
      unfold collectDeclaredStep
      cases ht : x.2 with
      | planeswalker _ => rfl
      | battle _ => rfl
      | player d => exact absurd ht (hxs x List.mem_cons_self d)
    rw [hstep]
    exact ih acc (fun y hy => hxs y (List.mem_cons_of_mem x hy))

/-- CR 702.121a: Any non-empty declaration list where every player-targeted attacker attacks the
same opponent `d` (`d ≠ p`, `g.areTeammates p d = false`)—whether 1 creature or many—yields
exactly `#[d]` (size `1`) from `#[]`, even if other creatures attack planeswalkers or battles. -/
theorem collectDeclaredAttackedOpponents_single_opponent (g : Game) (p d : PlayerId)
    (decls : Array (EventObject × AttackTarget))
    (hne : d ≠ p) (hnt : g.areTeammates p d = false)
    (hex : ∃ eo, (eo, .player d) ∈ decls.toList)
    (honly : ∀ x ∈ decls.toList, ∀ d', x.2 = .player d' → d' = d) :
    (g.collectDeclaredAttackedOpponents p decls #[]).size = 1 := by
  have hnodup : (g.collectDeclaredAttackedOpponents p decls #[]).toList.Nodup :=
    collectDeclaredAttackedOpponents_nodup g p decls #[] List.nodup_nil
  have hmem : ∀ q, q ∈ (g.collectDeclaredAttackedOpponents p decls #[]).toList ↔ q = d := by
    intro q
    rw [mem_collectDeclaredAttackedOpponents_iff]
    simp only [List.not_mem_nil, false_or]
    constructor
    · rintro ⟨_, _, eo, hq⟩
      exact honly (eo, .player q) hq q rfl
    · rintro rfl
      exact ⟨hne, hnt, hex⟩
  have hlen : (g.collectDeclaredAttackedOpponents p decls #[]).toList = [d] := by
    cases hl : (g.collectDeclaredAttackedOpponents p decls #[]).toList with
    | nil =>
      have hd := (hmem d).mpr rfl
      rw [hl] at hd
      cases hd
    | cons a rest =>
      have ha : a = d := (hmem a).mp (by rw [hl]; exact List.mem_cons_self)
      subst ha
      cases rest with
      | nil => rfl
      | cons b rest' =>
        have hb : b = a := (hmem b).mp (by rw [hl]; exact List.mem_cons_of_mem a List.mem_cons_self)
        subst hb
        rw [hl] at hnodup
        exact absurd List.mem_cons_self (List.nodup_cons.mp hnodup).1
  change (g.collectDeclaredAttackedOpponents p decls #[]).toList.length = 1
  rw [hlen]
  rfl

/-- CR 702.121a: Attacking `k` distinct non-self, non-teammate opponents (`ds.toList.Nodup`)
directly yields exact `seen = ds` (size `ds.size`), so attacking 2 distinct opponents gives `+2/+2`,
3 gives `+3/+3`, and `k` gives `+k/+k`. -/
theorem collectDeclaredAttackedOpponents_distinct_opponents (g : Game) (p : PlayerId)
    (decls : Array (EventObject × PlayerId))
    (hvalid : ∀ x ∈ decls.toList, x.2 ≠ p ∧ g.areTeammates p x.2 = false)
    (hnodup : (decls.map Prod.snd).toList.Nodup) :
    g.collectDeclaredAttackedOpponents p (decls.map fun (eo, d) => (eo, AttackTarget.player d)) #[] =
      decls.map Prod.snd := by
  rw [collectDeclaredAttackedOpponents_eq_foldl, Array.toList_map]
  suffices ∀ (xs : List (EventObject × PlayerId)) (acc : Array PlayerId),
      (∀ x ∈ xs, x.2 ≠ p ∧ g.areTeammates p x.2 = false) →
      (xs.map Prod.snd).Nodup →
      (∀ x ∈ xs, x.2 ∉ acc.toList) →
      (xs.map fun (eo, d) => (eo, AttackTarget.player d)).foldl (collectDeclaredStep g p) acc =
        acc ++ (xs.map Prod.snd).toArray by
    have h := this decls.toList #[] hvalid (by simpa [Array.toList_map] using hnodup)
      (fun _ _ => List.not_mem_nil)
    have hmap : (decls.toList.map Prod.snd).toArray = decls.map Prod.snd := by
      apply Array.ext'
      simp
    simpa [Array.toList_map, hmap] using h
  intro xs
  induction xs with
  | nil =>
    intro acc _ _ _
    simp
  | cons x rest ih =>
    intro acc hval hnd hdisj
    rcases x with ⟨eo, d⟩
    simp only [List.map_cons, List.foldl_cons]
    have ⟨hne, hnt⟩ := hval (eo, d) List.mem_cons_self
    have hnotAcc : d ∉ acc.toList := hdisj (eo, d) List.mem_cons_self
    have hcF : acc.contains d = false :=
      Bool.eq_false_iff.mpr fun h => hnotAcc ((array_contains_playerId_iff acc d).mp h)
    have hneB : (d != p) = true := by simp only [bne_iff_ne, ne_eq]; exact hne
    have hstep : collectDeclaredStep g p acc (eo, AttackTarget.player d) = acc.push d := by
      unfold collectDeclaredStep
      simp only [hneB, hnt, hcF, Bool.not_false, Bool.and_self, ↓reduceIte]
    rw [hstep]
    have hndCons := List.nodup_cons.mp hnd
    have hrec := ih (acc.push d)
      (fun y hy => hval y (List.mem_cons_of_mem (eo, d) hy))
      hndCons.2
      (fun y hy hmem => by
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hacc | heq
        · exact hdisj y (List.mem_cons_of_mem (eo, d) hy) hacc
        · subst heq
          exact hndCons.1 (List.mem_map.mpr ⟨y, hy, rfl⟩))
    rw [hrec]
    apply Array.ext'
    simp

/-- CR 702.121a: Any event from a different turn terminates `opponentsAttackedThisCombat`. -/
theorem isMeleeCombatScanBoundary_diff_turn (turn : Nat) (e : GameEvent)
    (hne : e.turn ≠ turn) :
    isMeleeCombatScanBoundary turn e = true := by
  unfold isMeleeCombatScanBoundary
  have hb : (e.turn != turn) = true := by simp only [bne_iff_ne, ne_eq]; exact hne
  simp [hb]

/-- CR 702.121a: Combat phase start, combat phase end, beginning-of-combat step start, and turn
start on the current turn all terminate `opponentsAttackedThisCombat`. -/
theorem isMeleeCombatScanBoundary_combat_boundaries (turn : Nat) (cause : EventCause)
    (p : PlayerId) (extra : Bool) :
    isMeleeCombatScanBoundary turn (GameEvent.rules turn (.turn (.phaseBegan .combat)) cause) = true ∧
    isMeleeCombatScanBoundary turn (GameEvent.rules turn (.turn (.phaseEnded .combat)) cause) = true ∧
    isMeleeCombatScanBoundary turn (GameEvent.rules turn (.turn (.stepBegan .beginningOfCombat p)) cause) = true ∧
    isMeleeCombatScanBoundary turn (GameEvent.rules turn (.turn (.turnBegan p extra)) cause) = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [isMeleeCombatScanBoundary, GameEvent.turn, GameEvent.change]

/-- CR 702.121a / CR 506.4 / CR 508.3a / CR 508.4 / CR 800.4i: Current-turn `attackersDeclared`,
`becameAttacking`, `removedFromCombat`, `leftGame`, and `lost` events do NOT terminate the Melee
combat scan. -/
theorem isMeleeCombatScanBoundary_nonBoundaries (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (eo : EventObject) (tgt : AttackTarget)
    (causeOpt : Option EventCause) (cause : EventCause) (reason : LossReason) :
    isMeleeCombatScanBoundary turn (GameEvent.attackersDeclared turn p decls causeOpt) = false ∧
    isMeleeCombatScanBoundary turn (GameEvent.becameAttacking turn eo tgt cause) = false ∧
    isMeleeCombatScanBoundary turn (GameEvent.removedFromCombat turn eo cause) = false ∧
    isMeleeCombatScanBoundary turn (GameEvent.rules turn (.player (.leftGame p)) cause) = false ∧
    isMeleeCombatScanBoundary turn (GameEvent.rules turn (.player (.lost p reason)) cause) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [isMeleeCombatScanBoundary, GameEvent.attackersDeclared, GameEvent.becameAttacking,
      GameEvent.removedFromCombat, GameEvent.turn, GameEvent.change]

private theorem opponentsAttackedThisCombatGo_eq_of_eq (g : Game) (p : PlayerId)
    {n m : Nat} (heq : n = m) (hn : n ≤ g.events.size) (hm : m ≤ g.events.size)
    (seen : Array PlayerId) :
    g.opponentsAttackedThisCombatGo p n hn seen =
      g.opponentsAttackedThisCombatGo p m hm seen := by
  subst heq
  rfl

/-- CR 702.121a: On an empty event journal, `g.opponentsAttackedThisCombat p = 0`. -/
theorem opponentsAttackedThisCombat_empty (g : Game) (p : PlayerId)
    (hemp : g.events = #[]) :
    g.opponentsAttackedThisCombat p = 0 := by
  unfold opponentsAttackedThisCombat
  have hsz : g.events.size = 0 := by simp [hemp]
  rw [opponentsAttackedThisCombatGo_eq_of_eq g p hsz (Nat.le_refl _) (Nat.zero_le _)]
  rfl

/-- CR 702.121a: `opponentsAttackedThisCombatGo` preserves `Nodup` across the entire backward
combat scan. -/
theorem opponentsAttackedThisCombatGo_nodup (g : Game) (p : PlayerId) :
    ∀ (n : Nat) (hle : n ≤ g.events.size) (seen : Array PlayerId),
      seen.toList.Nodup → (g.opponentsAttackedThisCombatGo p n hle seen).toList.Nodup
  | 0, _, seen, hnd => hnd
  | k + 1, hle, seen, hnd => by
    unfold opponentsAttackedThisCombatGo
    dsimp only
    split
    · exact hnd
    · apply opponentsAttackedThisCombatGo_nodup g p k _
      split
      · split
        · exact collectDeclaredAttackedOpponents_nodup g p _ seen hnd
        · exact hnd
      · exact hnd

/-- CR 702.121a / CR 102.2–3: Self (`p`) and teammates of `p` (`g.areTeammates p q = true`) are
never added by `opponentsAttackedThisCombatGo`. -/
theorem mem_opponentsAttackedThisCombatGo_not_opponent_false (g : Game) (p q : PlayerId)
    (hnotOpp : q = p ∨ g.areTeammates p q = true) :
    ∀ (n : Nat) (hle : n ≤ g.events.size) (seen : Array PlayerId),
      q ∉ seen.toList → q ∉ (g.opponentsAttackedThisCombatGo p n hle seen).toList
  | 0, _, seen, hnot => hnot
  | k + 1, hle, seen, hnot => by
    unfold opponentsAttackedThisCombatGo
    dsimp only
    split
    · exact hnot
    · apply mem_opponentsAttackedThisCombatGo_not_opponent_false g p q hnotOpp k _
      split
      · split
        · intro hmem
          rw [mem_collectDeclaredAttackedOpponents_iff] at hmem
          rcases hmem with hseen | ⟨hne, hnt, _⟩
          · exact hnot hseen
          · rcases hnotOpp with rfl | ht
            · exact hne rfl
            · rw [ht] at hnt; exact Bool.noConfusion hnt
        · exact hnot
      · exact hnot

private theorem opponentsAttackedThisCombatGo_congr_prefix (g₁ g₂ : Game) (p : PlayerId)
    (hturn : g₁.turnNumber = g₂.turnNumber)
    (htm : ∀ d, g₁.areTeammates p d = g₂.areTeammates p d) :
    ∀ (n : Nat) (h1 : n ≤ g₁.events.size) (h2 : n ≤ g₂.events.size),
      (∀ i (hi : i < n), g₁.events[i]'(Nat.lt_of_lt_of_le hi h1) = g₂.events[i]'(Nat.lt_of_lt_of_le hi h2)) →
      ∀ (seen : Array PlayerId),
      g₁.opponentsAttackedThisCombatGo p n h1 seen =
        g₂.opponentsAttackedThisCombatGo p n h2 seen
  | 0, _, _, _, seen => rfl
  | k + 1, h1, h2, hpref, seen => by
    have hkLt : k < k + 1 := Nat.lt_succ_self k
    have hev : g₁.events[k]'(Nat.lt_of_lt_of_le hkLt h1) = g₂.events[k]'(Nat.lt_of_lt_of_le hkLt h2) :=
      hpref k hkLt
    unfold opponentsAttackedThisCombatGo
    dsimp only
    rw [hturn, hev]
    split
    · rfl
    · have hcol : ∀ decls,
          g₁.collectDeclaredAttackedOpponents p decls seen =
            g₂.collectDeclaredAttackedOpponents p decls seen := fun decls => by
        unfold collectDeclaredAttackedOpponents
        congr 1
        funext acc entry
        rcases entry with ⟨eo, tgt⟩
        cases tgt with
        | planeswalker _ => rfl
        | battle _ => rfl
        | player d => simp [htm d]
      cases (g₂.events[k]'(Nat.lt_of_lt_of_le hkLt h2)).change with
      | engine _ =>
        exact opponentsAttackedThisCombatGo_congr_prefix g₁ g₂ p hturn htm k
          (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h1))
          (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h2))
          (fun i hi => hpref i (Nat.lt_trans hi hkLt)) seen
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | attackersDeclared attackerP decls =>
            dsimp only
            split
            · rw [hcol decls]
              exact opponentsAttackedThisCombatGo_congr_prefix g₁ g₂ p hturn htm k
                (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h1))
                (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h2))
                (fun i hi => hpref i (Nat.lt_trans hi hkLt)) _
            · exact opponentsAttackedThisCombatGo_congr_prefix g₁ g₂ p hturn htm k
                (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h1))
                (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h2))
                (fun i hi => hpref i (Nat.lt_trans hi hkLt)) seen
          | _ =>
            exact opponentsAttackedThisCombatGo_congr_prefix g₁ g₂ p hturn htm k
              (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h1))
              (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h2))
              (fun i hi => hpref i (Nat.lt_trans hi hkLt)) seen
        | _ =>
          exact opponentsAttackedThisCombatGo_congr_prefix g₁ g₂ p hturn htm k
            (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h1))
            (Nat.le_of_lt (Nat.lt_of_lt_of_le hkLt h2))
            (fun i hi => hpref i (Nat.lt_trans hi hkLt)) seen

/-- CR 702.121a: Immediately after any combat-scan boundary event `eb` (prior turn, combat phase
begin/end, beginning-of-combat step begin, or turn begin), `opponentsAttackedThisCombat` returns
`0`—isolating Melee from prior turns, prior combat phases in the same turn, and post-combat
states. -/
theorem opponentsAttackedThisCombat_after_boundary (g : Game) (p : PlayerId)
    (evs : Array GameEvent) (eb : GameEvent)
    (hev : g.events = evs.push eb)
    (hb : isMeleeCombatScanBoundary g.turnNumber eb = true) :
    g.opponentsAttackedThisCombat p = 0 := by
  unfold opponentsAttackedThisCombat
  have hsz : g.events.size = evs.size + 1 := by simp [hev]
  have hlast : g.events[evs.size]'(by omega) = eb := by
    simp [hev]
  rw [opponentsAttackedThisCombatGo_eq_of_eq g p hsz (Nat.le_refl _) (by omega)]
  unfold opponentsAttackedThisCombatGo
  dsimp only
  rw [hlast, hb]
  rfl

/-- Predicate for events that are neither a Melee combat-scan boundary nor an `attackersDeclared`
event by player `p` (covering `becameAttacking`, `removedFromCombat`, zone moves, `leftGame`,
`lost`, counters, pumps, and other players' attack declarations). -/
def isMeleeNeutralEvent (turnNumber : Nat) (p : PlayerId) (e : GameEvent) : Prop :=
  isMeleeCombatScanBoundary turnNumber e = false ∧
    ∀ decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))

/-- CR 702.121a / CR 109.5 / CR 506.4 / CR 508.3a / CR 508.4 / CR 800.4i: Appending a single
neutral event `e` (not a combat-scan boundary and not `attackersDeclared p _`) to `g.events`
leaves `opponentsAttackedThisCombat p` identically unchanged. -/
theorem opponentsAttackedThisCombat_push_neutral (g : Game) (p : PlayerId) (e : GameEvent)
    (hneut : isMeleeNeutralEvent g.turnNumber p e) :
    ({ g with events := g.events.push e }).opponentsAttackedThisCombat p =
      g.opponentsAttackedThisCombat p := by
  let g' : Game := { g with events := g.events.push e }
  change (g'.opponentsAttackedThisCombatGo p g'.events.size (Nat.le_refl _) #[]).size =
    (g.opponentsAttackedThisCombatGo p g.events.size (Nat.le_refl _) #[]).size
  have hsz : g'.events.size = g.events.size + 1 := by simp [g']
  have hlast : g'.events[g.events.size]'(by omega) = e := by simp [g']
  have hstep :
      g'.opponentsAttackedThisCombatGo p g'.events.size (Nat.le_refl _) #[] =
        g'.opponentsAttackedThisCombatGo p g.events.size (by omega) #[] := by
    rw [opponentsAttackedThisCombatGo_eq_of_eq g' p hsz (Nat.le_refl _) (by omega)]
    conv => lhs; unfold opponentsAttackedThisCombatGo
    dsimp only
    rw [hlast, hneut.1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hch : e.change with
    | engine _ => rfl
    | rules r =>
      cases r with
      | combat c =>
        cases c with
        | attackersDeclared attackerP decls =>
          dsimp only
          have hne : attackerP ≠ p := fun heq => by
            subst heq
            exact hneut.2 decls hch
          simp [beq_false_of_ne hne]
        | _ => rfl
      | _ => rfl
  rw [hstep]
  have hcongr :
      g'.opponentsAttackedThisCombatGo p g.events.size (by omega) #[] =
        g.opponentsAttackedThisCombatGo p g.events.size (Nat.le_refl _) #[] := by
    apply opponentsAttackedThisCombatGo_congr_prefix g' g p rfl (fun _ => rfl)
    intro i hi
    simp [g', Array.getElem_push_lt hi]
  rw [hcongr]

/-- CR 702.121a / CR 109.5 / CR 506.4 / CR 508.3a / CR 508.4 / CR 800.4i: Appending ANY array
`tail` of neutral events (such as `becameAttacking`, `removedFromCombat`, attackers dying/leaving
the battlefield, attacked opponents leaving the game, or other players' declarations) leaves
`opponentsAttackedThisCombat p` identically unchanged. -/
theorem opponentsAttackedThisCombat_append_neutral (g : Game) (p : PlayerId)
    (tail : Array GameEvent)
    (hneut : ∀ e ∈ tail, isMeleeNeutralEvent g.turnNumber p e) :
    ({ g with events := g.events ++ tail }).opponentsAttackedThisCombat p =
      g.opponentsAttackedThisCombat p := by
  suffices ∀ (xs : List GameEvent) (g0 : Game),
      (∀ e ∈ xs, isMeleeNeutralEvent g0.turnNumber p e) →
      ({ g0 with events := g0.events ++ xs.toArray }).opponentsAttackedThisCombat p =
        g0.opponentsAttackedThisCombat p from
    this tail.toList g (fun e he => hneut e (Array.mem_toList_iff.mp he))
  intro xs
  induction xs with
  | nil =>
    intro g0 _
    simp
  | cons e rest ih =>
    intro g0 hxs
    have h1 := opponentsAttackedThisCombat_push_neutral g0 p e (hxs e List.mem_cons_self)
    have h2 := ih { g0 with events := g0.events.push e }
      (fun e' he' => hxs e' (List.mem_cons_of_mem e he'))
    have heq : ({ g0 with events := g0.events.push e }.events ++ rest.toArray) =
        g0.events ++ (e :: rest).toArray := by
      apply Array.ext'
      simp
    dsimp only at h2
    rw [heq] at h2
    exact h2.trans h1

/-- CR 702.121a / CR 109.5 / CR 506.4 / CR 508.1b,m / CR 508.3a / CR 508.4 / CR 800.4i:
Exact characterization of `g.opponentsAttackedThisCombat p` after a combat boundary `eb`,
player `p`'s declare-attackers event `GameEvent.attackersDeclared g.turnNumber p decls cause`,
and any subsequent array `tail` of neutral events (e.g., attackers removed from combat or leaving
the battlefield, creatures entering attacking via `becameAttacking`, or attacked opponents leaving
the game): equals `(g.collectDeclaredAttackedOpponents p decls #[]).size`. -/
theorem opponentsAttackedThisCombat_after_boundary_and_decl (g : Game) (p : PlayerId)
    (pref tail : Array GameEvent) (eb : GameEvent)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (hev : g.events = (pref.push eb).push (GameEvent.attackersDeclared g.turnNumber p decls cause) ++ tail)
    (hb : isMeleeCombatScanBoundary g.turnNumber eb = true)
    (htail : ∀ e ∈ tail, isMeleeNeutralEvent g.turnNumber p e) :
    g.opponentsAttackedThisCombat p = (g.collectDeclaredAttackedOpponents p decls #[]).size := by
  let baseEvs := (pref.push eb).push (GameEvent.attackersDeclared g.turnNumber p decls cause)
  let gBase : Game := { g with events := baseEvs }
  have htailEq : g.opponentsAttackedThisCombat p = gBase.opponentsAttackedThisCombat p := by
    have h1 := opponentsAttackedThisCombat_append_neutral gBase p tail htail
    have hg : { gBase with events := gBase.events ++ tail } = g := by
      cases g
      simp only [gBase, baseEvs] at hev ⊢
      congr 1
      exact hev.symm
    rw [hg] at h1
    exact h1
  rw [htailEq]
  unfold opponentsAttackedThisCombat
  have hsz : gBase.events.size = pref.size + 2 := by simp [gBase, baseEvs]
  have hlast : gBase.events[pref.size + 1]'(by omega) =
      GameEvent.attackersDeclared g.turnNumber p decls cause := by
    dsimp only [gBase, baseEvs]
    rw [Array.getElem_push]
    simp
  have hprev : gBase.events[pref.size]'(by omega) = eb := by
    simp [gBase, baseEvs, Array.getElem_push_lt]
  have hnb : isMeleeCombatScanBoundary gBase.turnNumber
      (GameEvent.attackersDeclared g.turnNumber p decls cause) = false := by
    simp [isMeleeCombatScanBoundary, GameEvent.attackersDeclared, GameEvent.turn,
      GameEvent.change, gBase]
  have hb' : isMeleeCombatScanBoundary gBase.turnNumber eb = true := hb
  have hcol : gBase.collectDeclaredAttackedOpponents p decls #[] =
      g.collectDeclaredAttackedOpponents p decls #[] := rfl
  rw [opponentsAttackedThisCombatGo_eq_of_eq gBase p hsz (Nat.le_refl _) (by omega)]
  unfold opponentsAttackedThisCombatGo
  dsimp only
  rw [hlast, hnb]
  simp only [Bool.false_eq_true, ↓reduceIte, GameEvent.attackersDeclared, GameEvent.change,
    beq_self_eq_true]
  unfold opponentsAttackedThisCombatGo
  dsimp only
  rw [hprev, hb']
  simp only [↓reduceIte, hcol]

/-- CR 702.121a / CR 508.1b: Attacking only planeswalkers and/or battles yields Melee bonus `0`,
even though Melee still triggers on the declared attack. -/
theorem opponentsAttackedThisCombat_nonPlayers_only_zero (g : Game) (p : PlayerId)
    (pref tail : Array GameEvent) (eb : GameEvent)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (hev : g.events = (pref.push eb).push (GameEvent.attackersDeclared g.turnNumber p decls cause) ++ tail)
    (hb : isMeleeCombatScanBoundary g.turnNumber eb = true)
    (htail : ∀ e ∈ tail, isMeleeNeutralEvent g.turnNumber p e)
    (hnonPl : ∀ x ∈ decls, ∀ d, x.2 ≠ .player d) :
    g.opponentsAttackedThisCombat p = 0 := by
  rw [opponentsAttackedThisCombat_after_boundary_and_decl g p pref tail eb decls cause hev hb htail,
    collectDeclaredAttackedOpponents_only_nonPlayers g p decls #[] hnonPl]
  rfl

/-- CR 702.121a: Attacking a single opponent `d` directly with one or more creatures (optionally
alongside creatures attacking planeswalkers or battles) yields Melee bonus `1`—even if attackers
later leave combat/the battlefield or `d` later leaves the game. -/
theorem opponentsAttackedThisCombat_single_opponent_one (g : Game) (p d : PlayerId)
    (pref tail : Array GameEvent) (eb : GameEvent)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (hev : g.events = (pref.push eb).push (GameEvent.attackersDeclared g.turnNumber p decls cause) ++ tail)
    (hb : isMeleeCombatScanBoundary g.turnNumber eb = true)
    (htail : ∀ e ∈ tail, isMeleeNeutralEvent g.turnNumber p e)
    (hne : d ≠ p) (hnt : g.areTeammates p d = false)
    (hex : ∃ eo, (eo, .player d) ∈ decls.toList)
    (honly : ∀ x ∈ decls.toList, ∀ d', x.2 = .player d' → d' = d) :
    g.opponentsAttackedThisCombat p = 1 := by
  rw [opponentsAttackedThisCombat_after_boundary_and_decl g p pref tail eb decls cause hev hb htail]
  exact collectDeclaredAttackedOpponents_single_opponent g p d decls hne hnt hex honly

/-- CR 702.121a: Attacking `k` distinct non-self, non-teammate opponents directly yields exact
Melee bonus `k` (`decls.size`). -/
theorem opponentsAttackedThisCombat_distinct_opponents_eq (g : Game) (p : PlayerId)
    (pref tail : Array GameEvent) (eb : GameEvent)
    (decls : Array (EventObject × PlayerId)) (cause : Option EventCause)
    (hev : g.events = (pref.push eb).push
      (GameEvent.attackersDeclared g.turnNumber p
        (decls.map fun (eo, d) => (eo, AttackTarget.player d)) cause) ++ tail)
    (hb : isMeleeCombatScanBoundary g.turnNumber eb = true)
    (htail : ∀ e ∈ tail, isMeleeNeutralEvent g.turnNumber p e)
    (hvalid : ∀ x ∈ decls.toList, x.2 ≠ p ∧ g.areTeammates p x.2 = false)
    (hnodup : (decls.map Prod.snd).toList.Nodup) :
    g.opponentsAttackedThisCombat p = decls.size := by
  rw [opponentsAttackedThisCombat_after_boundary_and_decl g p pref tail eb _ cause hev hb htail,
    collectDeclaredAttackedOpponents_distinct_opponents g p decls hvalid hnodup, Array.size_map]

/-- CR 702.121a / CR 109.5: Evaluating `KeywordAbility.meleeBonusExpr` via `EvalExpr.evalValueWith`
without a look-back state override yields `Int.ofNat (g.opponentsAttackedThisCombat env.controller)`
when `env.controller` is still in the game, and `0` otherwise—independently of `ops` (including
`ops.candidateView?`). -/
theorem evalValueWith_meleeBonus (ops : EvalExpr.CharacteristicOps) (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) :
    EvalExpr.evalValueWith ops g env KeywordAbility.meleeBonusExpr =
      if g.stillInGame env.controller then Int.ofNat (g.opponentsAttackedThisCombat env.controller)
      else 0 :=
  EvalExpr.evalValueWith_playerMetric_opponentsAttackedThisCombat_you ops g env hlb

/-- CR 702.121a / CR 109.5: Evaluating `KeywordAbility.meleeBonusExpr` via `EvalExpr.evalValue`
for a living ability controller yields `Int.ofNat (g.opponentsAttackedThisCombat env.controller)`. -/
theorem evalValue_meleeBonus_live (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) (hlive : g.stillInGame env.controller = true) :
    EvalExpr.evalValue g env KeywordAbility.meleeBonusExpr =
      Int.ofNat (g.opponentsAttackedThisCombat env.controller) := by
  unfold EvalExpr.evalValue
  rw [evalValueWith_meleeBonus EvalExpr.fullOps g env hlb, hlive]
  rfl

/-- CR 702.121a: Evaluating `KeywordAbility.meleeBonusExpr` via `EvalExpr.evalValue`
when `env.controller` is no longer in the game (`stillInGame = false`) yields `0` via the shared
`stillInGame` filter on `PlayerExpr.you`. -/
theorem evalValue_meleeBonus_departed (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) (hdep : g.stillInGame env.controller = false) :
    EvalExpr.evalValue g env KeywordAbility.meleeBonusExpr = 0 := by
  unfold EvalExpr.evalValue
  rw [evalValueWith_meleeBonus EvalExpr.fullOps g env hlb, hdep]
  rfl

/-- CR 702.121a: The evaluated Melee bonus is always non-negative (`≥ 0`). -/
theorem evalValueWith_meleeBonus_nonneg (ops : EvalExpr.CharacteristicOps) (g : Game) (env : EvalEnv)
    (hlb : env.lookBackState? = none) :
    0 ≤ EvalExpr.evalValueWith ops g env KeywordAbility.meleeBonusExpr := by
  rw [evalValueWith_meleeBonus ops g env hlb]
  split
  · exact Int.natCast_nonneg _
  · exact Int.le_refl 0

/-! ### 8. CR 702.121a–b / CR 113.7a / CR 400.7 / CR 506.4 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 700.7 / CR 702.26b — Trigger Resolution (`execInstallEffect`, `pumpPermanent`), Lock-In, Layer 7c–7d & Cleanup Expiry -/

/-- CR 702.121a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`, `env.sourceId = some sid`,
and `g.findLiveSourceObject? sid = some src`, `resolveLiveObjects g env .this = #[src]`. -/
theorem resolveLiveObjects_this_live_ml (g : Game) (env : EvalEnv) (sid : ObjectId)
    (src : GameObject) (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hlive : g.findLiveSourceObject? sid = some src) :
    resolveLiveObjects g env .this = #[src] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[src]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp [hlki, hlb, hsid, hlive, ObjectView.live?]

/-- CR 400.7 / CR 702.121a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.sourceId = some sid`, and `g.findLiveSourceObject? sid = none` (the creature has left the
battlefield so only LKI exists), `resolveLiveObjects g env .this = #[]`. -/
theorem resolveLiveObjects_this_departed_ml (g : Game) (env : EvalEnv) (sid : ObjectId)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hsid : env.sourceId = some sid) (hnone : g.findLiveSourceObject? sid = none) :
    resolveLiveObjects g env .this = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .this).filterMap ObjectView.live? = #[]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp only [hlki, hlb, hsid, hnone, Option.getD_none, Array.find?_empty, Option.map_none]
  cases env.lkiOf? sid with
  | some _ => rfl
  | none =>
    cases g.lastKnownBefore? sid with
    | some _ => rfl
    | none =>
      cases env.sourceSnapshot with
      | some _ => rfl
      | none => rfl

/-- CR 702.121a: The instruction body of `meleeTrigger` is
`.installEffect (.applyContinuous .untilEndOfTurn .this (.modifyPT meleeBonusExpr meleeBonusExpr))`. -/
theorem meleeTrigger_body_eq :
    KeywordAbility.meleeTrigger.effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .this
        (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)) := rfl

private theorem meleeBonusExpr_ne_const_two :
    KeywordAbility.meleeBonusExpr ≠ .const 2 := by
  intro h
  cases h

/-- CR 702.121a / CR 113.7a / CR 506.4 / CR 611.2a,c / CR 700.7: Resolving
`meleeTrigger`'s `InstallEffectOp` when the source creature `src` is live and phased in on the
battlefield (`src.isOnBattlefield = true`, with no trigger-LKI override for `sid`) evaluates
`opponentsAttackedThisCombat ctx.controller` once on resolution inside a single batch, executes
`pumpPermanent cur val val` (locking the computed `val` into `ContinuousEffectSpec.pump cur.id val val`),
and returns `succeeded = true`—with NO check that `src` still has Melee, any abilities, creature
type, or attacking status (CR 113.7a / 506.4 / 700.7). -/
theorem execInstallEffect_melee_live (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hbf : src.isOnBattlefield = true) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
        match g'.findObject? src.id with
        | some cur =>
          if cur.isOnBattlefield then
            let val := if g'.stillInGame ctx.controller then
              Int.ofNat (g'.opponentsAttackedThisCombat ctx.controller)
            else 0
            g'.pumpPermanent cur val val
          else g'
        | none => g'),
       some { objects := #[src.id], movedCount := 1, succeeded := true }) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvCtrl : (interpEnv g ctx).controller = ctx.controller := rfl
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_ml g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  have hfilt : (#[src] : Array GameObject).filter (·.isOnBattlefield) = #[src] := by
    simp [hbf]
  rw [execInstallEffect_applyContinuous_modifyPT_untilEndOfTurn_this_expr g ctx
    KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr
    (Or.inl meleeBonusExpr_ne_const_two)]
  dsimp only
  rw [hres, hfilt]
  have hemp : (#[src] : Array GameObject).isEmpty = false := rfl
  have hsz : (#[src] : Array GameObject).size = 1 := rfl
  have hmap : (#[src] : Array GameObject).map (·.id) = #[src.id] := by simp
  have hgt : ¬ (1 > 1) := by decide
  rw [hemp, hsz, hmap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, hgt]
  have hfn :
      (fun g' : Game =>
        Array.foldl (fun g' o =>
          match g'.findObject? o.id with
          | some cur =>
            if cur.isOnBattlefield = true then
              g'.pumpPermanent cur
                (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
                  g' (interpEnv g ctx) KeywordAbility.meleeBonusExpr)
                (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
                  g' (interpEnv g ctx) KeywordAbility.meleeBonusExpr)
            else g'
          | none => g') g' #[src] 0 1) =
      (fun g' : Game =>
        match g'.findObject? src.id with
        | some cur =>
          if cur.isOnBattlefield = true then
            let val := if g'.stillInGame ctx.controller then
              Int.ofNat (g'.opponentsAttackedThisCombat ctx.controller)
            else 0
            g'.pumpPermanent cur val val
          else g'
        | none => g') := by
    funext g'
    change (match g'.findObject? src.id with
      | some cur =>
        if cur.isOnBattlefield = true then
          g'.pumpPermanent cur
            (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
              g' (interpEnv g ctx) KeywordAbility.meleeBonusExpr)
            (EvalExpr.evalValueWith { EvalExpr.fullOps with candidateView? := some (.live cur) }
              g' (interpEnv g ctx) KeywordAbility.meleeBonusExpr)
        else g'
      | none => g') = _
    cases hfind : g'.findObject? src.id with
    | none => rfl
    | some cur =>
      by_cases hcur : cur.isOnBattlefield = true
      · simp only [hcur, ↓reduceIte]
        rw [evalValueWith_meleeBonus _ g' (interpEnv g ctx) hEnvLb, hEnvCtrl]
      · simp only [hcur, Bool.false_eq_true, ↓reduceIte]
  exact congrArg (fun f => (g.withBatch (some (interpCause g ctx)) f,
    (some { objects := #[src.id], movedCount := 1, succeeded := true } : Option StepOutcome))) hfn

/-- CR 400.7 / CR 702.121a: Resolving `meleeTrigger`'s `InstallEffectOp` when the source creature
has left the battlefield (`g.findLiveSourceObject? sid = none`) installs NO continuous effect
(`activeEffects` unchanged) and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_melee_departed (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hnone : g.findLiveSourceObject? sid = none) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[] :=
    resolveLiveObjects_this_departed_ml g (interpEnv g ctx) sid hEnvLki hEnvLb hEnvSid hnone
  rw [execInstallEffect_applyContinuous_modifyPT_untilEndOfTurn_this_expr g ctx
    KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr
    (Or.inl meleeBonusExpr_ne_const_two)]
  simp [hres]

/-- CR 400.7 / CR 702.26b / CR 702.121a: Resolving `meleeTrigger`'s `InstallEffectOp` when the
source creature is no longer phased in on the battlefield (`src.isOnBattlefield = false`, covering
both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) installs NO
continuous effect and logs `"The source is no longer in play"`. -/
theorem execInstallEffect_melee_not_on_battlefield (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (src : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hlive : g.findLiveSourceObject? sid = some src)
    (hnotBf : src.isOnBattlefield = false) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .this
          (.modifyPT KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr)) =
      (g.logMsg "The source is no longer in play", none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvSid : (interpEnv g ctx).sourceId = some sid := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsid]
  have hres : resolveLiveObjects g (interpEnv g ctx) .this = #[src] :=
    resolveLiveObjects_this_live_ml g (interpEnv g ctx) sid src hEnvLki hEnvLb hEnvSid hlive
  rw [execInstallEffect_applyContinuous_modifyPT_untilEndOfTurn_this_expr g ctx
    KeywordAbility.meleeBonusExpr KeywordAbility.meleeBonusExpr
    (Or.inl meleeBonusExpr_ne_const_two)]
  simp [hres, hnotBf]

/-- CR 702.121a / CR 611.2a,c / CR 613.4c: `Game.pumpPermanent o (Int.ofNat delta) (Int.ofNat delta)`
(with default `trample := false`) creates `ContinuousEffectSpec.pump o.id (Int.ofNat delta) (Int.ofNat delta)`
with the concrete resolution-time bonus locked in and logs the `+delta/+delta until end of turn` message. -/
theorem pumpPermanent_melee_eq (g : Game) (o : GameObject) (delta : Nat) :
    g.pumpPermanent o (Int.ofNat delta) (Int.ofNat delta) =
      let g1 := g.createEffect (.pump o.id (Int.ofNat delta) (Int.ofNat delta))
      g1.logMsg s!"{g1.name o} gets {signedStat (Int.ofNat delta)}/{signedStat (Int.ofNat delta)} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.121a / CR 611.2a: Applying
`ContinuousEffectEvent.created eid (.pump oid (Int.ofNat delta) (Int.ofNat delta))` pushes
`(eid, .pump oid (Int.ofNat delta) (Int.ofNat delta))` onto `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_meleePump (g : Game) (eid : EffectId)
    (oid : ObjectId) (delta : Nat) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid (Int.ofNat delta) (Int.ofNat delta)))).activeEffects =
      g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) := rfl

/-- CR 611.2c / CR 702.121a: An `.objects #[oid]` continuous effect scope matches `o` iff
`oid == o.id` (completely independent of controller, creature type, keywords, or combat status). -/
theorem scopeMatches_objects_singleton_ml (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId_ml oid o.id

/-- CR 611.2a / CR 702.121a: `EffectDuration.untilEndOfTurn` is always active while present in
`g.activeEffects`. -/
theorem durationActive_untilEndOfTurn_ml (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

/-- CR 702.121a / CR 613.4c: Pushing a Melee `+delta/+delta` pump effect onto `g.activeEffects`
sets `layerSummary.hasPtModify := true` and leaves every other `LayerSummary` flag unchanged. -/
theorem layerSummary_push_meleePump (g : Game) (eid : EffectId) (oid : ObjectId) (delta : Nat) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) }).layerSummary =
      { g.layerSummary with hasPtModify := true } :=
  TriggerCombatShared.layerSummary_push_pump g eid oid (Int.ofNat delta) (Int.ofNat delta)

/-- CR 613.4c: LKI snapshots always have `pumpOf = (0, 0)`. -/
theorem pumpOf_lkiSnapshot_ml (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  simp [hlki]

private theorem layerSummary_hasPtModify_of_mem_meleePump (g : Game) (eid : EffectId)
    (oid : ObjectId) (delta : Nat)
    (hmem : (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [TriggerCombatShared.layerSummary_eq_foldl, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)) ∈ xs →
      (xs.foldl (fun acc (_, s) => TriggerCombatShared.layerSummaryStep acc s) ls).hasPtModify = true from
    this g.activeEffects.toList {} hmemL
  have hkeep : ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      ls.hasPtModify = true →
      (xs.foldl (fun acc (_, s) => TriggerCombatShared.layerSummaryStep acc s) ls).hasPtModify = true := by
    intro xs
    induction xs with
    | nil => intro ls h; exact h
    | cons p rest ih =>
      intro ls h
      simp only [List.foldl_cons]
      exact ih _ (TriggerCombatShared.layerSummaryStep_hasPtModify_mono ls p.2 h)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro ls h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hkeep rest _ rfl
    · exact ih _ hrest

/-- CR 702.121a / CR 613.4c: A single active Melee `+delta/+delta` pump on `o.id` contributes
exactly `(Int.ofNat delta, Int.ofNat delta)` to `g.pumpOf o`. -/
theorem pumpOf_singleton_melee_self (g : Game) (eid : EffectId) (o : GameObject) (delta : Nat)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat delta) (Int.ofNat delta))]) :
    g.pumpOf o = (Int.ofNat delta, Int.ofNat delta) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_meleePump g eid o.id delta (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_ml, durationActive_untilEndOfTurn_ml]

/-- CR 702.121a / CR 613.4c: A single active Melee `+delta/+delta` pump on `oid` contributes
`(0, 0)` to any other creature `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_singleton_melee_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o' : GameObject) (delta : Nat) (hne : oid ≠ o'.id)
    (heff : g.activeEffects = #[(eid, .pump oid (Int.ofNat delta) (Int.ofNat delta))]) :
    g.pumpOf o' = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o'.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_ml,
      durationActive_untilEndOfTurn_ml, beq_false_of_ne hne]

/-- CR 702.121a / CR 613.4c: A resolved Melee trigger with `0` directly attacked opponents (e.g.,
attacking only planeswalkers or battles) yields `(0, 0)`. -/
theorem pumpOf_singleton_melee_zero (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id 0 0)]) :
    g.pumpOf o = (0, 0) := by
  simpa using pumpOf_singleton_melee_self g eid o 0 hnotLki heff

/-- CR 702.121b / CR 613.4c: Multiple resolved Melee triggers `es : Array (EffectId × Nat)` on
`oid` (each storing its resolution-time bonus `delta_i`) accumulate additively into
`(Int.ofNat sum, Int.ofNat sum)` on `o` when `o.id = oid`, and `(0, 0)` on any other object `o'`
with `o'.id ≠ oid`. -/
theorem pumpOf_melee_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (es : Array (EffectId × Nat)) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = es.map fun (eid, delta) =>
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta))) :
    g.pumpOf o =
      if oid == o.id then
        let total := Int.ofNat (es.foldl (fun acc (_, delta) => acc + delta) 0)
        (total, total)
      else (0, 0) := by
  by_cases hemp : es.isEmpty = true
  · have hnil : es = #[] := Array.isEmpty_iff.mp hemp
    have hact : g.activeEffects = #[] := by simp [heff, hnil]
    have hnoPt : g.layerSummary.hasPtModify = false := by
      rw [TriggerCombatShared.layerSummary_eq_foldl, hact]; rfl
    unfold pumpOf
    simp [hnotLki, hnoPt, hnil]
  · have hne : es.size > 0 := by
      cases hsz : es.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) hemp
      | succ _ => exact Nat.zero_lt_succ _
    have hmem0 : (es[0].1, ContinuousEffectSpec.pump oid (Int.ofNat es[0].2) (Int.ofNat es[0].2)) ∈
        g.activeEffects := by
      rw [heff]
      exact Array.mem_map.mpr ⟨es[0], Array.getElem_mem hne, rfl⟩
    have hpt : g.layerSummary.hasPtModify = true :=
      layerSummary_hasPtModify_of_mem_meleePump g es[0].1 oid es[0].2 hmem0
    unfold pumpOf
    simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
    rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List (EffectId × Nat)) (ap atg : Int) (accN : Nat),
        xs.foldl (fun (acc : Int × Int) (p : EffectId × Nat) =>
          if g.scopeMatches (.objects #[oid]) o (eid? := some p.1) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (acc.1 + Int.ofNat p.2, acc.2 + Int.ofNat p.2)
          else acc) (ap, atg) =
        if oid == o.id then
          let delta := Int.ofNat (xs.foldl (fun a (_, n) => a + n) accN) - Int.ofNat accN
          (ap + delta, atg + delta)
        else (ap, atg) by
      have h := this es.toList 0 0 0
      simpa [ContinuousEffectSpec.pump] using h
    intro xs
    induction xs with
    | nil =>
      intro ap atg accN
      split <;> simp
    | cons p rest ih =>
      intro ap atg accN
      rw [List.foldl_cons, List.foldl_cons]
      have hstep :
          (if g.scopeMatches (.objects #[oid]) o (eid? := some p.1) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (ap + Int.ofNat p.2, atg + Int.ofNat p.2)
           else (ap, atg)) =
          if oid == o.id then (ap + Int.ofNat p.2, atg + Int.ofNat p.2) else (ap, atg) := by
        simp [scopeMatches_objects_singleton_ml, durationActive_untilEndOfTurn_ml]
      rw [hstep]
      cases hEq : (oid == o.id) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih ap atg (accN + p.2)
        simpa [hEq] using hrec
      | true =>
        simp only [↓reduceIte]
        have hrec := ih (ap + Int.ofNat p.2) (atg + Int.ofNat p.2) (accN + p.2)
        simp only [hEq, ↓reduceIte] at hrec
        rw [hrec]
        have hadd : Int.ofNat (accN + p.2) = Int.ofNat accN + Int.ofNat p.2 := Int.natCast_add accN p.2
        rw [hadd]
        exact Prod.ext (by omega) (by omega)

/-- CR 702.121a / CR 611.2c (Lock-in invariance): Once one or more Melee triggers have resolved
and installed their frozen `.pump oid (Int.ofNat delta_i) (Int.ofNat delta_i)` effects in
`activeEffects`, ANY subsequent combat, board, player, or event-journal changes preserving
`activeEffects` and `o₁.id = o₂.id` leave the Melee P/T bonus identically unchanged
(`g₁.pumpOf o₁ = g₂.pumpOf o₂`). -/
theorem pumpOf_melee_locked_in_combat_invariance (g₁ g₂ : Game) (oid : ObjectId)
    (o₁ o₂ : GameObject) (es : Array (EffectId × Nat))
    (hid : o₁.id = o₂.id)
    (hnotLki1 : o₁.isLkiSnapshot = false) (hnotLki2 : o₂.isLkiSnapshot = false)
    (heff1 : g₁.activeEffects = es.map fun (eid, delta) =>
      (eid, ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)))
    (heff2 : g₂.activeEffects = g₁.activeEffects) :
    g₁.pumpOf o₁ = g₂.pumpOf o₂ := by
  rw [pumpOf_melee_multi g₁ oid o₁ es hnotLki1 heff1,
    pumpOf_melee_multi g₂ oid o₂ es hnotLki2 (heff2.trans heff1), hid]

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects), so appending a Melee pump effect
leaves their `pumpOf` and `switchCnt` evaluations unchanged. -/
def isEotObjectPtOrSwitchEffectMl : ContinuousEffectSpec → Bool :=
  TriggerCombatShared.isEotObjectPtOrSwitchEffect

/-- CR 702.121a–b / CR 613.4c: Pushing a Melee `+delta/+delta` pump onto any `g` whose existing
active effects are object-locked until-end-of-turn P/T-modify or P/T-switch effects adds exactly
`(Int.ofNat delta, Int.ofNat delta)` to `g.pumpOf o` when `o.id = oid` and `(0, 0)` otherwise. -/
theorem pumpOf_push_melee_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (delta : Nat) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectMl p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid (Int.ofNat delta) (Int.ofNat delta)) }
    g'.pumpOf o =
      if oid == o.id then
        ((g.pumpOf o).1 + Int.ofNat delta, (g.pumpOf o).2 + Int.ofNat delta)
      else g.pumpOf o :=
  TriggerCombatShared.pumpOf_push_eotPump_of_ptOrSwitch g eid oid o (Int.ofNat delta) (Int.ofNat delta)
    hnotLki honly

/-- CR 702.121a–b / CR 613.4c–d: Full Layer 7a–7d P/T evaluation (`snapshotPT`, `power`, `toughness`)
on a clean face-up creature `o` under any combination of object-locked until-end-of-turn Melee
pumps and `switchCnt` Layer 7d `.ptSwitch` effects on `o.id`: Layer 7c adds `g.pumpOf o` BEFORE
Layer 7d switches P/T. -/
theorem snapshotPT_melee_layer7c_7d (g : Game) (o : GameObject)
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
      (src.attachedTo == some o.id → src.status.hone = 0) ∧
      src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectMl p.2 = true) :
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

/-- CR 702.121a / CR 514.2: A Melee pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_melee (oid : ObjectId) (delta : Nat) :
    (ContinuousEffectSpec.pump oid (Int.ofNat delta) (Int.ofNat delta)).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.121a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_ml :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.121a: `effectEndsAtCleanup` classifies every Melee pump as expiring during
the cleanup step. -/
theorem effectEndsAtCleanup_meleePump (oid : ObjectId) (delta : Nat) :
    effectEndsAtCleanup (.pump oid (Int.ofNat delta) (Int.ofNat delta)) = true := rfl

/-- CR 514.2 / CR 702.121a: `effectObject?` recovers `some oid` for every Melee pump on `oid`. -/
theorem effectObject?_meleePump (oid : ObjectId) (delta : Nat) :
    effectObject? (.pump oid (Int.ofNat delta) (Int.ofNat delta)) = some oid := rfl

/-- CR 514.2 / CR 702.121a: Every Melee pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects` and global `expireMatching`. -/
theorem cleanupExpirePreds_meleePump (o : GameObject) (delta : Nat) :
    let e := ContinuousEffectSpec.pump o.id (Int.ofNat delta) (Int.ofNat delta)
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_meleePump, effectObject?_meleePump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.121a: Expiring `eid` on a state whose sole active effect is a Melee pump
`(eid, .pump o.id (Int.ofNat delta) (Int.ofNat delta))` empties `activeEffects` and restores
`pumpOf o` to `(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_meleePump_restores (g : Game) (eid : EffectId)
    (o : GameObject) (delta : Nat)
    (heff : g.activeEffects = #[(eid, .pump o.id (Int.ofNat delta) (Int.ofNat delta))]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat delta) (Int.ofNat delta))))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat delta) (Int.ofNat delta))))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id (Int.ofNat delta) (Int.ofNat delta))))).layerSummary.hasPtModify = false := by
    rw [TriggerCombatShared.layerSummary_eq_foldl, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
