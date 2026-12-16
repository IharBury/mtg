import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.RulesExaltedLayer6
import Mtg.Engine.Proofs.RulesTriggerCombatShared

/-!
# CR 702.83 Exalted Trigger-Matching, Combat, Resolution, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesExalted`)

Re-exports `Mtg.Engine.Proofs.RulesExaltedLayer6` (CR 702.83a AST / `SimpleKeyword.exalted`
metadata & parsing / `KeywordTag` matching / `KeywordAbility.expand` producing `exaltedTrigger` /
Layer-3 text-change invariance, CR 113.2c cumulative keyword multiplicity &
`expandedKeywordTriggers` bijection with `exaltedCount`, CR 122.1b / 613.7c cumulative exalted
keyword counters, and CR 613.1f Layer-6 / LKI / face-down / snapshot consistency) and proves the
full CR 702.83a–b runtime trigger, combat, resolution, lock-in, Layer 7c–7d P/T, and cleanup
semantics (`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`, `Game/Turns.lean`,
`Game/State/ZoneReducers.lean`, `Game/Interpreter/InstallEffect.lean`, `Game/Pumps.lean`,
`Game/Layers/Layer7.lean`, `Game/Layers/Layer13.lean`, `Game/Event/Specs.lean`):

- **CR 702.83a–b / CR 109.5 / CR 506.3 / CR 506.4 / CR 506.5 / CR 508.1m / CR 508.3a /
  CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening, `BatchEventMask`,
  predicate evaluation, and `"attacks alone"` pattern matching)**:
  - `exaltedTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), attack-trigger (`isAttackTrigger = true`,
    CR 508.3a / 603.2d) atomic pattern
    `.attacks (.all #[.hasType .creature, .controlledBy .you]) .any true`, with
    `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a:
    creatures put onto the battlefield attacking without being declared as attackers never trigger
    Exalted), `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers`
    (CR 509.3c), `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4) never pass
    the batch mask.
  - Exact `evalTriggerPred` reduction of `exaltedAttackerPred`
    (`.all #[.hasType .creature, .controlledBy .you]`): evaluates to
    `g.isCreature target && g.controlledBy target srcCtrl && g.stillInGame srcCtrl` for both
    `matchCtx? = none` and `some mc`, with no requirement that `src` itself be a creature or equal
    to `target` (covering noncreature permanents with Exalted as well as an Exalted creature
    attacking alone).
  - `applyBatchGrouping .perOccurrence` identity (CR 603.2c) and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `exaltedPattern`:
    - Fires once on a singleton `attackersDeclared` event (`decls = #[(atkSnap, tgt)]`) whenever
      the sole declared attacker is a creature controlled by living `srcCtrl` and is the unique
      live attacking creature on the battlefield (`allAttacking.size = 1`), across arbitrary
      `AttackTarget` values (player, planeswalker, or battle, CR 506.3), binding
      `cause = some aObj` and `groupSourceId? = some aObj.id` (CR 702.83a–b / 506.5 / 603.2c).
    - Returns `#[]` on empty declarations (`decls = #[]`), multi-attacker declarations
      (`decls.size ≠ 1`, CR 702.83b / 506.5), non-unique live attacking creatures
      (`allAttacking.size ≠ 1`), attackers not controlled by `srcCtrl` (CR 109.5 / 702.83a),
      departed controllers (`stillInGame srcCtrl = false`), noncreature attackers (CR 702.83a),
      entering-attacking `becameAttacking` events (CR 508.3a), and all non-attack events.
    - Every singleton `attackersDeclared` event produces at most `1` hit per Exalted instance
      (`size ≤ 1`), every emitted hit is sound, and across any batch the total hit count equals
      the sum of per-event hits.
- **CR 702.83a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 506.5 / CR 508.1m / CR 508.3a / CR 508.4 /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, trigger
  doubling, departed-player filtering & combat reducers)**:
  - `exaltedTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4 — no intervening-if, so another
    creature entering attacking later or the attacker leaving combat does not cancel an
    already-triggered Exalted ability per CR 506.5 / 603.4).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`, CR 508.3a / 603.2d) DO
    add `≥ extra` copies when a declared attacker matches; damage-only doublers (`.dealtDamage ..`)
    contribute `0` extra copies; event-agnostic permanent doublers (`evPat? = none`) and active
    `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents (and every member satisfies
    `isOnBattlefield = true`), and `applyCombatEvent` reducers for `.attackersDeclared`
    (CR 508.1m), `.becameAttacking` (CR 508.4), and `.removedFromCombat` (CR 506.4).
- **CR 702.83a / CR 113.2c / CR 113.7a / CR 400.7 / CR 506.4 / CR 506.5 / CR 514.2 /
  CR 603.4 / CR 611.2a,c / CR 613.4c–d / CR 700.7 / CR 702.26b (Resolution `execInstallEffect`,
  CR 611.2c lock-in, Layer 7c `+1/+1`, Layer 7d P/T switch & cleanup expiry)**:
  - Exact `execInstallEffect` reduction on `exaltedTrigger.effect.body`: when the lone attacking
    creature `atk` (bound in `ctx.triggerSubjectId = some atkId`) is live and phased in on the
    battlefield (`atk.isOnBattlefield = true`), executes `pumpPermanent cur 1 1` inside a single
    batch and returns `succeeded = true`—without re-checking whether the Exalted source is still
    on the battlefield or retains Exalted (CR 113.7a), whether another creature entered attacking
    (CR 506.5 / 603.4), or whether `atk` was removed from combat (CR 506.4) or ceased to be a
    creature (CR 700.7); when `atk` has left the battlefield
    (CR 400.7) or phased out (CR 702.26b), returns `(g, none)` cleanly without falling back to
    `ctx.sourceId`.
  - Exact Layer 7c `Game.pumpOf` theorems: `(1, 1)` on `o.id = oid`, `(0, 0)` on `o'.id ≠ oid`,
    additive `(Int.ofNat es.size, Int.ofNat es.size)` accumulation across `es.size` resolved
    Exalted triggers (from multiple cumulative instances on one permanent per CR 113.2c and/or
    multiple permanents with Exalted per CR 702.83a), and incremental additivity onto existing
    object-locked until-EOT P/T or switch effects.
  - Explicit **CR 611.2c lock-in invariance** (`pumpOf_exalted_locked_in_combat_invariance`): once
    installed in `activeEffects`, changing combat status on any object (such as removing the
    pumped creature from combat or adding another attacking creature) does not change its `+1/+1`
    bonus.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `power` / `toughness` theorems (Layer 7c `+1/+1`
    applied BEFORE Layer 7d P/T switch per CR 613.4c–d).
  - CR 514.2 cleanup expiry (`endsAtCleanup`, `effectEndsAtCleanup`, `effectObject?`,
    `cleanupExpirePreds_exaltedPump`, and
    `applyContinuousEffectEvent_expired_exaltedPump_restores`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdEx : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqPlayerIdEx : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk idx => exact beq_self_eq_true idx

private local instance instLawfulBEqEffectIdEx : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private theorem forIn_list_foldl_id_ex {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_ex {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_ex arr.toList init f

private theorem foldl_push_eq_append_map_ex {α β : Type} (xs : Array α) (init : Array β)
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

private theorem array_singleton_contains_objId_ex (a b : ObjectId) :
    (#[a] : Array ObjectId).contains b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  unfold Array.contains
  rw [← Array.any_toList]
  simp only [List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq]
  exact eq_comm

namespace Game

/-! ### 5. CR 702.83a–b / CR 109.5 / CR 506.3 / CR 506.4 / CR 506.5 / CR 508.1m / CR 508.3a / CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask, Predicate Evaluation & `"Attacks Alone"` Pattern Matching -/

/-- CR 702.83a–b / CR 603.2: `exaltedTrigger.pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(KeywordAbility.exaltedPattern, #[])`. -/
theorem exaltedTrigger_flattenDisjuncts :
    KeywordAbility.exaltedTrigger.pattern.flattenDisjuncts =
      #[(KeywordAbility.exaltedPattern, #[])] := rfl

/-- CR 702.83a–b / CR 603.2: `exaltedTrigger.pattern.flattenOr` yields the singleton
`#[KeywordAbility.exaltedPattern]`. -/
theorem exaltedTrigger_flattenOr :
    KeywordAbility.exaltedTrigger.pattern.flattenOr =
      #[KeywordAbility.exaltedPattern] := rfl

/-- CR 702.83a–b / CR 508.3a / CR 603.2 / CR 603.10: `exaltedPattern` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem exalted_pattern_flags :
    KeywordAbility.exaltedPattern.usesLookBack = false ∧
    KeywordAbility.exaltedPattern.isAttackTrigger = true ∧
    KeywordAbility.exaltedPattern.outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

private theorem foldArrayAttach_eq_init_ex {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

/-- CR 702.83a: `exaltedTrigger` does not reference `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_exalted :
    triggerUsesEventAmount KeywordAbility.exaltedTrigger = false := by
  unfold triggerUsesEventAmount KeywordAbility.exaltedTrigger KeywordAbility.exaltedBody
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
  change f.foldEffect false { body := Instruction.pumpFixed .triggerSubject 1 1 } = false
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_ex ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_ex ef TargetSpec.none.crossSlotConstraints false _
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
  have hobj : ef.foldObjectExpr false .triggerSubject = false := by
    rw [ExprFold.foldObjectExpr.eq_def]
    rfl
  have hmod : f.foldContinuousModification false (.modifyPT (.const 1) (.const 1)) = false := by
    rw [AstFold.foldContinuousModification.eq_def]
    dsimp only [AstFold.foldContinuousModificationLeaf, f]
    have hv1 : ef.foldValueExpr false (.const 1) = false := by
      rw [ExprFold.foldValueExpr.eq_def]; rfl
    change (if ef.foldValueExpr false (.const 1) = true then ef.foldValueExpr false (.const 1)
      else ef.foldValueExpr (ef.foldValueExpr false (.const 1)) (.const 1)) = false
    rw [hv1]
    simpa using hv1
  have hinstr : f.foldInstruction false (Instruction.pumpFixed .triggerSubject 1 1) = false := by
    unfold Instruction.pumpFixed
    rw [AstFold.foldInstruction.eq_def]
    change f.foldInstallEffectOp false
      (.applyContinuous .untilEndOfTurn .triggerSubject (.modifyPT (.const 1) (.const 1))) = false
    rw [AstFold.foldInstallEffectOp.eq_def]
    have hdur : ef.foldDurationExpr false .untilEndOfTurn = false := by
      rw [ExprFold.foldDurationExpr.eq_def]
    change (let acc := ef.foldDurationExpr false .untilEndOfTurn
      let acc := if acc = true then acc else ef.foldObjectExpr acc .triggerSubject
      if acc = true then acc else f.foldContinuousModification acc (.modifyPT (.const 1) (.const 1))) = false
    dsimp only
    rw [hdur]
    simp only [Bool.false_eq_true, ↓reduceIte, hobj, hmod]
  rw [AstFold.foldEffect.eq_def]
  change (let acc := f.foldTargetSpec false TargetSpec.none
    if acc = true then acc
    else f.foldInstruction acc (Instruction.pumpFixed .triggerSubject 1 1)) = false
  dsimp only
  rw [hts]
  simpa using hinstr

/-- CR 702.83a / CR 508.1m: `patternCouldMatchMask` for `exaltedPattern` checks `m.hasAttack`. -/
theorem patternCouldMatchMask_exalted (m : BatchEventMask) :
    patternCouldMatchMask m KeywordAbility.exaltedPattern = m.hasAttack := rfl

/-- CR 702.83a / CR 508.1m: A singleton `GameEvent.attackersDeclared` batch sets `hasAttack = true`
and passes `patternCouldMatchMask` for Exalted. -/
theorem batchEventMask_ofBatch_attackersDeclared_ex (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.attackersDeclared turn p decls cause] hcl
    m.hasAttack = true ∧
    patternCouldMatchMask m KeywordAbility.exaltedPattern = true :=
  ⟨rfl, rfl⟩

/-- CR 508.3a / CR 702.83a: A singleton `GameEvent.becameAttacking` batch (entering the
battlefield attacking without being declared as an attacker) leaves `hasAttack = false` and never
passes `patternCouldMatchMask` for Exalted. -/
theorem batchEventMask_ofBatch_becameAttacking_no_exalted (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m KeywordAbility.exaltedPattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.83a: A singleton `GameEvent.blockersDeclared` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Exalted. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_exalted (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m KeywordAbility.exaltedPattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.83a: A singleton `GameEvent.becameBlocked` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Exalted. -/
theorem batchEventMask_ofBatch_becameBlocked_no_exalted (turn : Nat) (eo : EventObject)
    (blks : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m KeywordAbility.exaltedPattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.3c / CR 702.83a: A singleton `addedBlockers` batch leaves `hasAttack = false` and never
passes `patternCouldMatchMask` for Exalted. -/
theorem batchEventMask_ofBatch_addedBlockers_no_exalted (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m KeywordAbility.exaltedPattern = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.83a: A singleton `GameEvent.remainedUnblocked` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Exalted. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_exalted (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m KeywordAbility.exaltedPattern = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.83a: A singleton `GameEvent.removedFromCombat` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Exalted. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_exalted (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.removedFromCombat turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m KeywordAbility.exaltedPattern = false :=
  ⟨rfl, rfl⟩

private def maskAddRuleSpecEx (m : BatchEventMask) : RulesEvent → BatchEventMask
  | .zone z =>
    match z with
    | .created obj _ =>
      if obj.zone == .battlefield && !obj.phasedOut then
        { m with hasZoneEnter := true, hasCreate := true, hasZoneMove := true }
      else m
    | .moved before _ fromZ toZ verb _ _ _ _ =>
      let isEnter := fromZ != .battlefield && toZ == .battlefield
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
    | .tapped _ _ => { m with hasTap := true }
    | .untapped _ => { m with hasUntap := true }
    | .transformed _ _ => { m with hasTransform := true }
    | .exerted _ _ => { m with hasExert := true }
    | .connived _ _ => { m with hasConnive := true }
    | .evolved _ _ => { m with hasEvolve := true }
    | .trained _ _ => { m with hasTrain := true }
    | .exploited _ _ _ => { m with hasExploit := true }
    | .phasedOut _ _ => { m with hasPhaseOut := true }
    | .unattached _ _ => { m with hasUnattach := true }
    | .attached _ host (some prev) => if prev != host then { m with hasUnattach := true } else m
    | .designation .. => { m with hasDesignation := true }
    | .counters .. => { m with hasCounters := true }
    | .turnedFaceUp _ => { m with hasTurnedFaceUp := true }
    | .doorChanged .. => { m with hasDoorChange := true }
    | _ => m
  | .combat (.attackersDeclared _ _) => { m with hasAttack := true }
  | .combat (.remainedUnblocked _) => { m with hasRemainedUnblocked := true }
  | .combat (.blockersDeclared _ _) => { m with hasBlock := true }
  | .combat (.becameBlocked _ _) => { m with hasBecameBlocked := true }
  | .combat (.addedBlockers _ _ _ _) => { m with hasAddedBlockers := true }
  | .combat _ => m
  | .damage (.dealt _) => { m with hasDamage := true }
  | .damage _ => m
  | .life (.gained _ _) => { m with hasLifeGain := true }
  | .life (.lost _ _ _ _) => { m with hasLifeLoss := true }
  | .cast (.spellCast _ _ _) => { m with hasCast := true, hasTarget := true }
  | .cast (.abilityActivated _ _ _ _) => { m with hasActivate := true, hasTarget := true }
  | .cast (.targeted _ _ _ _) => { m with hasTarget := true }
  | .cast _ => m
  | .player (.lost _ _) => { m with hasPlayerLost := true, hasPlayerAction := true }
  | .player (.scried ..) | .player (.surveilled ..) | .player (.proliferated ..)
  | .player (.ringTempted ..) | .player (.manaAdded ..) | .player (.facedDilemma ..)
  | .player (.randomAction ..) | .player (.searched ..) | .player (.bent ..)
  | .player (.committedCrime ..) | .player (.becameMonarch ..) | .player (.coinFlipped ..)
  | .player (.manifestedDread ..) =>
    { m with hasPlayerAction := true }
  | .player (.manaSpent ..) => { m with hasManaSpent := true }
  | .player _ => m
  | .turn (.stepBegan _ _) => { m with hasStep := true }
  | .turn _ => m
  | .stackObject (.resolved ..) => { m with hasStackResolve := true }
  | .stackObject (.copied ..) => { m with hasCopySpell := true }
  | .stackObject _ => m
  | .triggerQueue (.triggered ..) | .triggerQueue (.putOnStack ..) => { m with hasTriggered := true }
  | .triggerQueue _ => m
  | .continuousEffect _ | .delayedTrigger _ => m

private def maskStepSpecEx (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecEx m r

private theorem maskAddRuleSpecEx_hasAttack (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecEx m r).hasAttack = true ↔
      m.hasAttack = true ∨ ∃ p decls, r = .combat (.attackersDeclared p decls) := by
  cases r with
  | zone z =>
    cases z with
    | created obj _ =>
      dsimp only [maskAddRuleSpecEx]; split <;> simp
    | moved _ _ _ _ _ _ _ _ _ => simp [maskAddRuleSpecEx]
    | ceasedToExist snap =>
      dsimp only [maskAddRuleSpecEx]; split <;> simp
  | permanent p =>
    cases p with
    | attached _ host prev? =>
      cases prev? with
      | none => simp [maskAddRuleSpecEx]
      | some prev => dsimp only [maskAddRuleSpecEx]; split <;> simp
    | _ => simp [maskAddRuleSpecEx]
  | combat c =>
    cases c <;> simp [maskAddRuleSpecEx]
  | damage d => cases d <;> simp [maskAddRuleSpecEx]
  | life l => cases l <;> simp [maskAddRuleSpecEx]
  | cast c => cases c <;> simp [maskAddRuleSpecEx]
  | player p => cases p <;> simp [maskAddRuleSpecEx]
  | turn t => cases t <;> simp [maskAddRuleSpecEx]
  | stackObject s => cases s <;> simp [maskAddRuleSpecEx]
  | triggerQueue t => cases t <;> simp [maskAddRuleSpecEx]
  | continuousEffect _ => simp [maskAddRuleSpecEx]
  | delayedTrigger _ => simp [maskAddRuleSpecEx]

private theorem batchEventMask_ofBatch_eq_foldl_ex (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecEx { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

/-- CR 702.83a / CR 508.1m / CR 508.3a: Across ANY simultaneous batch of events,
`(BatchEventMask.ofBatch batch hcl).hasAttack = true` if and only if `batch` contains at least one
`.rules (.combat (.attackersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasAttack_iff_ex (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
  rw [batchEventMask_ofBatch_eq_foldl_ex]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecEx m).hasAttack = true ↔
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
        (maskStepSpecEx m e).hasAttack = true ↔
          m.hasAttack = true ∨
            ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
      unfold maskStepSpecEx
      have hcnt :
          (if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m).hasAttack =
            m.hasAttack := by
        split <;> rfl
      cases hch : e.change with
      | engine _ =>
        dsimp only
        rw [hcnt]
        simp
      | rules r =>
        dsimp only
        rw [maskAddRuleSpecEx_hasAttack, hcnt]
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

private theorem evalObjectPredFuel_controlledBy_you_ex (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : EvalExpr.HoistedPredCtx) (fuel : Nat)
    (hlb : env.lookBackState? = none) :
    EvalExpr.evalObjectPredFuel ops g env (.live o) (.controlledBy .you) hoist (fuel + 3) =
      (g.controlledBy o env.controller && g.stillInGame env.controller) := by
  have hst : EvalExpr.boardState g env = g := by simp [EvalExpr.boardState, hlb]
  rw [EvalExpr.evalObjectPredFuel.eq_def]
  dsimp only [EvalExpr.viewController?]
  rw [hst]
  unfold Game.controlledBy
  cases hc : g.controllerOf o with
  | none => rfl
  | some ctrl =>
    dsimp only
    rw [EvalExpr.matchesPlayerFilterFuel.eq_def]
    dsimp only [ObjectView.isLive, Bool.not_true, Bool.false_or, PlayerFilter.you]
    rw [hst, EvalExpr.evalPlayerPredFuel.eq_def]
    dsimp only
    rw [hst]
    have hleaf : EvalExpr.evalPlayerPredLeaf ops g env g ctrl PlayerPred.any = true := rfl
    rw [hleaf]
    unfold EvalExpr.matchesPlayerRelation
    cases hctrl : g.stillInGame ctrl with
    | false =>
      by_cases heq : ctrl = env.controller
      · subst heq; simp [hctrl]
      · have hne : (ctrl == env.controller) = false := beq_false_of_ne heq
        have hneOpt : (some ctrl == some env.controller) = false := by
          change (ctrl == env.controller) = false
          exact hne
        simp [hneOpt]
    | true =>
      by_cases heq : ctrl = env.controller
      · subst heq; simp [hctrl]
      · have hne : (ctrl == env.controller) = false := beq_false_of_ne heq
        have hneOpt : (some ctrl == some env.controller) = false := by
          change (ctrl == env.controller) = false
          exact hne
        simp [hne, hneOpt]

private theorem evalObjectPredFuel_hasType_creature_ex (ops : EvalExpr.CharacteristicOps)
    (g : Game) (env : EvalEnv) (o : GameObject) (hoist : EvalExpr.HoistedPredCtx) (fuel : Nat)
    (hlb : env.lookBackState? = none) :
    EvalExpr.evalObjectPredFuel ops g env (.live o) (.hasType .creature) hoist (fuel + 1) =
      g.isCreature o := by
  have hst : EvalExpr.boardState g env = g := by simp [EvalExpr.boardState, hlb]
  rw [EvalExpr.evalObjectPredFuel.eq_def]
  dsimp only [EvalExpr.evalObjectPredLeaf, EvalExpr.viewTypes]
  rw [hst]
  rfl

/-- CR 702.83a / CR 109.5: Evaluating Exalted's attacker predicate
`.all #[.hasType .creature, .controlledBy .you]` in `evalTriggerPred` reduces directly to
`g.isCreature target && g.controlledBy target srcCtrl && g.stillInGame srcCtrl` (for both
`matchCtx? = none` and `some mc`) — independent of whether `src` is a creature or whether
`src.id = target.id`. -/
theorem evalTriggerPred_exaltedAttackerPred (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target KeywordAbility.exaltedAttackerPred triggerSubject? matchCtx? =
      (g.isCreature target && g.controlledBy target srcCtrl && g.stillInGame srcCtrl) := by
  have hall2 : ∀ (f : ObjectPred → Bool) (p1 p2 : ObjectPred),
      (#[p1, p2] : Array ObjectPred).all f = (f p1 && f p2) := by
    intro f p1 p2
    rw [← Array.all_toList]
    simp
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore KeywordAbility.exaltedAttackerPred
    change (#[ObjectPred.hasType .creature, .controlledBy .you] : Array ObjectPred).all _ = _
    rw [hall2,
      evalObjectPredFuel_hasType_creature_ex _ g _ target {} 4094 rfl,
      evalObjectPredFuel_controlledBy_you_ex _ g _ target {} 4092 rfl,
      Bool.and_assoc]
    rfl
  | some mc =>
    unfold evalTriggerPred KeywordAbility.exaltedAttackerPred
    change (#[ObjectPred.hasType .creature, .controlledBy .you] : Array ObjectPred).all _ = _
    rw [hall2,
      evalObjectPredFuel_hasType_creature_ex _ g _ target {} 4094 rfl,
      evalObjectPredFuel_controlledBy_you_ex _ g _ target {} 4092 rfl,
      Bool.and_assoc]
    rfl

/-- CR 603.2c / CR 702.83a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_ex (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.83a–b: `matchAtomicPattern` for `exaltedTrigger` reduces directly to `matchCombatPattern`
on `KeywordAbility.exaltedPattern` with `grouping = .perOccurrence` and `countIntoLk = false`. -/
theorem matchAtomicPattern_exalted_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.exaltedTrigger
        KeywordAbility.exaltedPattern controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.exaltedPattern false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [triggerUsesEventAmount_exalted]
  rfl

/-- Per-event matching payloads produced by `matchCombatPattern` for Exalted's
`.attacks (.all #[.hasType .creature, .controlledBy .you]) .any true` pattern at event index
`eIdx`. -/
private def exaltedAttackHitsAt (post : Game) (src : GameObject) (srcCtrl : PlayerId) (eIdx : Nat)
    (e : GameEvent) : Array TriggerMatchPayload :=
  match e.change with
  | .rules (.combat (.attackersDeclared _ decls)) =>
    let allAttacking := post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)
    let matched : Array (GameObject × AttackTarget) :=
      decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if (post.isCreature aObj && post.controlledBy aObj srcCtrl && post.stillInGame srcCtrl) &&
            (decls.size == 1 && allAttacking.size == 1) then
          some (aObj, tgt)
        else none
    matched.map fun (aObj, tgt) =>
      let lkp := if aObj.id == src.id then some (post.snapshotPower aObj) else none
      let lkt := if aObj.id == src.id then some (post.snapshotToughness aObj) else none
      let defP? := match tgt with | .player d => some d | _ => none
      { eventIdx := eIdx, cause := some aObj, causeController := defP?,
        lastKnownPower := lkp, lastKnownToughness := lkt,
        groupSourceId? := some aObj.id }
  | _ => #[]

private theorem matchCombatPattern_exalted_eq_foldl (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.exaltedPattern false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits eIdx =>
        match batch[eIdx]? with
        | some e => hits ++ exaltedAttackHitsAt post src srcCtrl eIdx e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_ex (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ exaltedAttackHitsAt post src srcCtrl i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [exaltedAttackHitsAt, KeywordAbility.exaltedPattern]
      cases hch : e.change with
      | engine _ =>
        simp
      | rules r =>
        cases r with
        | combat c =>
          cases c with
          | attackersDeclared p decls =>
            dsimp only
            have hpred : ∀ (eo : EventObject),
                post.evalTriggerPred src srcCtrl
                  ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo))
                  KeywordAbility.exaltedAttackerPred none matchCtx? =
                (post.isCreature ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)) &&
                  post.controlledBy ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)) srcCtrl &&
                  post.stillInGame srcCtrl) := fun eo =>
              evalTriggerPred_exaltedAttackerPred post src _ srcCtrl none matchCtx?
            have hg1 :
                (BatchGrouping.perOccurrence == BatchGrouping.perPlayerInBatch ||
                  decide (1 ≥ 2) && false) = false := rfl
            have hg2 : (BatchGrouping.perOccurrence == BatchGrouping.oncePerBatch) = false := rfl
            simp only [Bool.not_false, Bool.not_true, Bool.true_or,
              Bool.and_true, ↓reduceIte, hpred, hg1, hg2, Bool.false_eq_true]
            let m : Array (GameObject × AttackTarget) :=
              decls.filterMap fun (eo, tgt) =>
                let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                if ((post.isCreature aObj && post.controlledBy aObj srcCtrl && post.stillInGame srcCtrl) &&
                    (decls.size == 1 &&
                      (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1)) = true then
                  some (aObj, tgt)
                else none
            let m0 : Array (GameObject × AttackTarget) :=
              decls.filterMap fun (eo, tgt) =>
                let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
                if (post.isCreature aObj && post.controlledBy aObj srcCtrl && post.stillInGame srcCtrl) = true then
                  if (decls.size == 1 &&
                      (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1) = true then
                    some (aObj, tgt)
                  else none
                else none
            have hfmNest : m0 = m := by
              dsimp only [m0, m]
              congr 1
              funext ⟨eo, tgt⟩
              dsimp only
              cases (post.isCreature ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)) &&
                  post.controlledBy ((eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)) srcCtrl &&
                  post.stillInGame srcCtrl) <;>
                cases (decls.size == 1 &&
                  (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1) <;>
                rfl
            change (if (!m0.isEmpty) = true then
              if (decide (m0.size ≥ 1)) = true then
                ForInStep.yield
                  ((forIn m0 hits fun (aObj, tgt) h =>
                    pure (ForInStep.yield (h.push {
                      eventIdx := eIdx, cause := some aObj,
                      causeController := match tgt with | AttackTarget.player d => some d | _ => none,
                      lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                      lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                      groupSourceId? := some aObj.id })) : Id (Array TriggerMatchPayload)).run)
              else ForInStep.yield hits
            else ForInStep.yield hits) = ForInStep.yield (hits ++ m.map _)
            rw [hfmNest]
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
              have hinner := forIn_array_foldl_id_ex m hits (fun h (aObj, tgt) =>
                h.push {
                  eventIdx := eIdx, cause := some aObj,
                  causeController := match tgt with | AttackTarget.player d => some d | _ => none,
                  lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                  lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                  groupSourceId? := some aObj.id })
              dsimp only [Id.run, pure] at hinner ⊢
              rw [hinner, foldl_push_eq_append_map_ex]
          | _ => simp
        | _ => simp

/-- CR 702.83a–b / CR 506.5: Exact reduction of `matchCombatPattern` on a singleton
`GameEvent.attackersDeclared` batch for `exaltedPattern`. -/
theorem matchCombatPattern_exalted_singleton_event (post : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post #[GameEvent.attackersDeclared turn p decls cause] src srcCtrl
        .perOccurrence KeywordAbility.exaltedPattern false matchCtx? =
      exaltedAttackHitsAt post src srcCtrl 0 (GameEvent.attackersDeclared turn p decls cause) := by
  rw [matchCombatPattern_exalted_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]

/-- CR 702.83a–b / CR 109.5 / CR 506.3 / CR 506.5 / CR 508.3a / CR 603.2c:
When a single creature `aObj` controlled by living `srcCtrl` is declared as the sole attacker
(`decls = #[(atkSnap, tgt)]`) against any `tgt : AttackTarget` (player, planeswalker, or battle)
and is the unique live attacking creature (`allAttacking.size = 1`), `matchAtomicPattern` for
`exaltedTrigger` yields the exact singleton hit with `cause = some aObj` and
`groupSourceId? = some aObj.id` — regardless of whether `src` is a creature or whether
`src.id = aObj.id`. -/
theorem matchAtomicPattern_exalted_solo_hit (pre : GameSnapshot) (post : Game) (board : Game)
    (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (tgt : AttackTarget)
    (cause : Option EventCause) (src aObj : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = aObj)
    (hcre : post.isCreature aObj = true)
    (hctrl : post.controlledBy aObj srcCtrl = true)
    (hliving : post.stillInGame srcCtrl = true)
    (hsole : (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size = 1) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, tgt)] cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some aObj,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
          lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
          groupSourceId? := some aObj.id }] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event]
  unfold exaltedAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  have hfm :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let a := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if ((post.isCreature a && post.controlledBy a srcCtrl && post.stillInGame srcCtrl) &&
            ((#[(atkSnap, tgt)] : Array (EventObject × AttackTarget)).size == 1 &&
              (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1)) = true then
          some (a, t)
        else none) = #[(aObj, tgt)] := by
    apply Array.ext'
    simp [hres, hcre, hctrl, hliving, hsole]
  rw [hfm]
  simp

/-- CR 702.83b / CR 506.5: An empty attacker declaration (`decls = #[]`) never triggers Exalted. -/
theorem matchAtomicPattern_exalted_empty_decls (pre : GameSnapshot) (post : Game) (board : Game)
    (turn : Nat) (p : PlayerId) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[] cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event]
  simp [exaltedAttackHitsAt, GameEvent.attackersDeclared, GameEvent.change]

/-- CR 702.83b / CR 506.5: Whenever `decls.size ≠ 1` (in particular whenever two or more creatures
are declared as attackers, whether attacking the same or different targets), Exalted never triggers
(`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_exalted_multi_attackers_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hne : decls.size ≠ 1) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event]
  unfold exaltedAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  have hbeq : (decls.size == 1) = false := beq_false_of_ne hne
  have hfm :
      (decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if ((post.isCreature aObj && post.controlledBy aObj srcCtrl && post.stillInGame srcCtrl) &&
            (decls.size == 1 &&
              (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1)) = true then
          some (aObj, tgt)
        else none) = #[] := by
    apply Array.ext'
    rw [Array.toList_filterMap]
    simp [hbeq]
  rw [hfm]
  simp

/-- CR 702.83b / CR 506.5: Whenever the live attacking-creature count on `post.battlefield` is not
`1` (e.g. another creature was already attacking), Exalted returns `#[]`. -/
theorem matchAtomicPattern_exalted_not_sole_live_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hne : (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size ≠ 1) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event]
  unfold exaltedAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  have hbeq :
      ((post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1) = false :=
    beq_false_of_ne hne
  have hfm :
      (decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if ((post.isCreature aObj && post.controlledBy aObj srcCtrl && post.stillInGame srcCtrl) &&
            (decls.size == 1 &&
              (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1)) = true then
          some (aObj, tgt)
        else none) = #[] := by
    apply Array.ext'
    rw [Array.toList_filterMap]
    simp [hbeq]
  rw [hfm]
  simp

/-- CR 702.83a / CR 109.5: A lone attacking creature not controlled by `srcCtrl` (such as an
opponent's or another player's creature attacking alone) never triggers `src`'s Exalted. -/
theorem matchAtomicPattern_exalted_other_controller_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (tgt : AttackTarget)
    (cause : Option EventCause) (src aObj : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = aObj)
    (hnotCtrl : post.controlledBy aObj srcCtrl = false) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, tgt)] cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event]
  unfold exaltedAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  have hfm :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let a := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if ((post.isCreature a && post.controlledBy a srcCtrl && post.stillInGame srcCtrl) &&
            ((#[(atkSnap, tgt)] : Array (EventObject × AttackTarget)).size == 1 &&
              (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1)) = true then
          some (a, t)
        else none) = #[] := by
    apply Array.ext'
    simp [hres, hnotCtrl]
  rw [hfm]
  simp

/-- CR 702.83a: When `srcCtrl` is no longer in the game (`post.stillInGame srcCtrl = false`), the
live-player guard on `.controlledBy .you` yields `#[]`. -/
theorem matchAtomicPattern_exalted_departed_controller_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hdep : post.stillInGame srcCtrl = false) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event]
  unfold exaltedAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  have hfm :
      (decls.filterMap fun (eo, tgt) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if ((post.isCreature aObj && post.controlledBy aObj srcCtrl && post.stillInGame srcCtrl) &&
            (decls.size == 1 &&
              (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1)) = true then
          some (aObj, tgt)
        else none) = #[] := by
    apply Array.ext'
    rw [Array.toList_filterMap]
    simp [hdep]
  rw [hfm]
  simp

/-- CR 702.83a: A declared attacker that is not a creature (`post.isCreature aObj = false`) never
triggers Exalted. -/
theorem matchAtomicPattern_exalted_noncreature_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (tgt : AttackTarget)
    (cause : Option EventCause) (src aObj : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = aObj)
    (hnonCre : post.isCreature aObj = false) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, tgt)] cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event]
  unfold exaltedAttackHitsAt
  dsimp only [GameEvent.attackersDeclared, GameEvent.change]
  have hfm :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let a := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if ((post.isCreature a && post.controlledBy a srcCtrl && post.stillInGame srcCtrl) &&
            ((#[(atkSnap, tgt)] : Array (EventObject × AttackTarget)).size == 1 &&
              (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size == 1)) = true then
          some (a, t)
        else none) = #[] := by
    apply Array.ext'
    simp [hres, hnonCre]
  rw [hfm]
  simp

/-- CR 508.3a / CR 702.83a–b: A creature entering the battlefield attacking
(`GameEvent.becameAttacking`, without being declared as an attacker) never triggers Exalted. -/
theorem matchAtomicPattern_exalted_becameAttacking_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern, matchCombatPattern_exalted_eq_foldl]
  rfl

/-- CR 702.83a / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3c: On any singleton batch whose event
is NOT `.rules (.combat (.attackersDeclared _ _))` (including `becameAttacking`, `blockersDeclared`,
`becameBlocked`, `addedBlockers`, `remainedUnblocked`, and `removedFromCombat`),
`matchCombatPattern` on `exaltedPattern` returns `#[]`. -/
theorem matchCombatPattern_exalted_singleton_non_attackersDeclared (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchCombatPattern post #[e] src srcCtrl .perOccurrence
        KeywordAbility.exaltedPattern false matchCtx? = #[] := by
  rw [matchCombatPattern_exalted_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  unfold exaltedAttackHitsAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | attackersDeclared p decls => exact absurd hch (hnot p decls)
      | _ => rfl
    | _ => rfl

/-- CR 702.83a / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3c: `matchAtomicPattern` on
`exaltedTrigger` returns `#[]` on any non-`attackersDeclared` singleton event. -/
theorem matchAtomicPattern_exalted_nonAttack_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchAtomicPattern pre post #[e] board src srcCtrl KeywordAbility.exaltedTrigger
        KeywordAbility.exaltedPattern controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern]
  exact matchCombatPattern_exalted_singleton_non_attackersDeclared post e src srcCtrl matchCtx? hnot

/-- CR 702.83a–b / CR 603.2c: A single `attackersDeclared` event produces at most `1` trigger hit
per Exalted instance (`size ≤ 1`). -/
theorem matchAtomicPattern_exalted_singleton_size_le_one (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    (matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx?).size ≤ 1 := by
  by_cases h1 : decls.size = 1
  · rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
      matchCombatPattern_exalted_singleton_event]
    unfold exaltedAttackHitsAt
    dsimp only [GameEvent.attackersDeclared, GameEvent.change]
    rw [Array.size_map, ← Array.length_toList, Array.toList_filterMap, ← h1, ← Array.length_toList]
    exact List.length_filterMap_le _ _
  · rw [matchAtomicPattern_exalted_multi_attackers_empty pre post board turn p decls cause src
      srcCtrl controlLostList matchCtx? h1]
    exact Nat.zero_le 1

/-- CR 702.83a–b / CR 109.5 / CR 506.5: General soundness — every hit produced by
`matchAtomicPattern` for `exaltedTrigger` on a singleton `attackersDeclared` event guarantees that
`decls.size = 1`, `allAttacking.size = 1`, and there is a sole declared attacker `(eo, tgt) ∈ decls`
whose resolved object `aObj` is a creature controlled by living `srcCtrl` with
`hit.cause = some aObj`. -/
theorem matchAtomicPattern_exalted_mem_sound (pre : GameSnapshot) (post : Game) (board : Game)
    (turn : Nat) (p : PlayerId) (decls : Array (EventObject × AttackTarget))
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) (hit : TriggerMatchPayload)
    (hmem : hit ∈ matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.exaltedTrigger KeywordAbility.exaltedPattern
        controlLostList matchCtx?) :
    decls.size = 1 ∧
    (post.battlefield.filter (fun o => post.isCreature o && o.status.attacking)).size = 1 ∧
    ∃ eo tgt, (eo, tgt) ∈ decls ∧
      let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
      post.isCreature aObj = true ∧
      post.controlledBy aObj srcCtrl = true ∧
      post.stillInGame srcCtrl = true ∧
      hit.cause = some aObj := by
  rw [matchAtomicPattern_exalted_eq_matchCombatPattern,
    matchCombatPattern_exalted_singleton_event] at hmem
  unfold exaltedAttackHitsAt at hmem
  dsimp only [GameEvent.attackersDeclared, GameEvent.change] at hmem
  rcases Array.mem_map.mp hmem with ⟨⟨aObj, tgt⟩, hfm, hhit⟩
  rcases Array.mem_filterMap.mp hfm with ⟨⟨eo, tgt'⟩, hdecl, hres⟩
  split at hres
  · next hcond =>
    cases hres
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨hcre, hctrl⟩, hliv⟩, hsz1, hall1⟩
    refine ⟨hsz1, hall1, eo, tgt', hdecl, hcre, hctrl, hliv, ?_⟩
    rw [← hhit]
  · cases hres

/-- CR 702.83a–b / CR 508.1m / CR 508.3a: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `exaltedPattern` produces exact hit count equal to the sum of per-event
hits across `batch`. -/
theorem matchCombatPattern_exalted_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl .perOccurrence
        KeywordAbility.exaltedPattern false matchCtx?).size =
      batch.foldl (fun acc e =>
        acc + (exaltedAttackHitsAt post src srcCtrl 0 e).size) 0 := by
  rw [matchCombatPattern_exalted_eq_foldl]
  have hszIndep : ∀ (i : Nat) (e : GameEvent),
      (exaltedAttackHitsAt post src srcCtrl i e).size =
        (exaltedAttackHitsAt post src srcCtrl 0 e).size := by
    intro i e
    unfold exaltedAttackHitsAt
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
        | some e => hits ++ exaltedAttackHitsAt post src srcCtrl i e
        | none => hits) init).size =
      init.size + ((batch.toList.take k).foldl (fun acc e =>
        acc + (exaltedAttackHitsAt post src srcCtrl 0 e).size) 0) := by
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

/-! ### 6. CR 702.83a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 506.5 / CR 508.1m / CR 508.3a / CR 508.4 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling, Departed Players & Combat Reducers -/

/-- CR 113.6 / CR 702.83a: `exaltedTrigger` is active exclusively on the battlefield. -/
theorem exaltedTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.exaltedTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.83a / CR 506.5 / CR 603.4: `exaltedTrigger` has no intervening-`"if"` condition, no
outer `when` conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is
unconditionally `true` (another creature entering attacking later or the lone attacker leaving
combat does not cancel an already-triggered Exalted ability). -/
theorem triggerConditionHolds_exalted (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.exaltedTrigger cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.exaltedTrigger, KeywordAbility.exaltedPattern, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_ex (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 :=
  TriggerCombatShared.extraTriggerCopies_nonBattlefield_nonEmblem g controller source causeEv?
    matchedPat? hnotBf hnotEmb

/-- CR 508.3a / CR 603.2d / CR 702.83a: Because Exalted IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_exalted_attackDoubler_adds (g : Game) (controller : PlayerId)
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
      (matchedPat? := some KeywordAbility.exaltedPattern) ≥ extra := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.attackedWith pred minCount false))
      (some (GameEvent.attackersDeclared turn p decls cause))
      (some KeywordAbility.exaltedPattern) = true := by
    simp [TriggerCombatShared.extraTriggerEvOk, GameEvent.attackersDeclared, GameEvent.change,
      hatkMatch]
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evTrue_adds g controller source
    doubler (some (GameEvent.attackersDeclared turn p decls cause))
    (some KeywordAbility.exaltedPattern) sc extra (some (.attackedWith pred minCount false)) incEmb
    hsrcBf hnotEmb hperms hstat hev hscope

/-- CR 603.2d / CR 702.83a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ...)) incEmb)`) contributes `0` extra
trigger copies when the triggering event is `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_exalted_damageDoubler_zero (g : Game) (controller : PlayerId)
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
      (matchedPat? := some KeywordAbility.exaltedPattern) = 0 := by
  have hev : TriggerCombatShared.extraTriggerEvOk g doubler controller
      (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?))
      (some (GameEvent.attackersDeclared turn p decls cause))
      (some KeywordAbility.exaltedPattern) = false := rfl
  exact TriggerCombatShared.extraTriggerCopies_singleton_doubler_evFalse_zero g controller source
    doubler (some (GameEvent.attackersDeclared turn p decls cause))
    (some KeywordAbility.exaltedPattern) sc extra
    (some (.dealtDamage combatOnly noncombatOnly minAmt srcPred?)) incEmb
    hsrcBf hperms hstat hev hnoEff

/-- CR 603.2d / CR 702.83a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_exalted_unfilteredDoubler_adds (g : Game) (controller : PlayerId)
    (source doubler : GameObject)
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

/-- CR 603.2d / CR 702.83a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies` for
a battlefield permanent `source`. -/
theorem extraTriggerCopies_exalted_activeEffect_adds (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra :=
  TriggerCombatShared.extraTriggerCopies_activeEffect_adds g controller source causeEv? matchedPat?
    eid extra d hsrcBf heff hdur

/-- CR 800.4d / CR 702.83a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when all
candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_ex (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_ex (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_ex (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_ex]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

private theorem zoneKind_beq_battlefield_iff_ex (zk : ZoneKind) :
    (zk == ZoneKind.battlefield) = true ↔ zk = .battlefield := by
  cases zk <;> decide

private theorem zone_eq_battlefield_of_mem_zoneObjects_battlefield_ex (g : Game) (o : GameObject)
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
            exact (zoneKind_beq_battlefield_iff_ex _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_battlefield_iff_ex _).mp (Array.mem_filter.mp ho).2
    · exact (zoneKind_beq_battlefield_iff_ex _).mp (Array.mem_filter.mp ho).2
  cases hz : o.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 110.1 / CR 702.26b: Every object in `g.battlefield` satisfies `o.isOnBattlefield = true`. -/
theorem isOnBattlefield_of_mem_battlefield_ex (g : Game) (o : GameObject)
    (ho : o ∈ g.battlefield) :
    o.isOnBattlefield = true := by
  rcases (mem_battlefield_iff_ex g o).mp ho with ⟨hz, hph⟩
  have hzone := zone_eq_battlefield_of_mem_zoneObjects_battlefield_ex g o hz
  simp [GameObject.isOnBattlefield, hzone, hph]
  rfl

/-- CR 508.1m / CR 702.83a–b: Applying a singleton `CombatEvent.attackersDeclared p #[(atk, tgt)]`
to an attacker found at index `i` in `g.objects` sets `status.attackingTarget = some tgt` and
`status.attacking = true`. -/
theorem applyCombatEvent_attackersDeclared_singleton_sets_attacking_ex (g : Game) (p : PlayerId)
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

/-- CR 508.4 / CR 702.83a–b: Applying `CombatEvent.becameAttacking eo tgt` sets
`status.attackingTarget = some tgt` and `status.attacking = true` without triggering Exalted
(CR 508.3a). -/
theorem applyCombatEvent_becameAttacking_sets_attacking_ex (g : Game) (eo : EventObject)
    (tgt : AttackTarget) (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.becameAttacking eo tgt)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = some tgt ∧
      (g'.objects[i]'hi').status.attacking = true := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
  unfold applyCombatEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    have hi' : i' < (g.setObjectAt i'
        { g.objects[i']'hi with status := { (g.objects[i']'hi).status with attackingTarget := some tgt } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hi]
    refine ⟨hi', ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt, Status.attacking]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-- CR 506.4: Applying `CombatEvent.removedFromCombat` to an object at index `i` in `g.objects`
clears `attackingTarget = none` (`status.attacking = false`), `blocking = #[]`, and
`blocked = false`. -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_ex (g : Game) (eo : EventObject)
    (i : Nat) (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat eo)
    ∃ hi' : i < g'.objects.size,
      (g'.objects[i]'hi').status.attackingTarget = none ∧
      (g'.objects[i]'hi').status.attacking = false ∧
      (g'.objects[i]'hi').status.blocking = #[] ∧
      (g'.objects[i]'hi').status.blocked = false := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id i hfind
  unfold applyCombatEvent
  dsimp only
  split
  next i' h' =>
    have heq : i' = i := Option.some.inj (h'.symm.trans hfind)
    subst heq
    have hi' : i' < (g.setObjectAt i'
        { g.objects[i']'hi with status :=
          { (g.objects[i']'hi).status with attackingTarget := none, blocking := #[], blocked := false } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hi]
    refine ⟨hi', ?_, ?_, ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt, Status.attacking]
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-! ### 7. CR 702.83a / CR 113.2c / CR 113.7a / CR 400.7 / CR 506.4 / CR 506.5 / CR 514.2 / CR 603.4 / CR 611.2a,c / CR 613.4c–d / CR 700.7 / CR 702.26b — Resolution, Lock-In, Layer 7c–7d & Cleanup Expiry -/

/-- CR 702.83a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.triggerSubjectIds = #[]`, `env.triggerSubjectId = some atkId`, and
`g.findLiveSourceObject? atkId = some atk`, `resolveLiveObjects g env .triggerSubject = #[atk]`. -/
theorem resolveLiveObjects_triggerSubject_live_ex (g : Game) (env : EvalEnv)
    (atkId : ObjectId) (atk : GameObject)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hids : env.triggerSubjectIds = #[])
    (hsubj : env.triggerSubjectId = some atkId)
    (hlive : g.findLiveSourceObject? atkId = some atk) :
    resolveLiveObjects g env .triggerSubject = #[atk] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .triggerSubject).filterMap ObjectView.live? = #[atk]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp [hlki, hlb, hids, hsubj, hlive, ObjectView.live?]

/-- CR 400.7 / CR 702.83a: When `env.lkiObjects = #[]`, `env.lookBackState? = none`,
`env.triggerSubjectIds = #[]`, `env.triggerSubjectId = some atkId`, and
`g.findLiveSourceObject? atkId = none` (the attacking creature left the battlefield so only LKI
exists), `resolveLiveObjects g env .triggerSubject = #[]`. -/
theorem resolveLiveObjects_triggerSubject_departed_ex (g : Game) (env : EvalEnv) (atkId : ObjectId)
    (hlki : env.lkiObjects = #[]) (hlb : env.lookBackState? = none)
    (hids : env.triggerSubjectIds = #[])
    (hsubj : env.triggerSubjectId = some atkId)
    (hnone : g.findLiveSourceObject? atkId = none) :
    resolveLiveObjects g env .triggerSubject = #[] := by
  unfold resolveLiveObjects EvalExpr.evalObjects EvalExpr.evalObjectsWith
  change (EvalExpr.resolveRefViewsWith EvalExpr.fullOps g env .triggerSubject).filterMap ObjectView.live? = #[]
  unfold EvalExpr.resolveRefViewsWith EvalExpr.fullOps EvalExpr.resolveObjectView? EvalExpr.boardState
  simp only [hlki, hlb, hids, hsubj, hnone, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, Option.getD_none, Array.find?_empty, Option.map_none]
  cases env.lkiOf? atkId with
  | some _ => rfl
  | none =>
    cases g.lastKnownBefore? atkId with
    | some _ => rfl
    | none =>
      cases env.triggerSubjectSnapshot with
      | some _ => rfl
      | none => rfl

/-- CR 702.83a: The instruction body of `exaltedTrigger` is
`.installEffect (.applyContinuous .untilEndOfTurn .triggerSubject (.modifyPT (.const 1) (.const 1)))`. -/
theorem exaltedTrigger_body_eq :
    KeywordAbility.exaltedTrigger.effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn .triggerSubject
        (.modifyPT (.const 1) (.const 1))) := rfl

/-- CR 702.83a / CR 113.7a / CR 506.4 / CR 506.5 / CR 603.4 / CR 611.2a,c / CR 700.7:
Resolving `exaltedTrigger`'s `InstallEffectOp` when the lone attacking creature `atk` (in
`ctx.triggerSubjectId`) is live and phased in on the battlefield (`atk.isOnBattlefield = true`)
executes `pumpPermanent cur 1 1` inside a single batch and returns `succeeded = true` — with NO
check on whether the Exalted source is still on the battlefield or retains Exalted (CR 113.7a),
whether another creature later entered attacking (CR 506.5 / 603.4), or whether `atk` was removed
from combat (CR 506.4) or ceased to be a creature (CR 700.7). -/
theorem execInstallEffect_exalted_live (g : Game) (ctx : InterpCtx) (atkId : ObjectId)
    (atk : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hids : ctx.triggerSubjectIds = #[])
    (hsubj : ctx.triggerSubjectId = some atkId)
    (hlive : g.findLiveSourceObject? atkId = some atk)
    (hbf : atk.isOnBattlefield = true) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .triggerSubject
          (.modifyPT (.const 1) (.const 1))) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
        match g'.findObject? atk.id with
        | some cur =>
          if cur.isOnBattlefield then g'.pumpPermanent cur 1 1 else g'
        | none => g'),
       some { objects := #[atk.id], movedCount := 1, succeeded := true }) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvIds : (interpEnv g ctx).triggerSubjectIds = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hids]
  have hEnvSubj : (interpEnv g ctx).triggerSubjectId = some atkId := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsubj]
  have hres : resolveLiveObjects g (interpEnv g ctx) .triggerSubject = #[atk] :=
    resolveLiveObjects_triggerSubject_live_ex g (interpEnv g ctx) atkId atk
      hEnvLki hEnvLb hEnvIds hEnvSubj hlive
  have hfilt : (#[atk] : Array GameObject).filter (·.isOnBattlefield) = #[atk] := by
    simp [hbf]
  have hsome : ctx.triggerSubjectId.isSome = true := by simp [hsubj]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_triggerSubject g ctx
    1 1 hsome]
  dsimp only
  rw [hres, hfilt]
  have hemp : (#[atk] : Array GameObject).isEmpty = false := rfl
  have hsz : (#[atk] : Array GameObject).size = 1 := rfl
  have hmap : (#[atk] : Array GameObject).map (·.id) = #[atk.id] := by simp
  rw [hemp, hsz, hmap]
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rfl

/-- CR 400.7 / CR 702.83a: Resolving `exaltedTrigger`'s `InstallEffectOp` when the lone attacking
creature has left the battlefield (`g.findLiveSourceObject? atkId = none`) installs NO continuous
effect and leaves `g` completely unchanged (never falling back to `ctx.sourceId`). -/
theorem execInstallEffect_exalted_departed (g : Game) (ctx : InterpCtx) (atkId : ObjectId)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hids : ctx.triggerSubjectIds = #[])
    (hsubj : ctx.triggerSubjectId = some atkId)
    (hnone : g.findLiveSourceObject? atkId = none) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .triggerSubject
          (.modifyPT (.const 1) (.const 1))) =
      (g, none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvIds : (interpEnv g ctx).triggerSubjectIds = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hids]
  have hEnvSubj : (interpEnv g ctx).triggerSubjectId = some atkId := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsubj]
  have hres : resolveLiveObjects g (interpEnv g ctx) .triggerSubject = #[] :=
    resolveLiveObjects_triggerSubject_departed_ex g (interpEnv g ctx) atkId
      hEnvLki hEnvLb hEnvIds hEnvSubj hnone
  have hsome : ctx.triggerSubjectId.isSome = true := by simp [hsubj]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_triggerSubject g ctx
    1 1 hsome]
  simp [hres]

/-- CR 400.7 / CR 702.26b / CR 702.83a: Resolving `exaltedTrigger`'s `InstallEffectOp` when the
lone attacking creature is no longer phased in on the battlefield (`atk.isOnBattlefield = false`,
covering both non-battlefield zones per CR 400.7 and phased-out permanents per CR 702.26b) installs
NO continuous effect and leaves `g` unchanged. -/
theorem execInstallEffect_exalted_not_on_battlefield (g : Game) (ctx : InterpCtx)
    (atkId : ObjectId) (atk : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[])
    (hids : ctx.triggerSubjectIds = #[])
    (hsubj : ctx.triggerSubjectId = some atkId)
    (hlive : g.findLiveSourceObject? atkId = some atk)
    (hnotBf : atk.isOnBattlefield = false) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn .triggerSubject
          (.modifyPT (.const 1) (.const 1))) =
      (g, none) := by
  have hEnvLki : (interpEnv g ctx).lkiObjects = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hlki]
  have hEnvLb : (interpEnv g ctx).lookBackState? = none := by
    simp [interpEnv, EvalEnv.ofInterpCtx]
  have hEnvIds : (interpEnv g ctx).triggerSubjectIds = #[] := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hids]
  have hEnvSubj : (interpEnv g ctx).triggerSubjectId = some atkId := by
    simp [interpEnv, EvalEnv.ofInterpCtx, hsubj]
  have hres : resolveLiveObjects g (interpEnv g ctx) .triggerSubject = #[atk] :=
    resolveLiveObjects_triggerSubject_live_ex g (interpEnv g ctx) atkId atk
      hEnvLki hEnvLb hEnvIds hEnvSubj hlive
  have hsome : ctx.triggerSubjectId.isSome = true := by simp [hsubj]
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_triggerSubject g ctx
    1 1 hsome]
  simp [hres, hnotBf]

/-- CR 702.83a / CR 611.2a / CR 613.4c: `Game.pumpPermanent o 1 1` (with default `trample := false`)
creates `ContinuousEffectSpec.pump o.id 1 1` and logs the `+1/+1 until end of turn` message. -/
theorem pumpPermanent_exalted_eq (g : Game) (o : GameObject) :
    g.pumpPermanent o 1 1 =
      let g1 := g.createEffect (.pump o.id 1 1)
      g1.logMsg s!"{g1.name o} gets {signedStat 1}/{signedStat 1} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.83a / CR 611.2a: Applying `ContinuousEffectEvent.created eid (.pump oid 1 1)` pushes
`(eid, .pump oid 1 1)` onto `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_exaltedPump (g : Game) (eid : EffectId)
    (oid : ObjectId) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid 1 1))).activeEffects =
      g.activeEffects.push (eid, .pump oid 1 1) := rfl

/-- CR 611.2c / CR 702.83a: An `.objects #[oid]` continuous effect scope matches `o` iff
`oid == o.id` (completely independent of controller, creature type, keywords, or combat status). -/
theorem scopeMatches_objects_singleton_ex (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o eid? dur? = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId_ex oid o.id

/-- CR 611.2a / CR 702.83a: `EffectDuration.untilEndOfTurn` is always active while present in
`g.activeEffects`. -/
theorem durationActive_untilEndOfTurn_ex (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

/-- CR 702.83a / CR 613.4c: Pushing an Exalted `+1/+1` pump effect onto `g.activeEffects` sets
`layerSummary.hasPtModify := true` and leaves every other `LayerSummary` flag unchanged. -/
theorem layerSummary_push_exaltedPump (g : Game) (eid : EffectId) (oid : ObjectId) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid 1 1) }).layerSummary =
      { g.layerSummary with hasPtModify := true } :=
  TriggerCombatShared.layerSummary_push_pump g eid oid 1 1

/-- CR 613.4c: LKI snapshots always have `pumpOf = (0, 0)`. -/
theorem pumpOf_lkiSnapshot_ex (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  simp [hlki]

private theorem layerSummary_hasPtModify_of_mem_exaltedPump (g : Game) (eid : EffectId)
    (oid : ObjectId)
    (hmem : (eid, ContinuousEffectSpec.pump oid 1 1) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [TriggerCombatShared.layerSummary_eq_foldl, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid 1 1) ∈ xs →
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

/-- CR 702.83a / CR 613.4c: A single active Exalted `+1/+1` pump on `o.id` contributes exactly
`(1, 1)` to `g.pumpOf o`. -/
theorem pumpOf_singleton_exalted_self (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id 1 1)]) :
    g.pumpOf o = (1, 1) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_exaltedPump g eid o.id (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_ex, durationActive_untilEndOfTurn_ex]

/-- CR 702.83a / CR 613.4c: A single active Exalted `+1/+1` pump on `oid` contributes `(0, 0)` to
any other creature `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_singleton_exalted_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o' : GameObject) (hne : oid ≠ o'.id)
    (heff : g.activeEffects = #[(eid, .pump oid 1 1)]) :
    g.pumpOf o' = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o'.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_ex,
      durationActive_untilEndOfTurn_ex, beq_false_of_ne hne]

/-- CR 113.2c / CR 702.83a / CR 613.4c: Multiple resolved Exalted triggers `es : Array EffectId` on
`oid` (from multiple cumulative instances on one permanent and/or multiple permanents with Exalted)
accumulate additively into `(Int.ofNat es.size, Int.ofNat es.size)` on `o` when `o.id = oid`, and
`(0, 0)` on any other object `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_exalted_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (es : Array EffectId) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = es.map fun eid =>
      (eid, ContinuousEffectSpec.pump oid 1 1)) :
    g.pumpOf o =
      if oid == o.id then
        (Int.ofNat es.size, Int.ofNat es.size)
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
    have hmem0 : (es[0], ContinuousEffectSpec.pump oid 1 1) ∈ g.activeEffects := by
      rw [heff]
      exact Array.mem_map.mpr ⟨es[0], Array.getElem_mem hne, rfl⟩
    have hpt : g.layerSummary.hasPtModify = true :=
      layerSummary_hasPtModify_of_mem_exaltedPump g es[0] oid hmem0
    unfold pumpOf
    simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List EffectId) (ap atg : Int),
        xs.foldl (fun (acc : Int × Int) (eid : EffectId) =>
          if g.scopeMatches (.objects #[oid]) o (eid? := some eid) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (acc.1 + 1, acc.2 + 1)
          else acc) (ap, atg) =
        if oid == o.id then
          (ap + Int.ofNat xs.length, atg + Int.ofNat xs.length)
        else (ap, atg) by
      have h := this es.toList 0 0
      simpa [ContinuousEffectSpec.pump] using h
    intro xs
    induction xs with
    | nil =>
      intro ap atg
      split <;> simp
    | cons eid rest ih =>
      intro ap atg
      rw [List.foldl_cons]
      have hstep :
          (if g.scopeMatches (.objects #[oid]) o (eid? := some eid) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (ap + 1, atg + 1)
           else (ap, atg)) =
          if oid == o.id then (ap + 1, atg + 1) else (ap, atg) := by
        simp [scopeMatches_objects_singleton_ex, durationActive_untilEndOfTurn_ex]
      rw [hstep]
      cases hEq : (oid == o.id) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih ap atg
        simpa [hEq] using hrec
      | true =>
        simp only [↓reduceIte, List.length_cons]
        have hrec := ih (ap + 1) (atg + 1)
        simp only [hEq, ↓reduceIte] at hrec
        rw [hrec]
        have hsucc : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 :=
          Int.natCast_add rest.length 1
        rw [hsucc]
        exact Prod.ext (by omega) (by omega)

/-- CR 611.2c / CR 613.4c / CR 702.83a: Lock-in invariance — once `es` resolved Exalted `+1/+1`
pumps on `oid` are installed in `activeEffects`, transitioning to any later state `g2` with the
same `activeEffects` (e.g. after removing `o` from combat or putting another creature onto the
battlefield attacking) preserves `pumpOf` identically (as long as `o1.id = o2.id` and neither is an
LKI snapshot). -/
theorem pumpOf_exalted_locked_in_combat_invariance (g1 g2 : Game) (oid : ObjectId)
    (o1 o2 : GameObject) (es : Array EffectId)
    (hnotLki1 : o1.isLkiSnapshot = false) (hnotLki2 : o2.isLkiSnapshot = false)
    (hid : o1.id = o2.id)
    (heff1 : g1.activeEffects = es.map fun eid => (eid, ContinuousEffectSpec.pump oid 1 1))
    (heff2 : g2.activeEffects = es.map fun eid => (eid, ContinuousEffectSpec.pump oid 1 1)) :
    g1.pumpOf o1 = g2.pumpOf o2 := by
  rw [pumpOf_exalted_multi g1 oid o1 es hnotLki1 heff1,
    pumpOf_exalted_multi g2 oid o2 es hnotLki2 heff2, hid]

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects), so appending an Exalted pump
effect leaves their `pumpOf` and `switchCnt` evaluations unchanged. -/
def isEotObjectPtOrSwitchEffectEx : ContinuousEffectSpec → Bool :=
  TriggerCombatShared.isEotObjectPtOrSwitchEffect

/-- CR 113.2c / CR 702.83a / CR 613.4c: Pushing an Exalted `+1/+1` pump onto any `g` whose existing
active effects are object-locked until-end-of-turn P/T-modify or P/T-switch effects adds `(1, 1)`
to `g.pumpOf o` when `o.id = oid` and `(0, 0)` otherwise. -/
theorem pumpOf_push_exalted_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectEx p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid 1 1) }
    g'.pumpOf o =
      if oid == o.id then
        ((g.pumpOf o).1 + 1, (g.pumpOf o).2 + 1)
      else g.pumpOf o :=
  TriggerCombatShared.pumpOf_push_eotPump_of_ptOrSwitch g eid oid o 1 1 hnotLki honly

/-- CR 113.2c / CR 702.83a / CR 613.4c–d: Full Layer 7a–7d P/T evaluation (`snapshotPT`, `power`,
`toughness`) on a clean face-up creature `o` (no printed P/T CDA, no Layer 7b base-setting effects,
no battlefield/emblem static P/T-modifying abilities, no `.ptCda .pumpPerArtifact` effects) under
any combination of object-locked until-end-of-turn Exalted pumps and `switchCnt` Layer 7d
`.ptSwitch` effects on `o.id`:
- Layer 7c applies `g.pumpOf o` (`+1/+1` per resolved Exalted trigger) BEFORE Layer 7d switches P/T
  (CR 613.4c before CR 613.4d).
- When `switchCnt % 2 = 0` (including no switches), `g.snapshotPT o = (preP, preT)`.
- When `switchCnt % 2 = 1` (odd Layer 7d P/T switch), `g.snapshotPT o = (preT, preP)`. -/
theorem snapshotPT_exalted_layer7c_7d (g : Game) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (hfaceUp : o.status.faceDown = false)
    (hnoCopy : g.layerSummary.hasCopy = false)
    (hnoPtSet : g.layerSummary.hasPtSet = false)
    (hnoGrantStat : g.layerSummary.hasGrantedStaticAbilities = false)
    (hnoCda : o.printed.staticAbilities.any StaticAbility.isPTDefiningCDA = false)
    (hnotRoom : o.printed.isRoomCard = false)
    (hnoBfStatic : ∀ src ∈ g.battlefieldAndEmblems,
      src.printed.staticAbilities = #[] ∧ g.staticAbilities src = #[] ∧
      (src.attachedTo == some o.id → src.status.hone = 0) ∧
      src.printed.isRoomCard = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectEx p.2 = true) :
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
    hnoPtSet hnoGrantStat hnoCda hnotRoom hnoBfStatic honly

/-- CR 702.83a / CR 514.2: An Exalted pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_exalted (oid : ObjectId) :
    (ContinuousEffectSpec.pump oid 1 1).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.83a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_ex :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.83a: `effectEndsAtCleanup` classifies every Exalted pump as expiring during
the cleanup step. -/
theorem effectEndsAtCleanup_exaltedPump (oid : ObjectId) :
    effectEndsAtCleanup (.pump oid 1 1) = true := rfl

/-- CR 514.2 / CR 702.83a: `effectObject?` recovers `some oid` for every Exalted pump on `oid`. -/
theorem effectObject?_exaltedPump (oid : ObjectId) :
    effectObject? (.pump oid 1 1) = some oid := rfl

/-- CR 514.2 / CR 702.83a: Every Exalted pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects`
(`effectEndsAtCleanup e && effectObject? e == some o.id`) and global `expireMatching`. -/
theorem cleanupExpirePreds_exaltedPump (o : GameObject) :
    let e := ContinuousEffectSpec.pump o.id 1 1
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_exaltedPump, effectObject?_exaltedPump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.83a: Expiring `eid` on a state whose sole active effect is an Exalted pump
`(eid, .pump o.id 1 1)` empties `activeEffects` and restores `pumpOf o` to `(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_exaltedPump_restores (g : Game) (eid : EffectId)
    (o : GameObject)
    (heff : g.activeEffects = #[(eid, .pump o.id 1 1)]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 1)))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 1)))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 1)))).layerSummary.hasPtModify = false := by
    rw [TriggerCombatShared.layerSummary_eq_foldl, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
