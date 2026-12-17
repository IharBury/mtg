import Mtg.Engine.Game.TriggerMatch.Match
import Mtg.Engine.Game.Interpreter.InstallEffect
import Mtg.Engine.Game.Turns
import Mtg.Engine.Proofs.LayersEvalExprCore
import Mtg.Engine.Proofs.RulesBattleCryLayer6

/-!
# CR 702.91 Battle Cry Trigger-Matching, Resolution, Lock-In, Layer-7 & Cleanup Proofs (`Mtg.Engine.Proofs.RulesBattleCry`)

Re-exports `Mtg.Engine.Proofs.RulesBattleCryLayer6` (CR 702.91a AST / `MechanicKeyword.battleCry`
& `SimpleKeyword.mechanic .battleCry` metadata & parsing / `KeywordTag` matching /
`KeywordAbility.expand` producing `battleCryTrigger` / Layer-3 text-change invariance, CR 702.91b
cumulative keyword multiplicity & `expandedKeywordTriggers` bijection with `battleCryCount`,
CR 122.1b absence of battle cry keyword counters, and CR 613.1f Layer-6 / LKI / face-down /
snapshot consistency) and proves the full CR 702.91a–b runtime trigger, combat, resolution-time
affected-creature selection, CR 611.2c lock-in, Layer 7c–7d P/T, and cleanup semantics
(`Game/TriggerMatch/Patterns.lean`, `Game/TriggerMatch/Match.lean`, `Game/Turns.lean`,
`Game/State/ZoneReducers.lean`, `Game/Layers/EvalExprCore.lean`,
`Game/Interpreter/InstallEffect.lean`, `Game/Pumps.lean`, `Game/Layers/Layer7.lean`,
`Game/Layers/Layer13.lean`, `Game/Event/Specs.lean`):

- **CR 702.91a / CR 310.9b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 509.1g–h /
  CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 (Disjunct flattening, `BatchEventMask`, and
  `"attacks"` pattern matching)**:
  - `battleCryTrigger.pattern.flattenDisjuncts` yields the single unconditional (`whenConds = #[]`),
    non-look-back (`usesLookBack = false`, CR 603.10), attack-trigger (`isAttackTrigger = true`,
    CR 508.3a / 603.2d) atomic pattern `.attacks (.sameAs .this)`, with
    `triggerUsesEventAmount = false`.
  - `patternCouldMatchMask` tests `m.hasAttack`, and
    `(BatchEventMask.ofBatch batch hcl).hasAttack = true` iff `batch` contains at least one
    `.rules (.combat (.attackersDeclared _ _))` event—so `becameAttacking` (CR 508.3a: creatures
    put onto the battlefield attacking without being declared as attackers never trigger Battle
    cry), `blockersDeclared` (CR 509.1g), `becameBlocked` (CR 509.1h), `addedBlockers`
    (CR 509.3c), `remainedUnblocked` (CR 509.1h), and `removedFromCombat` (CR 506.4) never pass
    the batch mask.
  - Exact `evalTriggerPred` evaluation of `.sameAs .this` (`src.id == target.id`),
    `applyBatchGrouping .perOccurrence` identity (CR 603.2c), and exact `matchCombatPattern` /
    `matchAtomicPattern` characterizations for `.attacks (.sameAs .this)`:
    - Fires once on `attackersDeclared` whenever `src` is declared as an attacker—whether
      attacking a player, a planeswalker, or a battle (CR 310.9b / 506.3 / 508.1m / 508.3a), and
      whether attacking alone or alongside any number of other declared attackers.
    - Returns `#[]` when `src.id` is not among the declared attackers, on `becameAttacking`
      (CR 508.3a), and on every non-`attackersDeclared` event.
    - Across any batch, hit count equals the exact number of matching declarations across all
      `attackersDeclared` events in `batch`.
- **CR 702.91a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 /
  CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d (Zone scope, unconditional firing, trigger
  doubling, departed-player filtering & combat reducers)**:
  - `battleCryTrigger.activeZones.contains zk = true ↔ zk = .battlefield` (CR 113.6) and
    unconditional `triggerConditionHolds = true` (CR 603.4).
  - CR 603.2d `extraTriggerCopies` on `attackersDeclared`: non-battlefield non-emblem sources
    receive `0` extra copies; attack-trigger doublers (`.attackedWith ..`, CR 508.3a / 603.2d) DO
    add `≥ extra` copies when a declared attacker matches; damage-only doublers (`.dealtDamage ..`)
    contribute `0` extra copies; event-agnostic permanent doublers (`evPat? = none`) and active
    `.gameRule (.extraTrigger source.id extra) d` effects add `≥ extra` copies.
  - CR 800.4d `enqueueWaitingTriggers` drops waiting triggers whose controller has left the game.
  - CR 110.1 / 702.26b `battlefield` excludes phased-out permanents (and every member satisfies
    `isOnBattlefield = true`), and `applyCombatEvent` reducers for `.attackersDeclared`
    (CR 508.1m), `.becameAttacking` (CR 508.4: enters attacking with `status.attacking = true`),
    and `.removedFromCombat` (CR 506.4: clears `attackingTarget` / `status.attacking = false`).
- **CR 702.91a / CR 110.1 / CR 113.7a / CR 400.7 / CR 506.4 / CR 508.4 / CR 611.2c /
  CR 700.7 / CR 702.26b (Resolution-time affected-creature selection)**:
  - `Game.battleCryAffectedCreatures g srcId` characterizes the exact resolution-time array of
    phased-in battlefield creatures currently attacking whose `id ≠ srcId`:
    - Excludes the Battle cry creature itself (`o.id = srcId`, CR 702.91a).
    - Excludes non-attacking creatures and creatures removed from combat before resolution
      (CR 506.4 / 702.91a), noncreature permanents (CR 702.91a), non-battlefield objects
      (CR 110.1), and phased-out permanents (CR 702.26b).
    - Includes every other phased-in battlefield attacking creature without a controller filter
      (CR 702.91a), including creatures that entered the battlefield attacking before resolution
      (CR 508.4 / 611.2c).
  - `resolveLiveObjects g (interpEnv g ctx) KeywordAbility.battleCryAffectedExpr` equals
    `g.battleCryAffectedCreatures sid` unconditionally whenever `ctx.sourceId = some sid` and
    `g.currentTriggerLkiObjects = #[]`—whether `sid` is still attacking on the battlefield,
    removed from combat, phased out, has lost Battle cry / creature type, or has left the
    battlefield (CR 113.7a / 400.7 / 700.7 / 702.26b).
- **CR 702.91a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 700.7 /
  CR 702.26b (Resolution `execInstallEffect`, CR 611.2c lock-in, Layer 7c–7d & cleanup expiry)**:
  - Exact `execInstallEffect` reduction on `battleCryTrigger.effect.body`: when no other attacking
    creature is phased in on the battlefield (e.g., attacking alone or all other attackers left
    combat), cleanly returns `(g, none)` without creating any continuous effect; when non-empty,
    installs `ContinuousEffectSpec.pump cur.id 1 0` on every creature in
    `g.battleCryAffectedCreatures sid` inside a single batch (`succeeded = true`,
    `movedCount = live.size`) without re-checking Battle cry, abilities, or creature type on the
    source (CR 113.7a / 400.7 / 700.7 / 702.26b).
  - Exact Layer 7c `Game.pumpOf` theorems: `(1, 0)` on each affected creature `o.id = oid`
    (power-only, toughness unchanged), `(0, 0)` on the Battle cry source itself or any non-affected
    creature `o'.id ≠ oid`, additive multi-instance accumulation `(Int.ofNat eids.size, 0)` across
    multiple resolved Battle cry triggers (both multiple Battle cry instances on one attacker per
    CR 702.91b and multiple attacking creatures with Battle cry per CR 702.91a), and incremental
    additivity onto existing object-locked until-EOT P/T or switch effects.
  - Explicit **CR 611.2c lock-in invariance**
    (`pumpOf_battleCry_locked_in_combat_invariance`): once installed in `activeEffects`, removing a
    pumped creature from combat does not remove its `+1/+0` bonus, and a creature entering
    attacking after resolution does not gain the bonus.
  - Exact Layer 7c + Layer 7d `snapshotPT` / `power` / `toughness` theorems (Layer 7c `+1/+0`
    applied BEFORE Layer 7d P/T switch per CR 613.4c–d).
  - CR 514.2 cleanup expiry (`endsAtCleanup`, `effectEndsAtCleanup`, `effectObject?`,
    `cleanupExpirePreds_battleCryPump`, and
    `applyContinuousEffectEvent_expired_battleCryPump_restores`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdBc : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private local instance instLawfulBEqEffectIdBc : LawfulBEq EffectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    exact congrArg EffectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk raw => exact beq_self_eq_true raw

private theorem forIn_list_foldl_id_bc {α β : Type} (xs : List α) (init : β) (f : β → α → β) :
    (forIn xs init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f init a)

private theorem forIn_array_foldl_id_bc {α β : Type} (arr : Array α) (init : β) (f : β → α → β) :
    (forIn arr init (fun a b => pure (ForInStep.yield (f b a))) : Id β) =
      pure (arr.foldl f init) := by
  rw [← Array.forIn_toList, ← Array.foldl_toList]
  exact forIn_list_foldl_id_bc arr.toList init f

private theorem array_filterMap_map_live_bc (xs : Array GameObject) :
    (xs.map ObjectView.live).filterMap ObjectView.live? = xs := by
  apply Array.ext'
  rw [Array.toList_filterMap, Array.toList_map, List.filterMap_map]
  induction xs.toList with
  | nil => rfl
  | cons o rest ih =>
    simp [ObjectView.live?, ih]

namespace Game

/-! ### 5. CR 702.91a / CR 310.9b / CR 506.3 / CR 506.4 / CR 508.1m / CR 508.3a / CR 509.1g–h / CR 509.3c / CR 603.2 / CR 603.2c / CR 603.10 — Disjunct Flattening, Batch Mask & `"Attacks"` Pattern Matching -/

/-- CR 702.91a / CR 603.2: `battleCryTrigger.pattern.flattenDisjuncts` yields the single
unconditional atomic branch `(.attacks (.sameAs .this), #[])`. -/
theorem battleCryTrigger_flattenDisjuncts :
    KeywordAbility.battleCryTrigger.pattern.flattenDisjuncts =
      #[(.attacks (.sameAs .this), #[])] := rfl

/-- CR 702.91a / CR 603.2: `battleCryTrigger.pattern.flattenOr` yields the singleton
`#[.attacks (.sameAs .this)]`. -/
theorem battleCryTrigger_flattenOr :
    KeywordAbility.battleCryTrigger.pattern.flattenOr =
      #[.attacks (.sameAs .this)] := rfl

/-- CR 702.91a / CR 508.3a / CR 603.2 / CR 603.10: `.attacks (.sameAs .this)` is a non-look-back,
attack-trigger pattern (`usesLookBack = false`, `isAttackTrigger = true`) with no outer `when`
conditions. -/
theorem battleCry_pattern_flags :
    (TriggerPattern.attacks (.sameAs .this)).usesLookBack = false ∧
    (TriggerPattern.attacks (.sameAs .this)).isAttackTrigger = true ∧
    (TriggerPattern.attacks (.sameAs .this)).outerWhenConds = #[] :=
  ⟨rfl, rfl, rfl⟩

private theorem foldArrayAttach_eq_init_bc {α β : Type} (f : ExprFold α)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, step a x hx = a) :
    f.foldArrayAttach xs acc step = acc :=
  (ExprFold.foldArrayAttach_rel f (· = ·) (fun _ => rfl)
    (fun _ _ _ h1 h2 => h1.trans h2) xs acc step (fun a x hx => (hstep a x hx).symm)).symm

/-- CR 702.91a: `battleCryTrigger` does not reference `ValueExpr.eventAmount`, so
`triggerUsesEventAmount` evaluates to `false`. -/
theorem triggerUsesEventAmount_battleCry :
    triggerUsesEventAmount KeywordAbility.battleCryTrigger = false := by
  unfold triggerUsesEventAmount KeywordAbility.battleCryTrigger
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
  change f.foldEffect false { body := Instruction.pumpFixed KeywordAbility.battleCryAffectedExpr 1 0 } = false
  have hslots : ef.foldArrayAttach TargetSpec.none.slots false (fun a x _ => f.foldTargetSlot a x) = false :=
    foldArrayAttach_eq_init_bc ef TargetSpec.none.slots false _ (fun _ _ hx => by simp [TargetSpec.none] at hx)
  have hcsc : ef.foldArrayAttach TargetSpec.none.crossSlotConstraints false
      (fun a x _ => f.foldCrossSlotConstraint a x) = false :=
    foldArrayAttach_eq_init_bc ef TargetSpec.none.crossSlotConstraints false _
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
  have hpred : ef.foldObjectPred false
      (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]) = false := by
    rw [ExprFold.foldObjectPred.eq_def]
    dsimp only [ef, id]
    apply foldArrayAttach_eq_init_bc
    intro a x hx
    simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · cases a <;> rw [ExprFold.foldObjectPred.eq_def] <;> rfl
    · cases a <;> rw [ExprFold.foldObjectPred.eq_def] <;> rfl
    · cases a <;> rw [ExprFold.foldObjectPred.eq_def] <;> first | rfl | (dsimp only [ef, id]; rw [ExprFold.foldCombatRolePred.eq_def]; rfl)
  have hobj : ef.foldObjectExpr false KeywordAbility.battleCryAffectedExpr = false := by
    unfold KeywordAbility.battleCryAffectedExpr
    rw [ExprFold.foldObjectExpr.eq_def]
    have hzs : ef.foldZoneSetSpec false ZoneSetSpec.battlefield = false := by
      unfold ZoneSetSpec.battlefield
      rw [ExprFold.foldZoneSetSpec.eq_def]
      dsimp only
      rw [ExprFold.foldZoneOwnerSpec.eq_def]
      rfl
    change (if ef.foldZoneSetSpec false ZoneSetSpec.battlefield = true then
      ef.foldZoneSetSpec false ZoneSetSpec.battlefield
      else ef.foldObjectPred (ef.foldZoneSetSpec false ZoneSetSpec.battlefield)
        (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking])) = false
    rw [hzs]
    simpa using hpred
  have hmod : f.foldContinuousModification false (.modifyPT (.const 1) (.const 0)) = false := by
    rw [AstFold.foldContinuousModification.eq_def]
    dsimp only [AstFold.foldContinuousModificationLeaf, f]
    have hv1 : ef.foldValueExpr false (.const 1) = false := by
      rw [ExprFold.foldValueExpr.eq_def]; rfl
    have hv0 : ef.foldValueExpr false (.const 0) = false := by
      rw [ExprFold.foldValueExpr.eq_def]; rfl
    change (if ef.foldValueExpr false (.const 1) = true then ef.foldValueExpr false (.const 1)
      else ef.foldValueExpr (ef.foldValueExpr false (.const 1)) (.const 0)) = false
    rw [hv1]
    simpa using hv0
  have hinstr : f.foldInstruction false
      (Instruction.pumpFixed KeywordAbility.battleCryAffectedExpr 1 0) = false := by
    unfold Instruction.pumpFixed
    rw [AstFold.foldInstruction.eq_def]
    change f.foldInstallEffectOp false
      (.applyContinuous .untilEndOfTurn KeywordAbility.battleCryAffectedExpr
        (.modifyPT (.const 1) (.const 0))) = false
    rw [AstFold.foldInstallEffectOp.eq_def]
    have hdur : ef.foldDurationExpr false .untilEndOfTurn = false := by
      rw [ExprFold.foldDurationExpr.eq_def]
    change (let acc := ef.foldDurationExpr false .untilEndOfTurn
      let acc := if acc = true then acc else ef.foldObjectExpr acc KeywordAbility.battleCryAffectedExpr
      if acc = true then acc else f.foldContinuousModification acc (.modifyPT (.const 1) (.const 0))) = false
    dsimp only
    rw [hdur]
    simp only [Bool.false_eq_true, ↓reduceIte, hobj, hmod]
  rw [AstFold.foldEffect.eq_def]
  change (let acc := f.foldTargetSpec false TargetSpec.none
    if acc = true then acc
    else f.foldInstruction acc (Instruction.pumpFixed KeywordAbility.battleCryAffectedExpr 1 0)) = false
  dsimp only
  rw [hts]
  simpa using hinstr

/-- CR 702.91a / CR 508.1m: `patternCouldMatchMask` for `.attacks (.sameAs .this)` checks
`m.hasAttack`. -/
theorem patternCouldMatchMask_battleCry (m : BatchEventMask) :
    patternCouldMatchMask m (.attacks (.sameAs .this)) = m.hasAttack := rfl

/-- CR 702.91a / CR 508.1m: A singleton `GameEvent.attackersDeclared` batch sets `hasAttack = true`
and passes `patternCouldMatchMask` for Battle cry. -/
theorem batchEventMask_ofBatch_attackersDeclared_bc (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.attackersDeclared turn p decls cause] hcl
    m.hasAttack = true ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = true :=
  ⟨rfl, rfl⟩

/-- CR 508.3a / CR 702.91a: A singleton `GameEvent.becameAttacking` batch (entering the battlefield
attacking without being declared as an attacker, e.g. via Myriad, Ninjutsu, Sneak, or Mobilize)
leaves `hasAttack = false` and never passes `patternCouldMatchMask` for Battle cry. -/
theorem batchEventMask_ofBatch_becameAttacking_no_battleCry (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameAttacking turn eo tgt cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1g / CR 702.91a: A singleton `GameEvent.blockersDeclared` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Battle cry. -/
theorem batchEventMask_ofBatch_blockersDeclared_no_battleCry (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.blockersDeclared turn p decls cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.91a: A singleton `GameEvent.becameBlocked` batch leaves `hasAttack = false`
and never passes `patternCouldMatchMask` for Battle cry. -/
theorem batchEventMask_ofBatch_becameBlocked_no_battleCry (turn : Nat) (eo : EventObject)
    (blks : Array ObjectId) (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.becameBlocked turn eo blks cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.3c / CR 702.91a: A singleton `addedBlockers` batch leaves `hasAttack = false` and never
passes `patternCouldMatchMask` for Battle cry. -/
theorem batchEventMask_ofBatch_addedBlockers_no_battleCry (turn : Nat) (eo : EventObject)
    (newBlks : Array ObjectId) (prevCnt totCnt : Nat) (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch
      #[GameEvent.rules turn (.combat (.addedBlockers eo newBlks prevCnt totCnt)) cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 509.1h / CR 702.91a: A singleton `GameEvent.remainedUnblocked` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Battle cry. -/
theorem batchEventMask_ofBatch_remainedUnblocked_no_battleCry (turn : Nat) (eo : EventObject)
    (cause : Option EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.remainedUnblocked turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

/-- CR 506.4 / CR 702.91a: A singleton `GameEvent.removedFromCombat` batch leaves
`hasAttack = false` and never passes `patternCouldMatchMask` for Battle cry. -/
theorem batchEventMask_ofBatch_removedFromCombat_no_battleCry (turn : Nat) (eo : EventObject)
    (cause : EventCause) (hcl : Bool) :
    let m := BatchEventMask.ofBatch #[GameEvent.removedFromCombat turn eo cause] hcl
    m.hasAttack = false ∧
    patternCouldMatchMask m (.attacks (.sameAs .this)) = false :=
  ⟨rfl, rfl⟩

private def maskAddRuleSpecBc (m : BatchEventMask) : RulesEvent → BatchEventMask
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
  | .player (.manifestedDread ..) | .player (.schemeSetInMotion ..) | .player (.schemeAbandoned ..) =>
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

private def maskStepSpecBc (m : BatchEventMask) (e : GameEvent) : BatchEventMask :=
  let m := if !e.countersPutInEvent.isEmpty then { m with hasCounters := true } else m
  match e.change with
  | .engine _ => m
  | .rules r => maskAddRuleSpecBc m r

private theorem batchEventMask_ofBatch_eq_foldl_bc (batch : Array GameEvent) (hcl : Bool) :
    BatchEventMask.ofBatch batch hcl =
      batch.toList.foldl maskStepSpecBc { hasControlLost := hcl } := by
  unfold BatchEventMask.ofBatch
  rw [← Array.foldl_toList]
  rfl

private theorem maskAddRuleSpecBc_hasAttack (m : BatchEventMask) (r : RulesEvent) :
    (maskAddRuleSpecBc m r).hasAttack = true ↔
      m.hasAttack = true ∨ ∃ p decls, r = .combat (.attackersDeclared p decls) := by
  cases r with
  | zone z =>
    cases z with
    | created obj _ => dsimp only [maskAddRuleSpecBc]; split <;> simp
    | moved _ _ _ _ _ _ _ _ _ => simp [maskAddRuleSpecBc]
    | ceasedToExist snap => dsimp only [maskAddRuleSpecBc]; split <;> simp
  | permanent p =>
    cases p with
    | attached _ _ prev =>
      cases prev with
      | none => simp [maskAddRuleSpecBc]
      | some _ => dsimp only [maskAddRuleSpecBc]; split <;> simp
    | _ => simp [maskAddRuleSpecBc]
  | combat c =>
    cases c with
    | attackersDeclared p decls => simp [maskAddRuleSpecBc]
    | _ => simp [maskAddRuleSpecBc]
  | damage d => cases d <;> simp [maskAddRuleSpecBc]
  | life l => cases l <;> simp [maskAddRuleSpecBc]
  | cast c => cases c <;> simp [maskAddRuleSpecBc]
  | player p => cases p <;> simp [maskAddRuleSpecBc]
  | turn t => cases t <;> simp [maskAddRuleSpecBc]
  | stackObject s => cases s <;> simp [maskAddRuleSpecBc]
  | triggerQueue tq => cases tq <;> simp [maskAddRuleSpecBc]
  | continuousEffect _ => simp [maskAddRuleSpecBc]
  | delayedTrigger _ => simp [maskAddRuleSpecBc]

/-- CR 702.91a / CR 508.1m / CR 508.3a / CR 603.2: Across ANY batch of events,
`(BatchEventMask.ofBatch batch hcl).hasAttack = true` if and only if `batch` contains at least one
`.rules (.combat (.attackersDeclared _ _))` event. -/
theorem batchEventMask_ofBatch_hasAttack_iff_bc (batch : Array GameEvent) (hcl : Bool) :
    (BatchEventMask.ofBatch batch hcl).hasAttack = true ↔
      ∃ e ∈ batch, ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
  rw [batchEventMask_ofBatch_eq_foldl_bc]
  suffices ∀ (xs : List GameEvent) (m : BatchEventMask),
      (xs.foldl maskStepSpecBc m).hasAttack = true ↔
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
        (maskStepSpecBc m e).hasAttack = true ↔
          m.hasAttack = true ∨
            ∃ p decls, e.change = .rules (.combat (.attackersDeclared p decls)) := by
      unfold maskStepSpecBc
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
        rw [maskAddRuleSpecBc_hasAttack, hcnt]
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

private theorem array_singleton_contains_objId_bc (a b : ObjectId) :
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

/-- CR 702.91a: Evaluating `ObjectPred.sameAs .this` in `evalTriggerPred` reduces directly to
`src.id == target.id` (for both `matchCtx? = none` and `some mc`). -/
theorem evalTriggerPred_battleCry_sameAs_this (g : Game) (src target : GameObject)
    (srcCtrl : PlayerId) (triggerSubject? : Option GameObject := none)
    (matchCtx? : Option TriggerMatchCtx := none) :
    g.evalTriggerPred src srcCtrl target (.sameAs .this) triggerSubject? matchCtx? =
      (src.id == target.id) := by
  cases matchCtx? with
  | none =>
    unfold evalTriggerPred evalStaticPredL5 evalStaticPredCore EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_bc src.id target.id
  | some mc =>
    unfold evalTriggerPred EvalExpr.evalObjectPredWith
    exact array_singleton_contains_objId_bc src.id target.id

/-- CR 603.2c / CR 702.91a: `applyBatchGrouping .perOccurrence` is the identity on any array of
trigger match payloads. -/
theorem applyBatchGrouping_perOccurrence_bc (hits : Array TriggerMatchPayload) :
    applyBatchGrouping .perOccurrence hits = hits := by
  unfold applyBatchGrouping
  split
  next hemp => exact (Array.isEmpty_iff.mp hemp).symm
  next => rfl

/-- CR 702.91a: `matchAtomicPattern` for `battleCryTrigger` reduces directly to
`matchCombatPattern` on `.attacks (.sameAs .this)` with `grouping = .perOccurrence` and
`countIntoLk = false`. -/
theorem matchAtomicPattern_battleCry_eq_matchCombatPattern (pre : GameSnapshot) (post : Game)
    (batch : Array GameEvent) (board : Game) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx) :
    matchAtomicPattern pre post batch board src srcCtrl KeywordAbility.battleCryTrigger
        (.attacks (.sameAs .this)) controlLostList matchCtx? =
      matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? := by
  unfold matchAtomicPattern
  dsimp only
  rw [triggerUsesEventAmount_battleCry]
  rfl

/-- Per-event matching payloads produced by `matchCombatPattern` for Battle cry's
`.attacks (.sameAs .this)` pattern at event index `eIdx`. -/
private def battleCryAttackHitsAt (post : Game) (src : GameObject) (eIdx : Nat) (e : GameEvent) :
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

private theorem foldl_push_eq_append_map_bc {α β : Type} (xs : Array α) (init : Array β)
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

private theorem matchCombatPattern_battleCry_eq_foldl (post : Game)
    (batch : Array GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx) :
    matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? =
      (List.range' 0 batch.size 1).foldl (fun hits i =>
        match batch[i]? with
        | some e => hits ++ battleCryAttackHitsAt post src i e
        | none => hits) #[] := by
  unfold matchCombatPattern
  dsimp only [Id.run]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hfold := forIn_list_foldl_id_bc (List.range' 0 batch.size 1) (#[] : Array TriggerMatchPayload)
    (fun hits i =>
      match batch[i]? with
      | some e => hits ++ battleCryAttackHitsAt post src i e
      | none => hits)
  dsimp only [pure, bind] at hfold ⊢
  rw [← hfold]
  congr 1
  · simp [Std.Legacy.Range.size]
  · funext eIdx hits
    cases batch[eIdx]? with
    | none => rfl
    | some e =>
      dsimp only [battleCryAttackHitsAt]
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
                  (.sameAs .this) none matchCtx? =
                (src.id == ((eo.id.bind post.findLiveSourceObject?).getD
                  (damageSourceObjectFromLki eo)).id) := fun eo =>
              evalTriggerPred_battleCry_sameAs_this post src _ srcCtrl none matchCtx?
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
              have hinner := forIn_array_foldl_id_bc m hits (fun h (aObj, tgt) =>
                h.push {
                  eventIdx := eIdx, cause := some aObj,
                  causeController := match tgt with | .player d => some d | _ => none,
                  lastKnownPower := if aObj.id == src.id then some (post.snapshotPower aObj) else none,
                  lastKnownToughness := if aObj.id == src.id then some (post.snapshotToughness aObj) else none,
                  groupSourceId? := some aObj.id })
              dsimp only [Id.run, pure] at hinner ⊢
              rw [hinner, foldl_push_eq_append_map_bc]
          | _ => simp
        | _ => simp

/-- CR 702.91a / CR 310.9b / CR 506.3 / CR 508.1m / CR 508.3a: Exact characterization of
`matchCombatPattern` on a singleton `GameEvent.attackersDeclared turn p decls cause` batch for
Battle cry's `.attacks (.sameAs .this)` pattern: produces one hit for each declaration in `decls`
whose resolved attacker has `id = src.id` (for any `AttackTarget`—player, planeswalker, or
battle). -/
theorem matchCombatPattern_battleCry_singleton_event (post : Game) (turn : Nat) (p : PlayerId)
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
  rw [matchCombatPattern_battleCry_eq_foldl]
  have hget : (#[GameEvent.attackersDeclared turn p decls cause] : Array GameEvent)[0]? =
      some (GameEvent.attackersDeclared turn p decls cause) := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  rfl

/-- CR 702.91a / CR 310.9b / CR 506.3 / CR 508.1m / CR 508.3a: When `src` is declared as a sole
attacker (whether attacking a player, a planeswalker, or a battle), `matchAtomicPattern` for
`battleCryTrigger` produces exactly one hit with `cause = some src`. -/
theorem matchAtomicPattern_battleCry_singleton_self (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId) (atkSnap : EventObject) (tgt : AttackTarget)
    (cause : Option EventCause) (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hres : (atkSnap.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki atkSnap) = src) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p #[(atkSnap, tgt)] cause]
        board src srcCtrl KeywordAbility.battleCryTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_battleCry_eq_matchCombatPattern,
    matchCombatPattern_battleCry_singleton_event post turn p #[(atkSnap, tgt)] cause src srcCtrl matchCtx?]
  have hfm :
      (#[(atkSnap, tgt)].filterMap fun (eo, t) =>
        let aObj := (eo.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki eo)
        if src.id == aObj.id then some (aObj, t) else none) = #[(src, tgt)] := by
    apply Array.ext'
    simp [hres]
  rw [hfm]
  apply Array.ext'
  simp

/-- CR 702.91a / CR 508.1m / CR 508.3a: When `src` is declared attacking alongside any number of
other creatures (`before` and `after` whose resolved attackers all have `id ≠ src.id`),
`matchAtomicPattern` for `battleCryTrigger` fires exactly ONCE for `src` (once per Battle cry
instance per attack declaration, regardless of ally count). -/
theorem matchAtomicPattern_battleCry_with_allies (pre : GameSnapshot) (post : Game)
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
        board src srcCtrl KeywordAbility.battleCryTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? =
      #[{ eventIdx := 0, cause := some src,
          causeController := match tgt with | .player d => some d | _ => none,
          lastKnownPower := some (post.snapshotPower src),
          lastKnownToughness := some (post.snapshotToughness src),
          groupSourceId? := some src.id }] := by
  rw [matchAtomicPattern_battleCry_eq_matchCombatPattern,
    matchCombatPattern_battleCry_singleton_event post turn p (before ++ #[(atkSnap, tgt)] ++ after) cause src srcCtrl matchCtx?]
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

/-- CR 702.91a / CR 508.3a: When no declared attacker in `decls` resolves to `src.id`, another
creature attacking never triggers `src`'s Battle cry (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_battleCry_other_only (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none)
    (hother : ∀ x ∈ decls,
      ((x.1.id.bind post.findLiveSourceObject?).getD (damageSourceObjectFromLki x.1)).id ≠ src.id) :
    matchAtomicPattern pre post #[GameEvent.attackersDeclared turn p decls cause]
        board src srcCtrl KeywordAbility.battleCryTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_battleCry_eq_matchCombatPattern,
    matchCombatPattern_battleCry_singleton_event post turn p decls cause src srcCtrl matchCtx?]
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

/-- CR 508.3a / CR 702.91a: A creature entering the battlefield attacking (`GameEvent.becameAttacking`,
without being declared as an attacker) never triggers Battle cry (`matchAtomicPattern` returns `#[]`). -/
theorem matchAtomicPattern_battleCry_becameAttacking_empty (pre : GameSnapshot) (post : Game)
    (board : Game) (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause)
    (src : GameObject) (srcCtrl : PlayerId)
    (controlLostList : Array (GameObject × PlayerId))
    (matchCtx? : Option TriggerMatchCtx := none) :
    matchAtomicPattern pre post #[GameEvent.becameAttacking turn eo tgt cause]
        board src srcCtrl KeywordAbility.battleCryTrigger (.attacks (.sameAs .this))
        controlLostList matchCtx? = #[] := by
  rw [matchAtomicPattern_battleCry_eq_matchCombatPattern, matchCombatPattern_battleCry_eq_foldl]
  rfl

/-- CR 702.91a / CR 506.4 / CR 508.3a / CR 509.1g–h / CR 509.3c: On any singleton batch whose event
is NOT `.rules (.combat (.attackersDeclared _ _))` (including `becameAttacking`, `blockersDeclared`,
`becameBlocked`, `addedBlockers`, `remainedUnblocked`, and `removedFromCombat`),
`matchCombatPattern` on `.attacks (.sameAs .this)` returns `#[]`. -/
theorem matchCombatPattern_battleCry_singleton_non_attackersDeclared (post : Game)
    (e : GameEvent) (src : GameObject) (srcCtrl : PlayerId)
    (matchCtx? : Option TriggerMatchCtx := none)
    (hnot : ∀ p decls, e.change ≠ .rules (.combat (.attackersDeclared p decls))) :
    matchCombatPattern post #[e] src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx? = #[] := by
  rw [matchCombatPattern_battleCry_eq_foldl]
  have hget : (#[e] : Array GameEvent)[0]? = some e := rfl
  simp only [Array.size_singleton, List.range', List.foldl_cons, List.foldl_nil, hget,
    Array.empty_append]
  unfold battleCryAttackHitsAt
  cases hch : e.change with
  | engine _ => rfl
  | rules r =>
    cases r with
    | combat c =>
      cases c with
      | attackersDeclared p decls => exact absurd hch (hnot p decls)
      | _ => rfl
    | _ => rfl

/-- CR 702.91a / CR 508.1m / CR 508.3a: Across ANY simultaneous `batch : Array GameEvent`,
`matchCombatPattern` on `.attacks (.sameAs .this)` produces exact hit count equal to the sum of
matching `src.id` declarations across all `attackersDeclared` events in `batch`. -/
theorem matchCombatPattern_battleCry_batch_size (post : Game) (batch : Array GameEvent)
    (src : GameObject) (srcCtrl : PlayerId) (matchCtx? : Option TriggerMatchCtx := none) :
    (matchCombatPattern post batch src srcCtrl .perOccurrence
        (.attacks (.sameAs .this)) false matchCtx?).size =
      batch.foldl (fun acc e =>
        acc + (battleCryAttackHitsAt post src 0 e).size) 0 := by
  rw [matchCombatPattern_battleCry_eq_foldl]
  have hszIndep : ∀ (i : Nat) (e : GameEvent),
      (battleCryAttackHitsAt post src i e).size = (battleCryAttackHitsAt post src 0 e).size := by
    intro i e
    unfold battleCryAttackHitsAt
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
        | some e => hits ++ battleCryAttackHitsAt post src i e
        | none => hits) init).size =
      init.size + ((batch.toList.take k).foldl (fun acc e =>
        acc + (battleCryAttackHitsAt post src 0 e).size) 0) := by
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

/-! ### 6. CR 702.91a–b / CR 110.1 / CR 113.6 / CR 506.4 / CR 508.1m / CR 508.3a / CR 508.4 / CR 603.2d / CR 603.4 / CR 702.26b / CR 800.4d — Zone Scope, Unconditional Firing, Doubling, Departed Players & Combat Reducers -/

/-- CR 113.6 / CR 702.91a: `battleCryTrigger` is active exclusively on the battlefield. -/
theorem battleCryTrigger_activeZones_contains_iff (zk : ZoneKind) :
    KeywordAbility.battleCryTrigger.activeZones.contains zk = true ↔ zk = .battlefield := by
  change (#[ZoneKind.battlefield]).contains zk = true ↔ zk = .battlefield
  cases zk <;> (simp [Array.contains]; rfl)

/-- CR 702.91a / CR 603.4: `battleCryTrigger` has no intervening-`"if"` condition, no outer `when`
conditions, and no optional-once-each-turn guard, so `triggerConditionHolds` is unconditionally
`true` (both on triggering and on resolution). -/
theorem triggerConditionHolds_battleCry (g : Game) (controller : PlayerId)
    (cause : Option GameObject := none) (source : Option GameObject := none)
    (causeController : Option PlayerId := none) :
    g.triggerConditionHolds controller KeywordAbility.battleCryTrigger cause source causeController = true := by
  unfold triggerConditionHolds
  simp [KeywordAbility.battleCryTrigger, TriggerPattern.outerWhenConds]
  exact Or.inl rfl

/-- CR 603.2d / CR 702.26b: A non-battlefield (or phased-out) non-emblem permanent receives `0`
extra trigger copies from `Game.extraTriggerCopies`. -/
theorem extraTriggerCopies_nonBattlefield_nonEmblem_bc (g : Game) (controller : PlayerId)
    (source : GameObject) (causeEv? : Option GameEvent := none)
    (matchedPat? : Option TriggerPattern := none)
    (hnotBf : source.isOnBattlefield = false)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false) :
    g.extraTriggerCopies controller source causeEv? matchedPat? = 0 := by
  unfold extraTriggerCopies
  simp [hnotBf, hnotEmb]

private theorem activeEffects_extraTrigger_zero_bc (g : Game) (source : GameObject)
    (hnoEff : ∀ p ∈ g.activeEffects, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) :
    g.activeEffects.foldl (fun acc x =>
      match x.2 with
      | .gameRule (.extraTrigger oid ex) d =>
        if oid == source.id && g.durationActive d then acc + ex else acc
      | _ => acc) 0 = 0 := by
  rw [← Array.foldl_toList]
  suffices ∀ (xs : List (EffectId × ContinuousEffect)),
      (∀ p ∈ xs, ∀ oid ex d, p.2 ≠ .gameRule (.extraTrigger oid ex) d) →
      xs.foldl (fun acc x =>
        match x.2 with
        | .gameRule (.extraTrigger oid ex) d =>
          if oid == source.id && g.durationActive d then acc + ex else acc
        | _ => acc) 0 = 0 by
    exact this g.activeEffects.toList (fun p hp => hnoEff p (Array.mem_toList_iff.mp hp))
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hp := hxs p List.mem_cons_self
    have hstep :
        (match p.2 with
         | .gameRule (.extraTrigger oid ex) d =>
           if oid == source.id && g.durationActive d then 0 + ex else 0
         | _ => 0) = 0 := by
      cases h2 : p.2 with
      | gameRule r d =>
        cases r with
        | extraTrigger oid ex => exact absurd h2 (hp oid ex d)
        | _ => rfl
      | _ => rfl
    rw [hstep]
    exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))

/-- CR 508.3a / CR 603.2d / CR 702.91a: Because Battle cry IS an attack trigger
(`GameEvent.attackersDeclared`), an attack-trigger doubler static
(`.trigger (.extraTrigger sc extra (some (.attackedWith pred minCount false)) incEmb)`)
whose scope matches battlefield permanent `source` adds at least `extra` extra trigger copies
whenever at least one declared attacker in `decls` satisfies `pred`. -/
theorem extraTriggerCopies_battleCry_attackDoubler_adds (g : Game) (controller : PlayerId)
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
      (matchedPat? := some (.attacks (.sameAs .this))) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms,
    GameEvent.attackersDeclared]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change, hscope, hatkMatch]

/-- CR 603.2d / CR 702.91a: A damage-trigger-only doubler static
(`.trigger (.extraTrigger sc extra (some (.dealtDamage ...)) incEmb)`) contributes `0` extra
trigger copies when the triggering event is `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_battleCry_damageDoubler_zero (g : Game) (controller : PlayerId)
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
      (matchedPat? := some (.attacks (.sameAs .this))) = 0 := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hperms,
    GameEvent.attackersDeclared]
  have h2 := activeEffects_extraTrigger_zero_bc g source hnoEff
  have hadd0 : ∀ (a b : Nat), a = 0 → b = 0 → a + b = 0 := by intro a b ha hb; omega
  refine hadd0 _ _ ?_ h2
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, GameEvent.change]

/-- CR 603.2d / CR 702.91a: An event-agnostic permanent trigger doubler static
(`.trigger (.extraTrigger sc extra none incEmb)`) whose scope matches battlefield permanent `source`
adds at least `extra` extra trigger copies on `GameEvent.attackersDeclared`. -/
theorem extraTriggerCopies_battleCry_unfilteredDoubler_adds (g : Game)
    (controller : PlayerId) (source doubler : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (sc : ObjectFilter) (extra : Nat) (incEmb : Bool)
    (hsrcBf : source.isOnBattlefield = true)
    (hnotEmb : (source.zone == .command && (g.baseCard source).types.isEmpty) = false)
    (hperms : g.permanentsOf controller = #[doubler])
    (hstat : g.staticAbilities doubler =
      #[.ruleModifying none (.trigger (.extraTrigger sc extra none incEmb))])
    (hscope : g.matchesStaticScopeFull doubler controller source sc = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnotEmb, hperms]
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  simp only [← Array.foldl_toList]
  simp [hstat, RuleModification.flatten, hscope]

/-- CR 603.2d / CR 702.91a: An active `.gameRule (.extraTrigger source.id extra) d` continuous
effect with `g.durationActive d = true` adds at least `extra` copies to `g.extraTriggerCopies`
for a battlefield permanent `source`. -/
theorem extraTriggerCopies_battleCry_activeEffect_adds (g : Game)
    (controller : PlayerId) (source : GameObject)
    (causeEv? : Option GameEvent) (matchedPat? : Option TriggerPattern)
    (eid : EffectId) (extra : Nat) (d : EffectDuration)
    (hsrcBf : source.isOnBattlefield = true)
    (heff : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ g.activeEffects)
    (hdur : g.durationActive d = true) :
    g.extraTriggerCopies controller source (causeEv? := causeEv?) (matchedPat? := matchedPat?) ≥ extra := by
  unfold extraTriggerCopies
  simp only [hsrcBf, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hge :
      g.activeEffects.foldl (fun acc (_, eff) =>
        match eff with
        | .gameRule (.extraTrigger oid ex) d' =>
          if oid == source.id && g.durationActive d' then acc + ex else acc
        | _ => acc) 0 ≥ extra := by
    rw [← Array.foldl_toList]
    have hmem : (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈
        g.activeEffects.toList := Array.mem_toList_iff.mpr heff
    have hmono : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc := by
      intro xs
      induction xs with
      | nil => intro acc; exact Nat.le_refl _
      | cons p rest ih =>
        intro acc
        simp only [List.foldl_cons]
        have hstep :
            (match p.2 with
             | .gameRule (.extraTrigger oid ex) d' =>
               if oid == source.id && g.durationActive d' then acc + ex else acc
             | _ => acc) ≥ acc := by
          cases p.2 with
          | gameRule r d' =>
            cases r with
            | extraTrigger oid ex =>
              by_cases hc : (oid == source.id && g.durationActive d') = true
              · simp [hc]
              · simp [hc]
            | _ => exact Nat.le_refl _
          | _ => exact Nat.le_refl _
        exact Nat.le_trans hstep (ih _)
    suffices haux : ∀ (xs : List (EffectId × ContinuousEffect)) (acc : Nat),
        (eid, ContinuousEffectSpec.gameRule (.extraTrigger source.id extra) d) ∈ xs →
        xs.foldl (fun a (_, eff) =>
          match eff with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then a + ex else a
          | _ => a) acc ≥ acc + extra by
      have h0 := haux g.activeEffects.toList 0 hmem
      rw [Nat.zero_add] at h0
      exact h0
    intro xs
    induction xs with
    | nil => intro _ h; cases h
    | cons p rest ih =>
      intro acc hy
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hy with rfl | hrest
      · simp only [beq_self_eq_true, hdur, Bool.and_self, ↓reduceIte]
        exact hmono rest (acc + extra)
      · let acc' : Nat :=
          match p.2 with
          | .gameRule (.extraTrigger oid ex) d' =>
            if oid == source.id && g.durationActive d' then acc + ex else acc
          | _ => acc
        have hstep : acc' ≥ acc := by
          dsimp only [acc']
          cases p.2 with
          | gameRule r d' =>
            cases r with
            | extraTrigger oid ex =>
              by_cases hc : (oid == source.id && g.durationActive d') = true
              · simp [hc]
              · simp [hc]
            | _ => exact Nat.le_refl _
          | _ => exact Nat.le_refl _
        have hrec := ih acc' hrest
        exact Nat.le_trans (Nat.add_le_add_right hstep extra) hrec
  exact Nat.le_trans hge (Nat.le_add_left _ _)

/-- CR 800.4d / CR 702.91a: `enqueueWaitingTriggers` drops any waiting trigger whose controller
has lost or left the game (`g.stillInGame wt.controller = false`), leaving `g` unchanged when
all candidate triggers belong to departed players. -/
theorem enqueueWaitingTriggers_departed_noop_bc (g : Game) (wts : Array WaitingTrigger)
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
theorem mem_battlefield_iff_bc (g : Game) (o : GameObject) :
    o ∈ g.battlefield ↔ o ∈ g.zoneObjects .battlefield ∧ o.status.phasedOut = false := by
  unfold Game.battlefield
  rw [Array.mem_filter]
  simp

/-- CR 110.1 / CR 702.26b: Phased-out permanents are excluded from `g.battlefield`. -/
theorem not_mem_battlefield_of_phasedOut_bc (g : Game) (o : GameObject)
    (hph : o.status.phasedOut = true) :
    o ∉ g.battlefield := by
  rw [mem_battlefield_iff_bc]
  intro h
  rw [hph] at h
  exact Bool.noConfusion h.2

private theorem zoneKind_beq_battlefield_iff_bc (zk : ZoneKind) :
    (zk == ZoneKind.battlefield) = true ↔ zk = .battlefield := by
  cases zk <;> decide

private theorem zone_eq_battlefield_of_mem_zoneObjects_battlefield_bc (g : Game) (o : GameObject)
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
            exact (zoneKind_beq_battlefield_iff_bc _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_battlefield_iff_bc _).mp (Array.mem_filter.mp ho).2
    · exact (zoneKind_beq_battlefield_iff_bc _).mp (Array.mem_filter.mp ho).2
  cases hz : o.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 110.1 / CR 702.26b: Every object in `g.battlefield` satisfies `o.isOnBattlefield = true`. -/
theorem isOnBattlefield_of_mem_battlefield_bc (g : Game) (o : GameObject)
    (ho : o ∈ g.battlefield) :
    o.isOnBattlefield = true := by
  rcases (mem_battlefield_iff_bc g o).mp ho with ⟨hz, hph⟩
  have hzone := zone_eq_battlefield_of_mem_zoneObjects_battlefield_bc g o hz
  simp [GameObject.isOnBattlefield, hzone, hph]
  rfl

/-- CR 508.1m / CR 702.91a: Applying a singleton `CombatEvent.attackersDeclared p #[(atk, tgt)]`
to an attacker found at index `i` in `g.objects` sets `status.attackingTarget = some tgt` and
`status.attacking = true`. -/
theorem applyCombatEvent_attackersDeclared_singleton_sets_attacking_bc (g : Game) (p : PlayerId)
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

/-- CR 508.4 / CR 702.91a: Applying `CombatEvent.becameAttacking eo tgt` to a creature entering
the battlefield attacking at index `i` sets `status.attackingTarget = some tgt` and
`status.attacking = true`—so although entering attacking never triggers Battle cry (CR 508.3a),
the creature IS an attacking creature for any Battle cry trigger that resolves while it is on the
battlefield. -/
theorem applyCombatEvent_becameAttacking_sets_attacking_bc (g : Game) (eo : EventObject)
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
theorem applyCombatEvent_removedFromCombat_clears_attacking_bc (g : Game) (eo : EventObject)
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
          { (g.objects[i']'hi).status with
            attackingTarget := none, blocking := #[], blocked := false } }
        hi rfl rfl).objects.size := by
      simp [Game.setObjectAt, hi]
    refine ⟨hi', ?_, ?_, ?_, ?_⟩
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt, Status.attacking]
    · simp [Game.setObjectAt]
    · simp [Game.setObjectAt]
  next h' =>
    exact absurd (h'.symm.trans hfind) (by simp)

/-! ### 7. CR 702.91a / CR 110.1 / CR 113.7a / CR 400.7 / CR 506.4 / CR 508.4 / CR 611.2c / CR 700.7 / CR 702.26b — Resolution-Time Affected-Creature Selection -/

/-- The exact array of phased-in battlefield creatures currently attacking whose `ObjectId` differs
from `srcId`, evaluated at Battle cry trigger resolution (CR 702.91a / CR 611.2c). -/
def battleCryAffectedCreatures (g : Game) (srcId : ObjectId) : Array GameObject :=
  g.battlefield.filter fun o =>
    o.id != srcId && g.isCreature o && (o.status.attacking || o.lkiLayer6.any (·.attacking))

/-- CR 702.91a / CR 110.1 / CR 611.2c / CR 702.26b: Exact membership characterization for
`g.battleCryAffectedCreatures srcId`. -/
theorem mem_battleCryAffectedCreatures_iff (g : Game) (srcId : ObjectId) (o : GameObject) :
    o ∈ g.battleCryAffectedCreatures srcId ↔
      o ∈ g.battlefield ∧ o.id ≠ srcId ∧ g.isCreature o = true ∧
        (o.status.attacking = true ∨ o.lkiLayer6.any (·.attacking) = true) := by
  unfold battleCryAffectedCreatures
  rw [Array.mem_filter]
  simp [bne_iff_ne, and_assoc]

/-- CR 702.91a: The creature with Battle cry itself (`src.id = srcId`) is NEVER included in
`g.battleCryAffectedCreatures srcId`—Battle cry buffs only *other* attacking creatures. -/
theorem not_mem_battleCryAffectedCreatures_self (g : Game) (srcId : ObjectId) (src : GameObject)
    (hid : src.id = srcId) :
    src ∉ g.battleCryAffectedCreatures srcId := by
  rw [mem_battleCryAffectedCreatures_iff]
  intro h
  exact h.2.1 hid

/-- CR 702.91a / CR 506.4: A non-attacking creature (or a creature removed from combat before
Battle cry resolves, with `status.attacking = false` and `lkiLayer6 = none`) is excluded from
`g.battleCryAffectedCreatures srcId`. -/
theorem not_mem_battleCryAffectedCreatures_of_not_attacking (g : Game) (srcId : ObjectId)
    (o : GameObject) (hnotAtk : o.status.attacking = false) (hnoLki : o.lkiLayer6 = none) :
    o ∉ g.battleCryAffectedCreatures srcId := by
  rw [mem_battleCryAffectedCreatures_iff]
  intro h
  rcases h.2.2.2 with hatk | hlki
  · rw [hnotAtk] at hatk; exact Bool.noConfusion hatk
  · simp [hnoLki] at hlki

/-- CR 702.91a: Noncreature permanents (`g.isCreature o = false`) are excluded from
`g.battleCryAffectedCreatures srcId`. -/
theorem not_mem_battleCryAffectedCreatures_of_not_creature (g : Game) (srcId : ObjectId)
    (o : GameObject) (hnc : g.isCreature o = false) :
    o ∉ g.battleCryAffectedCreatures srcId := by
  rw [mem_battleCryAffectedCreatures_iff]
  intro h
  rw [hnc] at h
  exact Bool.noConfusion h.2.2.1

/-- CR 702.26b / CR 702.91a: Phased-out permanents are excluded from
`g.battleCryAffectedCreatures srcId`. -/
theorem not_mem_battleCryAffectedCreatures_of_phasedOut (g : Game) (srcId : ObjectId)
    (o : GameObject) (hph : o.status.phasedOut = true) :
    o ∉ g.battleCryAffectedCreatures srcId := by
  rw [mem_battleCryAffectedCreatures_iff]
  intro h
  exact not_mem_battlefield_of_phasedOut_bc g o hph h.1

/-- CR 702.91a / CR 508.4 / CR 611.2c: Every other phased-in battlefield creature currently
attacking (`o ∈ g.battlefield`, `o.id ≠ srcId`, `g.isCreature o = true`,
`o.status.attacking = true`) belongs to `g.battleCryAffectedCreatures srcId`—with no controller
restriction (CR 702.91a `"each other attacking creature"`), including creatures that entered the
battlefield attacking before resolution (CR 508.4 / 611.2c). -/
theorem mem_battleCryAffectedCreatures_of_other_attacking_creature (g : Game) (srcId : ObjectId)
    (o : GameObject) (hbf : o ∈ g.battlefield) (hne : o.id ≠ srcId)
    (hcr : g.isCreature o = true) (hatk : o.status.attacking = true) :
    o ∈ g.battleCryAffectedCreatures srcId :=
  (mem_battleCryAffectedCreatures_iff g srcId o).mpr ⟨hbf, hne, hcr, Or.inl hatk⟩

/-- CR 702.91a / CR 110.1 / CR 113.7a / CR 400.7 / CR 611.2c / CR 700.7 / CR 702.26b: Evaluating
`resolveLiveObjects g (interpEnv g ctx) KeywordAbility.battleCryAffectedExpr` yields exactly
`g.battleCryAffectedCreatures sid` whenever `ctx.sourceId = some sid` and
`g.currentTriggerLkiObjects = #[]`—independently of whether `sid` is still on the battlefield,
still attacking, phased out, has lost Battle cry, or has ceased to be a creature. -/
theorem resolveLiveObjects_battleCryAffected_eq (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid) :
    resolveLiveObjects g (interpEnv g ctx) KeywordAbility.battleCryAffectedExpr =
      g.battleCryAffectedCreatures sid := by
  unfold resolveLiveObjects EvalExpr.evalObjects KeywordAbility.battleCryAffectedExpr
  rw [EvalExpr.evalObjectsWith_battleCry_affected_sourceId EvalExpr.fullOps g (interpEnv g ctx) sid
    (by simp [interpEnv, EvalEnv.ofInterpCtx])
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hlki])
    (fun _ => rfl) rfl
    (by simp [interpEnv, EvalEnv.ofInterpCtx, hsid])]
  rw [array_filterMap_map_live_bc]
  rfl

/-- Every element of `g.battleCryAffectedCreatures sid` is phased in on the battlefield, so filtering
by `isOnBattlefield` is the identity. -/
theorem battleCryAffectedCreatures_filter_isOnBattlefield (g : Game) (sid : ObjectId) :
    (g.battleCryAffectedCreatures sid).filter (·.isOnBattlefield) =
      g.battleCryAffectedCreatures sid := by
  apply Array.ext'
  rw [Array.toList_filter]
  apply List.filter_eq_self.mpr
  intro o ho
  have hmem := Array.mem_toList_iff.mp ho
  exact isOnBattlefield_of_mem_battlefield_bc g o
    ((mem_battleCryAffectedCreatures_iff g sid o).mp hmem).1

/-! ### 8. CR 702.91a–b / CR 113.7a / CR 400.7 / CR 514.2 / CR 611.2a,c / CR 613.4c–d / CR 700.7 / CR 702.26b — Resolution, Lock-In, Layer 7c–7d & Cleanup Expiry -/

/-- CR 611.2a / CR 702.91a: `DurationExpr.untilEndOfTurn` always evaluates to
`some EffectDuration.untilEndOfTurn`. -/
theorem evalDuration_untilEndOfTurn_bc (g : Game) (env : EvalEnv) :
    EvalExpr.evalDuration g env .untilEndOfTurn = some .untilEndOfTurn := rfl

/-- CR 702.91a / CR 611.2c / CR 613.4c: `ContinuousEffectSpec.pump oid 1 0` is an object-locked
Layer 7c `+1/+0` power-only modification lasting until end of turn. -/
theorem pump_battleCry_spec (oid : ObjectId) :
    ContinuousEffectSpec.pump oid 1 0 =
      .layered (.objects #[oid]) (.ptModify 1 0) .untilEndOfTurn := rfl

/-- CR 702.91a: `battleCryTrigger.effect.body` is an `installEffect` of an `.applyContinuous`
until-end-of-turn `+1/+0` modification on `KeywordAbility.battleCryAffectedExpr`. -/
theorem battleCryTrigger_body_eq :
    KeywordAbility.battleCryTrigger.effect.body =
      .installEffect (.applyContinuous .untilEndOfTurn
        KeywordAbility.battleCryAffectedExpr (.modifyPT (.const 1) (.const 0))) := rfl

/-- CR 702.91a / CR 611.2c: When no other attacking creature is phased in on the battlefield at
resolution time (`g.battleCryAffectedCreatures sid = #[]`, e.g., attacking alone or all other
attackers left combat/battlefield before resolution), resolving Battle cry installs NO continuous
effects and returns `(g, none)`. -/
theorem execInstallEffect_battleCry_empty (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hempty : g.battleCryAffectedCreatures sid = #[]) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn
          KeywordAbility.battleCryAffectedExpr (.modifyPT (.const 1) (.const 0))) =
      (g, none) := by
  unfold KeywordAbility.battleCryAffectedExpr
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_inZones]
  dsimp only
  change (if ((resolveLiveObjects g (interpEnv g ctx) KeywordAbility.battleCryAffectedExpr).filter
      (·.isOnBattlefield)).isEmpty = true then (g, none) else _) = (g, none)
  rw [resolveLiveObjects_battleCryAffected_eq g ctx sid hlki hsid,
    battleCryAffectedCreatures_filter_isOnBattlefield, hempty]
  rfl

/-- CR 702.91a / CR 113.7a / CR 400.7 / CR 611.2a,c / CR 700.7 / CR 702.26b: When at least one
other attacking creature is phased in on the battlefield at resolution time
(`(g.battleCryAffectedCreatures sid).isEmpty = false`), resolving Battle cry installs
`g'.pumpPermanent cur 1 0` on every creature in `g.battleCryAffectedCreatures sid` inside a single
batch (`succeeded = true`, `movedCount = live.size`)—with NO check that `sid` is still on the
battlefield, still attacking, still has Battle cry, or is still a creature. -/
theorem execInstallEffect_battleCry_nonempty (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (hne : (g.battleCryAffectedCreatures sid).isEmpty = false) :
    let live := g.battleCryAffectedCreatures sid
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn
          KeywordAbility.battleCryAffectedExpr (.modifyPT (.const 1) (.const 0))) =
      (g.withBatch (some (interpCause g ctx)) fun g' =>
        live.foldl (fun g' o =>
          match g'.findObject? o.id with
          | some cur => if cur.isOnBattlefield then g'.pumpPermanent cur 1 0 else g'
          | none => g') g',
       some { objects := live.map (·.id), movedCount := live.size, succeeded := true }) := by
  dsimp only
  unfold KeywordAbility.battleCryAffectedExpr
  rw [execInstallEffect_applyContinuous_modifyPT_const_untilEndOfTurn_inZones]
  dsimp only
  have hlive :
      (resolveLiveObjects g (interpEnv g ctx)
        (.inZones .battlefield (.all #[.otherThan .this, .hasType .creature, .combatRole .attacking]))).filter
        (·.isOnBattlefield) = g.battleCryAffectedCreatures sid := by
    change (resolveLiveObjects g (interpEnv g ctx) KeywordAbility.battleCryAffectedExpr).filter
        (·.isOnBattlefield) = g.battleCryAffectedCreatures sid
    rw [resolveLiveObjects_battleCryAffected_eq g ctx sid hlki hsid,
      battleCryAffectedCreatures_filter_isOnBattlefield]
  simp only [hlive, hne, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  rfl

/-- CR 702.91a / CR 611.2a,c: Specialization of `execInstallEffect_battleCry_nonempty` when a
single other attacking creature `ally` is on the battlefield (`g.battleCryAffectedCreatures sid = #[ally]`),
installing `pumpPermanent cur 1 0` for `ally` inside a single batch. -/
theorem execInstallEffect_battleCry_singleton_ally (g : Game) (ctx : InterpCtx) (sid : ObjectId)
    (ally : GameObject)
    (hlki : g.currentTriggerLkiObjects = #[]) (hsid : ctx.sourceId = some sid)
    (haff : g.battleCryAffectedCreatures sid = #[ally]) :
    execInstallEffect g ctx
        (.applyContinuous .untilEndOfTurn
          KeywordAbility.battleCryAffectedExpr (.modifyPT (.const 1) (.const 0))) =
      (g.withBatch (some (interpCause g ctx)) (fun g' =>
         match g'.findObject? ally.id with
         | some cur => if cur.isOnBattlefield then g'.pumpPermanent cur 1 0 else g'
         | none => g'),
       some { objects := #[ally.id], movedCount := 1, succeeded := true }) := by
  have hne : (g.battleCryAffectedCreatures sid).isEmpty = false := by simp [haff]
  rw [execInstallEffect_battleCry_nonempty g ctx sid hlki hsid hne]
  rw [haff]
  simp

/-- CR 702.91a: `Game.pumpPermanent g o 1 0` creates the exact `.pump o.id 1 0` continuous effect
and appends a `+1/+0` log message. -/
theorem pumpPermanent_battleCry_eq (g : Game) (o : GameObject) :
    g.pumpPermanent o 1 0 =
      let g1 := g.createEffect (.pump o.id 1 0)
      g1.logMsg s!"{g1.name o} gets {signedStat 1}/{signedStat 0} until end of turn" := by
  unfold pumpPermanent
  simp [toString]

/-- CR 702.91a / CR 611.2a: Applying `ContinuousEffectEvent.created eid (.pump oid 1 0)` appends
`(eid, .pump oid 1 0)` to `g.activeEffects`. -/
theorem applyContinuousEffectEvent_created_battleCryPump (g : Game) (eid : EffectId)
    (oid : ObjectId) :
    (g.applyContinuousEffectEvent (.created eid (.pump oid 1 0))).activeEffects =
      g.activeEffects.push (eid, .pump oid 1 0) := rfl

/-- CR 611.2c / CR 702.91a: `scopeMatches (.objects #[oid]) o` reduces directly to `oid == o.id`. -/
theorem scopeMatches_objects_singleton_bc (g : Game) (oid : ObjectId) (o : GameObject)
    (eid? : Option EffectId := none) (dur? : Option EffectDuration := none) :
    g.scopeMatches (.objects #[oid]) o (eid? := eid?) (dur? := dur?) = (oid == o.id) := by
  unfold scopeMatches
  exact array_singleton_contains_objId_bc oid o.id

/-- CR 611.2a / CR 702.91a: `EffectDuration.untilEndOfTurn` is always active until cleanup expiry. -/
theorem durationActive_untilEndOfTurn_bc (g : Game) :
    g.durationActive .untilEndOfTurn = true := rfl

private def layerSummaryStepBc (ls : LayerSummary) (s : ContinuousEffectSpec) : LayerSummary :=
  match s with
  | .layered sc eff _ =>
    match eff with
    | .copy _ => { ls with hasCopy := true }
    | .control _ => { ls with hasControl := true }
    | .text _ => { ls with hasText := true }
    | .setName _ => { ls with hasSetName := true }
    | .types mode _ subs _ _ remSubs _ _ _ =>
      let isBasicSet :=
        mode == .set &&
          let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
          !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
      { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet }
    | .colors .. => { ls with hasColor := true }
    | .abilities add rem =>
      let hasGrantStat := !add.staticAbilities.isEmpty
      let isRemAll := rem == .all
      let hasStat := isRemAll || hasGrantStat
      let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
      let isCw := match sc with | .creaturesWithout _ => true | _ => false
      { ls with
        hasAbilities := true
        hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
        hasStaticAbilities := ls.hasStaticAbilities || hasStat
        hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
        hasCwAbilities := ls.hasCwAbilities || isCw
        hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
        hasBasicLandSet := ls.hasBasicLandSet || hasBasic }
    | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
      { ls with hasPtSet := true }
    | .ptModify .. | .ptCda .pumpPerArtifact =>
      { ls with hasPtModify := true }
    | .ptSwitch =>
      { ls with hasPtSwitch := true }
  | .permission _ (.colorlessGrant ..) _ =>
    { ls with hasColorlessGrant := true }
  | .gameRule (.cantHaveKeywords _ _ kws) _ =>
    if !kws.isEmpty then { ls with hasCantHaveKeywords := true } else ls
  | _ => ls

private theorem layerSummary_eq_foldl_bc (g : Game) :
    g.layerSummary =
      g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepBc ls s) {} := by
  unfold Game.layerSummary
  by_cases hemp : g.activeEffects.isEmpty = true
  · have hnil : g.activeEffects = #[] := Array.isEmpty_iff.mp hemp
    simp [hnil]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hf : (forIn g.activeEffects ({} : LayerSummary)
        (fun p ls => pure (ForInStep.yield (layerSummaryStepBc ls p.2))) : Id LayerSummary) =
        pure (g.activeEffects.foldl (fun ls (_, s) => layerSummaryStepBc ls s) {}) :=
      forIn_array_foldl_id_bc g.activeEffects {} (fun ls p => layerSummaryStepBc ls p.2)
    have hbody :
        ∀ (p : EffectId × ContinuousEffectSpec) (ls : LayerSummary),
          (match p with
           | (_, s) =>
             match s with
             | .layered sc eff _ =>
               match eff with
               | .copy _ => pure (ForInStep.yield { ls with hasCopy := true })
               | .control _ => pure (ForInStep.yield { ls with hasControl := true })
               | .text _ => pure (ForInStep.yield { ls with hasText := true })
               | .setName _ => pure (ForInStep.yield { ls with hasSetName := true })
               | .types mode _ subs _ _ remSubs _ _ _ =>
                 let isBasicSet :=
                   mode == .set &&
                     let landSubs := subs.filter (fun sub => sub.kind == .land && !remSubs.contains sub)
                     !landSubs.isEmpty && landSubs.all CardSubtype.isBasicLandType
                 pure (ForInStep.yield { ls with hasType := true, hasBasicLandSet := ls.hasBasicLandSet || isBasicSet })
               | .colors .. => pure (ForInStep.yield { ls with hasColor := true })
               | .abilities add rem =>
                 let hasGrantStat := !add.staticAbilities.isEmpty
                 let isRemAll := rem == .all
                 let hasStat := isRemAll || hasGrantStat
                 let hasBasic := add.staticAbilities.any (staticIsBasicLandSet 3)
                 let isCw := match sc with | .creaturesWithout _ => true | _ => false
                 pure (ForInStep.yield { ls with
                   hasAbilities := true
                   hasAbilityRemovalAll := ls.hasAbilityRemovalAll || isRemAll
                   hasStaticAbilities := ls.hasStaticAbilities || hasStat
                   hasGrantedStaticAbilities := ls.hasGrantedStaticAbilities || hasGrantStat
                   hasCwAbilities := ls.hasCwAbilities || isCw
                   hasIronFist := ls.hasIronFist || add.ironFistTapGrants > 0
                   hasBasicLandSet := ls.hasBasicLandSet || hasBasic })
               | .ptSet .. | .powerSet _ | .toughnessSet _ | .ptCda .cardsInHandPower =>
                 pure (ForInStep.yield { ls with hasPtSet := true })
               | .ptModify .. | .ptCda .pumpPerArtifact =>
                 pure (ForInStep.yield { ls with hasPtModify := true })
               | .ptSwitch =>
                 pure (ForInStep.yield { ls with hasPtSwitch := true })
             | .permission _ (.colorlessGrant ..) _ =>
               pure (ForInStep.yield { ls with hasColorlessGrant := true })
             | .gameRule (.cantHaveKeywords _ _ kws) _ =>
               if !kws.isEmpty then pure (ForInStep.yield { ls with hasCantHaveKeywords := true })
               else pure (ForInStep.yield ls)
             | _ => pure (ForInStep.yield ls) : Id _) =
          pure (ForInStep.yield (layerSummaryStepBc ls p.2)) := by
      rintro ⟨_, s⟩ ls
      cases s with
      | layered sc eff d =>
        cases eff with
        | ptCda c => cases c <;> rfl
        | _ => rfl
      | permission _ pr _ =>
        cases pr <;> rfl
      | gameRule gr _ =>
        cases gr with
        | cantHaveKeywords _ _ kws =>
          dsimp only [layerSummaryStepBc]
          split <;> rfl
        | _ => rfl
      | _ => rfl
    dsimp only [Id.run, bind, pure] at hf ⊢
    rw [← hf]
    congr 1
    funext p ls
    exact hbody p ls

/-- CR 702.91a / CR 613.4c: Pushing a Battle cry `+1/+0` pump effect onto `g.activeEffects`
sets `layerSummary.hasPtModify := true` and leaves every other `LayerSummary` flag unchanged. -/
theorem layerSummary_push_battleCryPump (g : Game) (eid : EffectId) (oid : ObjectId) :
    ({ g with activeEffects := g.activeEffects.push (eid, .pump oid 1 0) }).layerSummary =
      { g.layerSummary with hasPtModify := true } := by
  rw [layerSummary_eq_foldl_bc, layerSummary_eq_foldl_bc, Array.foldl_push]
  rfl

/-- CR 613.4c: LKI snapshots always have `pumpOf = (0, 0)`. -/
theorem pumpOf_lkiSnapshot_bc (g : Game) (o : GameObject) (hlki : o.isLkiSnapshot = true) :
    g.pumpOf o = (0, 0) := by
  unfold pumpOf
  simp [hlki]

private theorem layerSummaryStepBc_hasPtModify_mono (ls : LayerSummary) (s : ContinuousEffectSpec)
    (h : ls.hasPtModify = true) :
    (layerSummaryStepBc ls s).hasPtModify = true := by
  cases s with
  | layered sc eff d =>
    cases eff with
    | ptCda c => cases c <;> simp [layerSummaryStepBc, h]
    | _ => simp [layerSummaryStepBc, h]
  | permission _ pr _ =>
    cases pr <;> simp [layerSummaryStepBc, h]
  | gameRule gr _ =>
    cases gr with
    | cantHaveKeywords _ _ kws =>
      dsimp only [layerSummaryStepBc]
      split <;> simp [h]
    | _ => simp [layerSummaryStepBc, h]
  | _ => simp [layerSummaryStepBc, h]

private theorem layerSummary_hasPtModify_of_mem_battleCryPump (g : Game) (eid : EffectId)
    (oid : ObjectId)
    (hmem : (eid, ContinuousEffectSpec.pump oid 1 0) ∈ g.activeEffects) :
    g.layerSummary.hasPtModify = true := by
  rw [layerSummary_eq_foldl_bc, ← Array.foldl_toList]
  have hmemL := Array.mem_toList_iff.mpr hmem
  suffices ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      (eid, ContinuousEffectSpec.pump oid 1 0) ∈ xs →
      (xs.foldl (fun acc (_, s) => layerSummaryStepBc acc s) ls).hasPtModify = true from
    this g.activeEffects.toList {} hmemL
  have hkeep : ∀ (xs : List (EffectId × ContinuousEffect)) (ls : LayerSummary),
      ls.hasPtModify = true →
      (xs.foldl (fun acc (_, s) => layerSummaryStepBc acc s) ls).hasPtModify = true := by
    intro xs
    induction xs with
    | nil => intro ls h; exact h
    | cons p rest ih =>
      intro ls h
      simp only [List.foldl_cons]
      exact ih _ (layerSummaryStepBc_hasPtModify_mono ls p.2 h)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro ls h
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hkeep rest _ rfl
    · exact ih _ hrest

/-- CR 702.91a / CR 613.4c: A single active Battle cry `+1/+0` pump on `o.id` contributes
exactly `(1, 0)` (power-only, toughness unchanged) to `g.pumpOf o`. -/
theorem pumpOf_singleton_battleCry_affected (g : Game) (eid : EffectId) (o : GameObject)
    (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = #[(eid, .pump o.id 1 0)]) :
    g.pumpOf o = (1, 0) := by
  have hpt : g.layerSummary.hasPtModify = true :=
    layerSummary_hasPtModify_of_mem_battleCryPump g eid o.id (by simp [heff])
  unfold pumpOf
  simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
  rw [← Array.foldl_toList]
  simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_bc, durationActive_untilEndOfTurn_bc]

/-- CR 702.91a / CR 613.4c: A single active Battle cry `+1/+0` pump on `oid` contributes
`(0, 0)` to any other creature `o'` with `o'.id ≠ oid` (such as the Battle cry source itself,
a non-attacking creature, or a creature entering attacking after resolution). -/
theorem pumpOf_singleton_battleCry_other (g : Game) (eid : EffectId) (oid : ObjectId)
    (o' : GameObject) (hne : oid ≠ o'.id)
    (heff : g.activeEffects = #[(eid, .pump oid 1 0)]) :
    g.pumpOf o' = (0, 0) := by
  unfold pumpOf
  by_cases hskip : (o'.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
  · simp [hskip]
  · simp only [hskip, heff]
    rw [← Array.foldl_toList]
    simp [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_bc,
      durationActive_untilEndOfTurn_bc, beq_false_of_ne hne]

/-- CR 702.91a–b / CR 613.4c: Multiple resolved Battle cry triggers `eids : Array EffectId` on
`oid` (whether from multiple Battle cry instances on one attacker per CR 702.91b or multiple
attacking creatures with Battle cry per CR 702.91a) accumulate additively into
`(Int.ofNat eids.size, 0)` (power-only, toughness unchanged) on `o` when `o.id = oid`, and
`(0, 0)` on any other object `o'` with `o'.id ≠ oid`. -/
theorem pumpOf_battleCry_multi (g : Game) (oid : ObjectId) (o : GameObject)
    (eids : Array EffectId) (hnotLki : o.isLkiSnapshot = false)
    (heff : g.activeEffects = eids.map fun eid => (eid, ContinuousEffectSpec.pump oid 1 0)) :
    g.pumpOf o = if oid == o.id then (Int.ofNat eids.size, 0) else (0, 0) := by
  by_cases hemp : eids.isEmpty = true
  · have hnil : eids = #[] := Array.isEmpty_iff.mp hemp
    have hact : g.activeEffects = #[] := by simp [heff, hnil]
    have hnoPt : g.layerSummary.hasPtModify = false := by
      rw [layerSummary_eq_foldl_bc, hact]; rfl
    unfold pumpOf
    simp [hnotLki, hnoPt, hnil]
  · have hne : eids.size > 0 := by
      cases hsz : eids.size with
      | zero => exact absurd (Array.isEmpty_iff_size_eq_zero.mpr hsz) hemp
      | succ _ => exact Nat.zero_lt_succ _
    have hmem0 : (eids[0], ContinuousEffectSpec.pump oid 1 0) ∈ g.activeEffects := by
      rw [heff]
      exact Array.mem_map.mpr ⟨eids[0], Array.getElem_mem hne, rfl⟩
    have hpt : g.layerSummary.hasPtModify = true :=
      layerSummary_hasPtModify_of_mem_battleCryPump g eids[0] oid hmem0
    unfold pumpOf
    simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, heff]
    rw [← Array.foldl_toList, Array.toList_map, List.foldl_map]
    suffices ∀ (xs : List EffectId) (ap atg : Int),
        xs.foldl (fun (acc : Int × Int) (eid : EffectId) =>
          if g.scopeMatches (.objects #[oid]) o (eid? := some eid) (dur? := some .untilEndOfTurn) &&
              g.durationActive .untilEndOfTurn then
            (acc.1 + 1, acc.2 + 0)
          else acc) (ap, atg) =
        if oid == o.id then (ap + Int.ofNat xs.length, atg) else (ap, atg) by
      have h := this eids.toList 0 0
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
            (ap + 1, atg + 0)
           else (ap, atg)) =
          if oid == o.id then (ap + 1, atg) else (ap, atg) := by
        simp [scopeMatches_objects_singleton_bc, durationActive_untilEndOfTurn_bc]
      rw [hstep]
      cases hEq : (oid == o.id) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := ih ap atg
        simpa [hEq] using hrec
      | true =>
        simp only [↓reduceIte]
        have hrec := ih (ap + 1) atg
        simp only [hEq, ↓reduceIte] at hrec
        rw [hrec]
        simp only [List.length_cons, Int.ofNat_eq_natCast]
        exact Prod.ext (by omega) rfl

/-- CR 611.2c (Lock-in invariance): Once Battle cry triggers have resolved and installed their
object-locked `.pump oid 1 0` effects in `activeEffects`, ANY subsequent combat or board changes
(moving from `g₁, o₁` to `g₂, o₂` with matching `activeEffects` and `o₁.id = o₂.id`) leave `pumpOf`
identically unchanged (`g₁.pumpOf o₁ = g₂.pumpOf o₂`). -/
theorem pumpOf_battleCry_locked_in_combat_invariance (g₁ g₂ : Game) (oid : ObjectId)
    (o₁ o₂ : GameObject) (eids : Array EffectId)
    (hid : o₁.id = o₂.id)
    (hnotLki1 : o₁.isLkiSnapshot = false) (hnotLki2 : o₂.isLkiSnapshot = false)
    (heff1 : g₁.activeEffects = eids.map fun eid => (eid, ContinuousEffectSpec.pump oid 1 0))
    (heff2 : g₂.activeEffects = g₁.activeEffects) :
    g₁.pumpOf o₁ = g₂.pumpOf o₂ := by
  rw [pumpOf_battleCry_multi g₁ oid o₁ eids hnotLki1 heff1,
    pumpOf_battleCry_multi g₂ oid o₂ eids hnotLki2 (heff2.trans heff1), hid]

/-- Predicate for active effects whose `scopeMatches` and `durationActive` are purely object-locked
and `.untilEndOfTurn` (covering `.pump` and `.ptSwitch` effects), so appending a Battle cry pump
effect leaves their `pumpOf` and `switchCnt` evaluations unchanged. -/
def isEotObjectPtOrSwitchEffectBc : ContinuousEffectSpec → Bool
  | .layered (.objects _) (.ptModify _ _) .untilEndOfTurn => true
  | .layered (.objects _) .ptSwitch .untilEndOfTurn => true
  | _ => false

/-- CR 702.91a–b / CR 613.4c: Pushing a Battle cry `+1/+0` pump onto any `g` whose existing active
effects are object-locked until-end-of-turn P/T-modify or P/T-switch effects adds exactly `(1, 0)`
to `g.pumpOf o` (increasing power by `1` while leaving toughness unchanged) when `o.id = oid`, and
leaves `g.pumpOf o` unchanged otherwise. -/
theorem pumpOf_push_battleCry_of_ptOrSwitch (g : Game) (eid : EffectId) (oid : ObjectId)
    (o : GameObject) (hnotLki : o.isLkiSnapshot = false)
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectBc p.2 = true) :
    let g' := { g with activeEffects := g.activeEffects.push (eid, .pump oid 1 0) }
    g'.pumpOf o =
      if oid == o.id then ((g.pumpOf o).1 + 1, (g.pumpOf o).2) else g.pumpOf o := by
  dsimp only
  let g' : Game := { g with activeEffects := g.activeEffects.push (eid, .pump oid 1 0) }
  have hpt' : g'.layerSummary.hasPtModify = true := by
    change ({ g with activeEffects := g.activeEffects.push (eid, .pump oid 1 0) }).layerSummary.hasPtModify = true
    rw [layerSummary_push_battleCryPump]
  have hstepEq : ∀ (acc : Int × Int) (p : EffectId × ContinuousEffectSpec),
      p ∈ g.activeEffects →
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g'.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) =
      (match p.2 with
       | .layered scope (.ptModify pw tg) d =>
         let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
         if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
             g.durationActive d then
           (acc.1 + pw, acc.2 + tg)
         else acc
       | _ => acc) := by
    intro acc p hp
    have hok := honly p hp
    cases h2 : p.2 with
    | layered sc eff d =>
      cases sc with
      | objects ids =>
        cases eff with
        | ptModify pw tg =>
          cases d with
          | untilEndOfTurn =>
            simp [scopeMatches, durationActive_untilEndOfTurn_bc]
          | _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
        | ptSwitch => rfl
        | _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
      | _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
    | _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
  have hfoldEq :
      g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = g.pumpOf o := by
    have hfoldSame :
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g'.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) =
        g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
          match p.2 with
          | .layered scope (.ptModify pw tg) d =>
            let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
            if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                g.durationActive d then
              (acc.1 + pw, acc.2 + tg)
            else acc
          | _ => acc) (0, 0) := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Int × Int),
          (∀ p ∈ xs, p ∈ g.activeEffects) →
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g'.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc =
          xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) acc by
        exact this g.activeEffects.toList (0, 0) (fun p hp => Array.mem_toList_iff.mp hp)
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        rw [hstepEq acc p (hxs p List.mem_cons_self)]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    rw [hfoldSame]
    by_cases hpt : g.layerSummary.hasPtModify = true
    · unfold pumpOf
      simp only [hnotLki, hpt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have hnoPt : ∀ p ∈ g.activeEffects, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d := by
        intro p hp sc pw tg d hEq
        have hhas : g.layerSummary.hasPtModify = true := by
          rw [layerSummary_eq_foldl_bc, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBc acc s) ls).hasPtModify = true from
            this g.activeEffects.toList {} hmemL
          have hkeep : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtModify = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBc acc s) ls).hasPtModify = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (layerSummaryStepBc_hasPtModify_mono ls q.2 h)
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeep rest _ (by simp [hEq, layerSummaryStepBc])
            · exact ih _ hrest
        exact hpt hhas
      have hzero :
          g.activeEffects.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
            match p.2 with
            | .layered scope (.ptModify pw tg) d =>
              let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
              if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                  g.durationActive d then
                (acc.1 + pw, acc.2 + tg)
              else acc
            | _ => acc) (0, 0) = (0, 0) := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, ∀ sc pw tg d, p.2 ≠ .layered sc (.ptModify pw tg) d) →
            xs.foldl (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
              match p.2 with
              | .layered scope (.ptModify pw tg) d =>
                let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                    g.durationActive d then
                  (acc.1 + pw, acc.2 + tg)
                else acc
              | _ => acc) (0, 0) = (0, 0) by
          exact this g.activeEffects.toList (fun p hp => hnoPt p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hstep0 :
              (match p.2 with
               | .layered scope (.ptModify pw tg) d =>
                 let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
                 if !isUntilTurn && g.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
                     g.durationActive d then
                   (0 + pw, 0 + tg)
                 else (0, 0)
               | _ => (0, 0)) = (0, 0) := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptModify pw tg => exact absurd h2 (hxs p List.mem_cons_self sc pw tg d)
              | _ => rfl
            | _ => rfl
          rw [hstep0]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      rw [hzero]
      unfold pumpOf
      simp [hnotLki, hpt]
  change g'.pumpOf o = _
  conv => lhs; unfold pumpOf
  simp only [hnotLki, hpt', Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change (g.activeEffects.push (eid, .pump oid 1 0)).foldl
      (fun (acc : Int × Int) (p : EffectId × ContinuousEffectSpec) =>
        match p.2 with
        | .layered scope (.ptModify pw tg) d =>
          let isUntilTurn := match d with | .untilNextTurnOf _ => true | _ => false
          if !isUntilTurn && g'.scopeMatches scope o (eid? := some p.1) (dur? := some d) &&
              g'.durationActive d then
            (acc.1 + pw, acc.2 + tg)
          else acc
        | _ => acc) (0, 0) = _
  rw [Array.foldl_push, hfoldEq]
  simp only [ContinuousEffectSpec.pump, scopeMatches_objects_singleton_bc,
    durationActive_untilEndOfTurn_bc, Bool.not_false, Bool.true_and, Bool.and_true, Int.add_zero]

private theorem mem_battlefieldAndEmblems_of_mem_battlefield_bc (g : Game) (src : GameObject)
    (hbf : src ∈ g.battlefield) : src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  by_cases hemp : (g.zoneObjects .command).isEmpty = true
  · simp [hemp, hbf]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List GameObject) (acc : Array GameObject),
        src ∈ acc →
        src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc from
      this (g.zoneObjects .command).toList g.battlefield hbf
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc

private theorem mem_battlefieldAndEmblems_of_mem_command_emblem_bc (g : Game) (src : GameObject)
    (hcmd : src ∈ g.zoneObjects .command) (hemb : Game.isCommandActiveCard src (g.baseCard src) = true) :
    src ∈ g.battlefieldAndEmblems := by
  unfold Game.battlefieldAndEmblems
  have hne : (g.zoneObjects .command).isEmpty = false := by
    by_cases hemp : (g.zoneObjects .command).isEmpty = true
    · rw [Array.isEmpty_iff.mp hemp] at hcmd
      simp at hcmd
    · exact Bool.eq_false_iff.mpr hemp
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [← Array.foldl_toList]
  have hkeep : ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ acc →
      src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc := by
    intro xs
    induction xs with
    | nil => intro _ h; exact h
    | cons x rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split
      · exact Array.mem_push.mpr (Or.inl hacc)
      · exact hacc
  suffices ∀ (xs : List GameObject) (acc : Array GameObject),
      src ∈ xs →
      src ∈ xs.foldl (fun acc o => if Game.isCommandActiveCard o (g.baseCard o) then acc.push o else acc) acc from
    this (g.zoneObjects .command).toList g.battlefield (Array.mem_toList_iff.mpr hcmd)
  intro xs
  induction xs with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro acc hmem
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp only [hemb, ↓reduceIte]
      exact hkeep rest _ (Array.mem_push_self)
    · exact ih _ hrest

private theorem zoneKind_beq_command_iff_bc (zk : ZoneKind) :
    (zk == ZoneKind.command) = true ↔ zk = .command := by
  cases zk <;> decide

private theorem zone_eq_command_of_mem_zoneObjects_command_bc (g : Game) (src : GameObject)
    (hsrc : src ∈ g.zoneObjects .command) : src.zone = .command := by
  have hkind : src.zone.kind = .command := by
    dsimp only [Game.zoneObjects] at hsrc
    split at hsrc
    · split at hsrc
      · rcases Array.mem_filterMap.mp hsrc with ⟨id, _, hmap⟩
        split at hmap
        · split at hmap
          next hk =>
            cases Option.some.inj hmap
            exact (zoneKind_beq_command_iff_bc _).mp hk
          next => cases hmap
        · cases hmap
      · exact (zoneKind_beq_command_iff_bc _).mp (Array.mem_filter.mp hsrc).2
    · exact (zoneKind_beq_command_iff_bc _).mp (Array.mem_filter.mp hsrc).2
  cases hz : src.zone <;> simp [hz, Zone.kind] at hkind ⊢

/-- CR 702.91a–b / CR 613.4c–d: Full Layer 7a–7d P/T evaluation (`snapshotPT`, `power`, `toughness`)
on a clean face-up creature `o` (no printed P/T CDA, no Layer 7b base-setting effects, no
battlefield/emblem static P/T-modifying abilities, no `.ptCda .pumpPerArtifact` effects) under
any combination of object-locked until-end-of-turn Battle cry pumps and `switchCnt` Layer 7d
`.ptSwitch` effects on `o.id`:
- Layer 7c adds `g.pumpOf o` (`+1/+0` per resolved Battle cry instance) BEFORE Layer 7d switches
  P/T.
- When `switchCnt % 2 = 0` (including no switches), `g.snapshotPT o = (preP, preT)`.
- When `switchCnt % 2 = 1` (odd Layer 7d P/T switch), `g.snapshotPT o = (preT, preP)` (CR 613.4c
  before CR 613.4d). -/
theorem snapshotPT_battleCry_layer7c_7d (g : Game) (o : GameObject)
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
    (honly : ∀ p ∈ g.activeEffects, isEotObjectPtOrSwitchEffectBc p.2 = true) :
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
    g.toughness o = (if switchCnt % 2 == 1 then preP else preT) := by
  have hnoPeerBase : ∀ (pred : StaticAbility → Bool),
      g.hasPeerOrEmblemStaticLayer6 o pred (some false) = false := by
    intro pred
    unfold Game.hasPeerOrEmblemStaticLayer6
    by_cases hst : isStackAbilityObj o = true
    · simp [hst]
    · simp only [hst, Bool.false_eq_true, ↓reduceIte, Option.getD_some]
      have hbf : g.battlefield.any (fun src =>
          !src.status.faceDown &&
            let bc := g.fastBaseCard false src
            !bc.staticAbilities.isEmpty &&
              bc.staticAbilities.any (staticMayAffectTargetLayer6 src o pred)) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        have hmem := mem_battlefieldAndEmblems_of_mem_battlefield_bc g src (Array.mem_toList_iff.mp hsrc)
        have ⟨hpr, _, _, hnr⟩ := hnoBfStatic src hmem
        cases hfd : src.status.faceDown
        · simp [Game.fastBaseCard, hfd, hnr, hpr]
        · simp
      have hcmd : (g.zoneObjects .command).any (fun src =>
          !src.printed.staticAbilities.isEmpty &&
            Game.isCommandActiveCard src src.printed &&
            src.printed.staticAbilities.any fun ab =>
              if o.isOnBattlefield then
                pred ab || staticTransitivelyGrants pred 3 ab
              else
                (staticMayAffectZone o.zone.kind ab && pred ab) ||
                  staticTransitivelyGrants (fun s => staticMayAffectZone o.zone.kind s && pred s) 3 ab) = false := by
        rw [← Array.any_toList]
        simp only [List.any_eq_false]
        intro src hsrc
        by_cases hty : Game.isCommandActiveCard src src.printed = true
        · have hsrcCmd : src ∈ g.zoneObjects .command := Array.mem_toList_iff.mp hsrc
          have hbcSrc : Game.isCommandActiveCard src (g.baseCard src) = true := by
            have hbcEq : g.baseCard src = src.printed := by
              unfold Game.baseCard Game.copiableValues Game.unmaskedCopiableValues Game.isFaceDownMasked
              have hz := zone_eq_command_of_mem_zoneObjects_command_bc g src hsrcCmd
              have hnotFd : (src.status.faceDown && (src.zone == .battlefield || src.zone == .stack)) = false := by
                rw [hz]
                cases src.status.faceDown <;> rfl
              simp only [hnotFd, Bool.false_eq_true, ↓reduceIte]
              have hcmdNeBf : (Zone.command == Zone.battlefield) = false := rfl
              cases src.isLkiSnapshot <;> simp [hz, hcmdNeBf, hnoCopy]
            rw [hbcEq]
            exact hty
          have hmem := mem_battlefieldAndEmblems_of_mem_command_emblem_bc g src hsrcCmd hbcSrc
          have ⟨hpr, _, _, _⟩ := hnoBfStatic src hmem
          simp [hpr]
        · simp [hty]
      have hor0 : ∀ (a b : Bool), a = false → b = false → (a || b) = false := by
        intro a b ha hb; simp [ha, hb]
      exact hor0 _ _ hbf hcmd
  have hart : g.artifactCountPump o = (0, 0) := by
    unfold artifactCountPump
    by_cases hskip : (!o.isOnBattlefield || o.isLkiSnapshot || !g.layerSummary.hasPtModify) = true
    · simp [hskip]
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      have hmult : g.activeEffects.foldl (fun cnt x =>
          match x.2 with
          | .layered sc (.ptCda .pumpPerArtifact) d =>
            if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 = 0 := by
        rw [← Array.foldl_toList]
        suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
            (∀ p ∈ xs, isEotObjectPtOrSwitchEffectBc p.2 = true) →
            xs.foldl (fun cnt x =>
              match x.2 with
              | .layered sc (.ptCda .pumpPerArtifact) d =>
                if g.scopeMatches sc o (eid? := some x.1) (dur? := some d) && g.durationActive d then
                  cnt + 1
                else cnt
              | _ => cnt) 0 = 0 by
          exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons p rest ih =>
          intro hxs
          simp only [List.foldl_cons]
          have hok := hxs p List.mem_cons_self
          have hstep :
              (match p.2 with
               | .layered sc (.ptCda .pumpPerArtifact) d =>
                 if g.scopeMatches sc o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                   0 + 1
                 else 0
               | _ => 0) = 0 := by
            cases h2 : p.2 with
            | layered sc eff d =>
              cases eff with
              | ptCda _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
              | _ => rfl
            | _ => rfl
          rw [hstep]
          exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
      have hite : ∀ (k : Nat) (b : Int × Int), k = 0 →
          (if (k == 0) = true then ((0 : Int), (0 : Int)) else b) = (0, 0) := by
        intro k b hk; subst hk; rfl
      exact hite _ _ hmult
  have huntilTurn : g.activeEffects.foldl (fun acc (eid, s) =>
      match s with
      | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
        if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
          addStats acc (pw, tg)
        else acc
      | _ => acc) (0, 0) = (0, 0) := by
    rw [← Array.foldl_toList]
    suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
        (∀ p ∈ xs, isEotObjectPtOrSwitchEffectBc p.2 = true) →
        xs.foldl (fun acc (eid, s) =>
          match s with
          | .layered scope (.ptModify pw tg) (.untilNextTurnOf p) =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some (.untilNextTurnOf p)) then
              addStats acc (pw, tg)
            else acc
          | _ => acc) (0, 0) = (0, 0) by
      exact this g.activeEffects.toList (fun p hp => honly p (Array.mem_toList_iff.mp hp))
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons p rest ih =>
      intro hxs
      simp only [List.foldl_cons]
      have hok := hxs p List.mem_cons_self
      have hstep :
          (match p.2 with
           | .layered scope (.ptModify pw tg) (.untilNextTurnOf q) =>
             if g.scopeMatches scope o (eid? := some p.1) (dur? := some (.untilNextTurnOf q)) then
               addStats (0, 0) (pw, tg)
             else (0, 0)
           | _ => (0, 0)) = (0, 0) := by
        cases h2 : p.2 with
        | layered sc eff d =>
          cases eff with
          | ptModify _ _ =>
            cases d with
            | untilNextTurnOf _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
            | _ => rfl
          | _ => rfl
        | _ => rfl
      rw [hstep]
      exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hswitchEq :
      (if !g.layerSummary.hasPtSwitch then 0
       else
         g.activeEffects.foldl (fun cnt (eid, s) =>
           match s with
           | .layered scope .ptSwitch d =>
             if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
               cnt + 1
             else cnt
           | _ => cnt) 0) =
      g.activeEffects.foldl (fun cnt (_, s) =>
        match s with
        | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
          if ids.contains o.id then cnt + 1 else cnt
        | _ => cnt) 0 := by
    have hfoldSame :
        g.activeEffects.foldl (fun cnt (eid, s) =>
          match s with
          | .layered scope .ptSwitch d =>
            if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
              cnt + 1
            else cnt
          | _ => cnt) 0 =
        g.activeEffects.foldl (fun cnt (_, s) =>
          match s with
          | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
            if ids.contains o.id then cnt + 1 else cnt
          | _ => cnt) 0 := by
      rw [← Array.foldl_toList, ← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (acc : Nat),
          (∀ p ∈ xs, isEotObjectPtOrSwitchEffectBc p.2 = true) →
          xs.foldl (fun cnt (eid, s) =>
            match s with
            | .layered scope .ptSwitch d =>
              if g.scopeMatches scope o (eid? := some eid) (dur? := some d) && g.durationActive d then
                cnt + 1
              else cnt
            | _ => cnt) acc =
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) acc by
        exact this g.activeEffects.toList 0 (fun p hp => honly p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons p rest ih =>
        intro acc hxs
        simp only [List.foldl_cons]
        have hok := hxs p List.mem_cons_self
        have hstep :
            (match p.2 with
             | .layered scope .ptSwitch d =>
               if g.scopeMatches scope o (eid? := some p.1) (dur? := some d) && g.durationActive d then
                 acc + 1
               else acc
             | _ => acc) =
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then acc + 1 else acc
             | _ => acc) := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases eff with
            | ptSwitch =>
              cases sc with
              | objects ids =>
                cases d with
                | untilEndOfTurn =>
                  simp [scopeMatches, durationActive_untilEndOfTurn_bc]
                | _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
              | _ => simp [h2, isEotObjectPtOrSwitchEffectBc] at hok
            | _ => cases sc <;> rfl
          | _ => rfl
        rw [hstep]
        exact ih _ (fun q hq => hxs q (List.mem_cons_of_mem p hq))
    by_cases hsw : g.layerSummary.hasPtSwitch = true
    · simp only [hsw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hfoldSame
    · simp only [hsw, Bool.not_false, ↓reduceIte]
      have hnoSw : ∀ p ∈ g.activeEffects, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn := by
        intro p hp ids hEq
        have hhas : g.layerSummary.hasPtSwitch = true := by
          rw [layerSummary_eq_foldl_bc, ← Array.foldl_toList]
          have hmemL := Array.mem_toList_iff.mpr hp
          have hmonoSw : ∀ (ls : LayerSummary) (s : ContinuousEffectSpec),
              ls.hasPtSwitch = true → (layerSummaryStepBc ls s).hasPtSwitch = true := by
            intro ls s h
            cases s with
            | layered _ eff _ =>
              cases eff with
              | ptCda c => cases c <;> simp [layerSummaryStepBc, h]
              | _ => simp [layerSummaryStepBc, h]
            | permission _ pr _ => cases pr <;> simp [layerSummaryStepBc, h]
            | gameRule gr _ =>
              cases gr with
              | cantHaveKeywords _ _ _ => dsimp only [layerSummaryStepBc]; split <;> simp [h]
              | _ => simp [layerSummaryStepBc, h]
            | _ => simp [layerSummaryStepBc, h]
          have hkeepSw : ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              ls.hasPtSwitch = true →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBc acc s) ls).hasPtSwitch = true := by
            intro xs
            induction xs with
            | nil => intro _ h; exact h
            | cons q rest ih =>
              intro ls h
              simp only [List.foldl_cons]
              exact ih _ (hmonoSw ls q.2 h)
          suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)) (ls : LayerSummary),
              p ∈ xs →
              (xs.foldl (fun acc (_, s) => layerSummaryStepBc acc s) ls).hasPtSwitch = true from
            this g.activeEffects.toList {} hmemL
          intro xs
          induction xs with
          | nil => intro _ h; cases h
          | cons q rest ih =>
            intro ls h
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp h with rfl | hrest
            · exact hkeepSw rest _ (by simp [hEq, layerSummaryStepBc])
            · exact ih _ hrest
        exact hsw hhas
      symm
      rw [← Array.foldl_toList]
      suffices ∀ (xs : List (EffectId × ContinuousEffectSpec)),
          (∀ p ∈ xs, ∀ ids, p.2 ≠ .layered (.objects ids) .ptSwitch .untilEndOfTurn) →
          xs.foldl (fun cnt (_, s) =>
            match s with
            | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
              if ids.contains o.id then cnt + 1 else cnt
            | _ => cnt) 0 = 0 by
        exact this g.activeEffects.toList (fun p hp => hnoSw p (Array.mem_toList_iff.mp hp))
      intro xs
      induction xs with
      | nil => intro _; rfl
      | cons p rest ih =>
        intro hxs
        simp only [List.foldl_cons]
        have hstep :
            (match p.2 with
             | .layered (.objects ids) .ptSwitch .untilEndOfTurn =>
               if ids.contains o.id then 0 + 1 else 0
             | _ => 0) = 0 := by
          cases h2 : p.2 with
          | layered sc eff d =>
            cases sc with
            | objects ids =>
              cases eff with
              | ptSwitch =>
                cases d with
                | untilEndOfTurn => exact absurd h2 (hxs p List.mem_cons_self ids)
                | _ => rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
        rw [hstep]
        exact ih (fun q hq => hxs q (List.mem_cons_of_mem p hq))
  have hmain0 :=
    snapshotPT_of_clean_layer7 g o hnotLki hfaceUp hnoCopy hnoPtSet hnoGrantStat hnoCda
      hnoPeerBase hart huntilTurn
      (fun src h => let ⟨a, b, c, _⟩ := hnoBfStatic src h; ⟨a, b, c⟩)
      (hnotRoom := hnotRoom) (hnoOffBfPt := hnoOffBfPt)
  let baseP := o.printed.powerValue.getD 0
  let baseT := o.printed.toughnessValue.getD 0
  let cN : Int := (o.status.plusOnePlusOne : Int) - (o.status.minusOneMinusOne : Int)
  let m01 : Int := (o.status.counters.count .minusZeroMinusOne : Int)
  let preP := baseP + (g.pumpOf o).1 + cN
  let preT := baseT + (g.pumpOf o).2 + (cN - m01)
  have hmain := hmain0.trans
    (congrArg (fun k => if k % 2 == 1 then (preT, preP) else (preP, preT)) hswitchEq)
  refine ⟨hmain, ?_, ?_⟩
  · unfold power snapshotPower
    rw [hmain]
    split <;> rfl
  · unfold toughness snapshotToughness
    rw [hmain]
    split <;> rfl

/-- CR 702.91a / CR 514.2: A Battle cry pump's duration is `.untilEndOfTurn`. -/
theorem duration_pump_battleCry (oid : ObjectId) :
    (ContinuousEffectSpec.pump oid 1 0).duration = .untilEndOfTurn := rfl

/-- CR 514.2 / CR 702.91a: `EffectDuration.untilEndOfTurn.endsAtCleanup = true`. -/
theorem endsAtCleanup_untilEndOfTurn_bc :
    EffectDuration.untilEndOfTurn.endsAtCleanup = true := rfl

/-- CR 514.2 / CR 702.91a: `effectEndsAtCleanup` classifies every Battle cry pump as expiring
during the cleanup step. -/
theorem effectEndsAtCleanup_battleCryPump (oid : ObjectId) :
    effectEndsAtCleanup (.pump oid 1 0) = true := rfl

/-- CR 514.2 / CR 702.91a: `effectObject?` recovers `some oid` for every Battle cry pump on `oid`. -/
theorem effectObject?_battleCryPump (oid : ObjectId) :
    effectObject? (.pump oid 1 0) = some oid := rfl

/-- CR 514.2 / CR 702.91a: Every Battle cry pump satisfies BOTH cleanup expiry predicates used in
`Turns.clearEOT`: per-object `expireObjectUntilEotEffects`
(`effectEndsAtCleanup e && effectObject? e == some o.id`) and global `expireMatching`
(`| .layered _ (.copy ..) _ | .layered _ (.control _) _ => false | .layered _ _ d | .gameRule _ d => d.endsAtCleanup | _ => false`). -/
theorem cleanupExpirePreds_battleCryPump (o : GameObject) :
    let e := ContinuousEffectSpec.pump o.id 1 0
    (effectEndsAtCleanup e && effectObject? e == some o.id) = true ∧
    (match e with
     | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
     | .layered _ _ d | .gameRule _ d => d.endsAtCleanup
     | _ => false) = true := by
  dsimp only
  rw [effectEndsAtCleanup_battleCryPump, effectObject?_battleCryPump]
  simp [ContinuousEffectSpec.pump, EffectDuration.endsAtCleanup]

/-- CR 514.2 / CR 702.91a: Expiring `eid` on a state whose sole active effect is a Battle cry pump
`(eid, .pump o.id 1 0)` empties `activeEffects` and restores `pumpOf o` to `(0, 0)`. -/
theorem applyContinuousEffectEvent_expired_battleCryPump_restores (g : Game) (eid : EffectId)
    (o : GameObject)
    (heff : g.activeEffects = #[(eid, .pump o.id 1 0)]) :
    let g' := g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 0)))
    g'.activeEffects = #[] ∧ g'.pumpOf o = (0, 0) := by
  have hfind : g.activeEffects.findIdx? (·.1 == eid) = some 0 := by
    simp [heff]
  have hact : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 0)))).activeEffects = #[] := by
    unfold applyContinuousEffectEvent
    dsimp only
    split
    next hnone => exact absurd (hnone.symm.trans hfind) (by simp)
    next idx hsome =>
      have hidx : idx = 0 := Option.some.inj (hsome.symm.trans hfind)
      subst hidx
      simp [heff]
  refine ⟨hact, ?_⟩
  have hnoPt : (g.applyContinuousEffectEvent (.expired eid (some (.pump o.id 1 0)))).layerSummary.hasPtModify = false := by
    rw [layerSummary_eq_foldl_bc, hact]
    rfl
  unfold pumpOf
  rw [hnoPt]
  simp

end Game
end Mtg.Engine
