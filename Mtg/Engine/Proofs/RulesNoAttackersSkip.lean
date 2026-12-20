import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreActions

/-!
# CR 508.8 Skipping Declare Blockers and Combat Damage Proofs (`Mtg.Engine.Proofs.RulesNoAttackersSkip`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every clause
of **CR 508.8** (6 November 2026 Comprehensive Rules):

> **508.8.** If no creatures are declared as attackers or put onto the
> battlefield attacking, skip the declare blockers and combat damage steps.

The suite is organized into five sections:

1. **Combat Step & Phase Metadata (`Turn.lean`, `Turns.lean`,
   `Layers/CombatQueries.lean`, `Timing.lean`, CR 506.1 / 508.8)**:
   - `Step.declareAttackers_phase`, `Step.declareBlockers_phase`,
     `Step.combatDamage_phase`, `Step.endOfCombat_phase`,
     `Step.declareAttackers_isCombatPhase`,
     `Step.declareBlockers_isCombatPhase`, `Step.combatDamage_isCombatPhase`,
     `Step.endOfCombat_isCombatPhase`, `Step.declareAttackers_next?`,
     `Step.declareBlockers_next?`, `Step.combatDamage_next?`,
     `Step.declareAttackers_orderIndex`, `Step.declareBlockers_orderIndex`,
     `Step.combatDamage_orderIndex`, `Step.endOfCombat_orderIndex`,
     `Game.isPhaseStartStep_declareAttackers`,
     `Game.isPhaseStartStep_declareBlockers`,
     `Game.isPhaseStartStep_combatDamage`, `Game.isPhaseStartStep_endOfCombat`,
     `Game.nextStepIsExtraCombat_of_declareAttackers`,
     `Game.nextStepIsExtraCombat_of_declareBlockers`,
     `Game.playersReceivePriority_of_declareAttackers`,
     `Game.playersReceivePriority_of_declareBlockers`,
     `Game.playersReceivePriority_of_combatDamage`,
     `Game.playersReceivePriority_of_endOfCombat`.

2. **Event Classifiers, Combat Event Slice & `hadAttackersThisCombat`
   Characterization (`Turns.lean`, CR 508.8 / 508.1 / 508.4 / 500.8)**:
   - `Game.isAttackerEnteredCombatEvent_attackersDeclared_iff`,
     `Game.isAttackerEnteredCombatEvent_attackersDeclared_empty`,
     `Game.isAttackerEnteredCombatEvent_becameAttacking`,
     `Game.isAttackerEnteredCombatEvent_removedFromCombat`,
     `Game.isAttackerEnteredCombatEvent_blockersDeclared`,
     `Game.isAttackerEnteredCombatEvent_becameBlocked`,
     `Game.isAttackerEnteredCombatEvent_addedBlockers`,
     `Game.isAttackerEnteredCombatEvent_remainedUnblocked`,
     `Game.isAttackerEnteredCombatEvent_damageAssigned`,
     `Game.isAttackerEnteredCombatEvent_turn`,
     `Game.isAttackerEnteredCombatEvent_player`,
     `Game.isAttackerEnteredCombatEvent_engine`,
     `Game.isCombatPhaseBoundaryEvent_phaseBegan_combat_iff`,
     `Game.isCombatPhaseBoundaryEvent_phaseEnded_combat_iff`,
     `Game.isCombatPhaseBoundaryEvent_of_ne_turn`,
     `Game.isCombatPhaseBoundaryEvent_of_combat`,
     `Game.isCombatPhaseBoundaryEvent_of_engine`,
     `Game.isDeclareAttackersStepBeganEvent_iff`,
     `Game.isDeclareAttackersStepBeganEvent_of_ne_turn`,
     `Game.isDeclareAttackersStepBeganEvent_of_engine`.
   - `Game.currentCombatEventSlice_eq_extract_of_last_boundary`,
     `Game.currentCombatEventSlice_of_no_boundary_last_stepBegan`,
     `Game.currentCombatEventSlice_of_no_boundary_no_stepBegan`,
     `Game.currentCombatEventSlice_mem_after_boundary`,
     `Game.currentCombatEventSlice_excludes_before_combat_boundary`.
   - `Game.hadAttackersThisCombat_of_ne_declareAttackers`,
     `Game.hadAttackersThisCombat_iff_of_declareAttackers`,
     `Game.hadAttackersThisCombat_false_iff_of_declareAttackers`,
     `Game.hadAttackersThisCombat_of_live_attacker`,
     `Game.hadAttackersThisCombat_of_attackersDeclared_in_slice`,
     `Game.hadAttackersThisCombat_of_becameAttacking_in_slice`,
     `Game.hadAttackersThisCombat_false_in_extra_combat_after_prior_combat_attackers`,
     `Game.hadAttackersThisCombat_false_when_only_prior_turn_events`.

3. **Event-Journal Reducers, Batch/Mana-Pool Invariants & Attacker
   Declaration/Removal Persistence (`ZoneReducers.lean`, `PlayerReducers.lean`,
   `ApplyChange.lean`, `TriggerMatch/Batch.lean`, `Leaving/Permanent.lean`,
   `Combat.lean`, CR 508.8 / 506.4 / 508.1 / 508.4 / 703.4q)**:
   - `Game.applyCombatEvent_becameAttacking_sets_attacking`,
     `Game.applyCombatEvent_removedFromCombat_clears_attacking_preserves_events`,
     `Game.applyTurnEvent_stepEnded_declareAttackers_eq`,
     `Game.applyTurnEvent_stepEnded_declareBlockers_eq`,
     `Game.applyTurnEvent_stepBegan_endOfCombat_step`,
     `Game.applyTurnEvent_stepBegan_declareBlockers_step`,
     `Game.applyTurnEvent_stepBegan_combatDamage_step`.
   - `Game.CombatSlicePreserved`,
     `Game.CombatSlicePreserved.refl`,
     `Game.CombatSlicePreserved.trans`,
     `Game.CombatSlicePreserved.preserves_slice_any`,
     `Game.CombatSlicePreserved.preserves_hadAttackersThisCombat_false`,
     `Game.CombatSlicePreserved.preserves_hadAttackersThisCombat_of_slice_any`,
     `Game.logMsg_preserves_hadAttackersThisCombat`,
     `Game.closeBatch_combatSlicePreserved`,
     `Game.flushPendingPfeCheck_preserves_hadAttackersThisCombat`,
     `Game.finishOpenBatchSync_combatSlicePreserved`,
     `Game.record_attackersDeclared_makes_hadAttackersThisCombat`,
     `Game.record_becameAttacking_makes_hadAttackersThisCombat`,
     `Game.record_attackersDeclared_empty_preserves_hadAttackersThisCombat_false`,
     `Game.record_removedFromCombat_combatSlicePreserved`,
     `Game.record_removedFromCombat_preserves_hadAttackersThisCombat_true`,
     `Game.record_removedFromCombat_preserves_hadAttackersThisCombat_false`,
     `Game.record_manaEmptied_preserves_hadAttackersThisCombat`,
     `Game.emptyManaPools_eq_self_of_empty`,
     `Game.emptyManaPools_step_combatSlicePreserved`,
     `Game.declareAttackersWith_empty_eq_commit`.

4. **Turn-Machine Step Advancement, Full Skip Pipeline & Non-Skip Continuation
   (`Turns.lean`, `Combat.lean`, `CombatAssignment.lean`, CR 508.8 / 509.1 /
   510.1 / 800.4j)**:
   - `Game.stepTurnMachineWith_beginStepBody_declareAttackers_alive`,
     `Game.stepTurnMachineWith_beginStepBody_declareAttackers_departed`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_skip`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_skip_emptyMana`,
     `Game.stepTurnMachineWith_beginStepCont_endOfCombat_from_declareAttackers`,
     `Game.stepTurnMachineWith_beginStep_endOfCombat`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_endOfCombat`,
     `Game.stepTurnMachineWith_beginStepBody_endOfCombat`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip_of_declared`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip_of_becameAttacking`,
     `Game.stepTurnMachineWith_beginStepCont_declareBlockers_from_declareAttackers`,
     `Game.stepTurnMachineWith_beginStep_declareBlockers`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_declareBlockers`,
     `Game.stepTurnMachineWith_beginStepBody_declareBlockers_emptyAttackers`,
     `Game.stepTurnMachineWith_advanceStep_declareBlockers_to_combatDamage`,
     `Game.creaturesAssigningCombatDamage_empty_of_no_combatants`,
     `Game.stepTurnMachineWith_beginStepBody_combatDamage_emptyCombatants`.

5. **Priority Passing & Trampoline Step Integration (`PriorityActions.lean`,
   `Trampoline.lean`, CR 508.8 / 117.4 / 500.2)**:
   - `Game.pass_declareAttackers_all_passed_calls_advanceStep`,
     `Game.stepTrampolineOnceWith_advanceStep_declareAttackers_skip`,
     `Game.stepTrampolineOnceWith_advanceStep_declareAttackers_noSkip`,
     `Game.stepTrampolineOnceWith_beginStepCont_endOfCombat_from_declareAttackers`,
     `Game.stepTrampolineOnceWith_beginStep_endOfCombat`,
     `Game.stepTrampolineOnceWith_beginStepAfterPhaseBegan_endOfCombat`,
     `Game.stepTrampolineOnceWith_beginStepBody_endOfCombat`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqStepNAS : LawfulBEq Step where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqPhaseNAS : LawfulBEq Phase where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

/-! ## Section 1: Combat Step & Phase Metadata (`Turn.lean`, `Turns.lean`, `Layers/CombatQueries.lean`, `Timing.lean`) -/

theorem Step.declareAttackers_phase : Step.declareAttackers.phase = .combat := rfl
theorem Step.declareBlockers_phase : Step.declareBlockers.phase = .combat := rfl
theorem Step.combatDamage_phase : Step.combatDamage.phase = .combat := rfl
theorem Step.endOfCombat_phase : Step.endOfCombat.phase = .combat := rfl

theorem Step.declareAttackers_isCombatPhase : Step.declareAttackers.isCombatPhase = true := rfl
theorem Step.declareBlockers_isCombatPhase : Step.declareBlockers.isCombatPhase = true := rfl
theorem Step.combatDamage_isCombatPhase : Step.combatDamage.isCombatPhase = true := rfl
theorem Step.endOfCombat_isCombatPhase : Step.endOfCombat.isCombatPhase = true := rfl

theorem Step.declareAttackers_next? : Step.declareAttackers.next? = some .declareBlockers := rfl
theorem Step.declareBlockers_next? : Step.declareBlockers.next? = some .combatDamage := rfl
theorem Step.combatDamage_next? : Step.combatDamage.next? = some .endOfCombat := rfl

theorem Step.declareAttackers_orderIndex : Step.declareAttackers.orderIndex = 5 := rfl
theorem Step.declareBlockers_orderIndex : Step.declareBlockers.orderIndex = 6 := rfl
theorem Step.combatDamage_orderIndex : Step.combatDamage.orderIndex = 7 := rfl
theorem Step.endOfCombat_orderIndex : Step.endOfCombat.orderIndex = 8 := rfl

namespace Game

theorem isPhaseStartStep_declareAttackers : isPhaseStartStep .declareAttackers = false := rfl
theorem isPhaseStartStep_declareBlockers : isPhaseStartStep .declareBlockers = false := rfl
theorem isPhaseStartStep_combatDamage : isPhaseStartStep .combatDamage = false := rfl
theorem isPhaseStartStep_endOfCombat : isPhaseStartStep .endOfCombat = false := rfl

/-- CR 508.8 / 500.8: Advancing out of `.declareAttackers` never triggers the
extra-combat-phase branch (`nextStepIsExtraCombat` is unconditionally `false`). -/
theorem nextStepIsExtraCombat_of_declareAttackers (g : Game) (hstep : g.step = .declareAttackers) :
    g.nextStepIsExtraCombat = false := by
  unfold nextStepIsExtraCombat
  rw [hstep]
  rfl

/-- CR 508.8 / 500.8: Advancing out of `.declareBlockers` never triggers the
extra-combat-phase branch (`nextStepIsExtraCombat` is unconditionally `false`). -/
theorem nextStepIsExtraCombat_of_declareBlockers (g : Game) (hstep : g.step = .declareBlockers) :
    g.nextStepIsExtraCombat = false := by
  unfold nextStepIsExtraCombat
  rw [hstep]
  rfl

/-- CR 508.2: Players receive priority during the declare attackers step. -/
theorem playersReceivePriority_of_declareAttackers (g : Game) (hstep : g.step = .declareAttackers) :
    g.playersReceivePriority = true := by
  unfold playersReceivePriority
  rw [hstep]
  rfl

/-- CR 509.2: Players receive priority during the declare blockers step. -/
theorem playersReceivePriority_of_declareBlockers (g : Game) (hstep : g.step = .declareBlockers) :
    g.playersReceivePriority = true := by
  unfold playersReceivePriority
  rw [hstep]
  rfl

/-- CR 510.3: Players receive priority during the combat damage step. -/
theorem playersReceivePriority_of_combatDamage (g : Game) (hstep : g.step = .combatDamage) :
    g.playersReceivePriority = true := by
  unfold playersReceivePriority
  rw [hstep]
  rfl

/-- CR 511.1: Players receive priority during the end of combat step. -/
theorem playersReceivePriority_of_endOfCombat (g : Game) (hstep : g.step = .endOfCombat) :
    g.playersReceivePriority = true := by
  unfold playersReceivePriority
  rw [hstep]
  rfl

/-! ## Section 2: Event Classifiers, Combat Event Slice & `hadAttackersThisCombat` Characterization -/

/-- CR 508.8 / 508.1: `attackersDeclared` counts as an attacker-entering-combat
event if and only if at least one creature was declared as an attacker (`!decls.isEmpty`). -/
theorem isAttackerEnteredCombatEvent_attackersDeclared_iff (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.attackersDeclared p decls)) cause b) = true ↔
      decls.isEmpty = false := by
  unfold isAttackerEnteredCombatEvent
  simp [GameEvent.change]

/-- CR 508.8: An empty attacker declaration (`decls = #[]`) does NOT count as
declaring attackers. -/
theorem isAttackerEnteredCombatEvent_attackersDeclared_empty (turn : Nat) (p : PlayerId)
    (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.attackersDeclared p #[])) cause b) = false := rfl

/-- CR 508.8 / 508.4: A creature put onto the battlefield attacking
(`CombatEvent.becameAttacking`) unconditionally counts as an attacker-entering-combat event. -/
theorem isAttackerEnteredCombatEvent_becameAttacking (turn : Nat) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.becameAttacking eo tgt)) cause b) = true := rfl

theorem isAttackerEnteredCombatEvent_removedFromCombat (turn : Nat) (eo : EventObject)
    (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.removedFromCombat eo)) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_blockersDeclared (turn : Nat) (p : PlayerId)
    (decls : Array (EventObject × ObjectId)) (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.blockersDeclared p decls)) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_becameBlocked (turn : Nat) (eo : EventObject)
    (blockers : Array ObjectId) (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.becameBlocked eo blockers)) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_addedBlockers (turn : Nat) (eo : EventObject)
    (added : Array ObjectId) (prevCount newCount : Nat) (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.addedBlockers eo added prevCount newCount)) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_remainedUnblocked (turn : Nat) (eo : EventObject)
    (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.remainedUnblocked eo)) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_damageAssigned (turn : Nat) (firstStrike forAtk : Bool)
    (batch : Array CreatureCombatAssignment) (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.combat (.damageAssigned firstStrike forAtk batch)) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_turn (turn : Nat) (te : TurnEvent)
    (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.turn te) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_player (turn : Nat) (pe : PlayerEvent)
    (cause : EventCause) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.rules turn (.player pe) cause b) = false := rfl

theorem isAttackerEnteredCombatEvent_engine (turn : Nat) (ec : EngineChange) (b : Option BatchId) :
    isAttackerEnteredCombatEvent (.engine turn ec b) = false := rfl

theorem isCombatPhaseBoundaryEvent_phaseBegan_combat_iff (turn evTurn : Nat)
    (cause : EventCause) (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.rules evTurn (.turn (.phaseBegan .combat)) cause b) = true ↔
      evTurn = turn := by
  unfold isCombatPhaseBoundaryEvent
  simp [GameEvent.turn, GameEvent.change]

theorem isCombatPhaseBoundaryEvent_phaseEnded_combat_iff (turn evTurn : Nat)
    (cause : EventCause) (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.rules evTurn (.turn (.phaseEnded .combat)) cause b) = true ↔
      evTurn = turn := by
  unfold isCombatPhaseBoundaryEvent
  simp [GameEvent.turn, GameEvent.change]

theorem isCombatPhaseBoundaryEvent_of_ne_turn (turn : Nat) (ev : GameEvent) (hne : ev.turn ≠ turn) :
    isCombatPhaseBoundaryEvent turn ev = false := by
  unfold isCombatPhaseBoundaryEvent
  have hb : (ev.turn == turn) = false := beq_false_of_ne hne
  simp [hb]

theorem isCombatPhaseBoundaryEvent_of_combat (turn evTurn : Nat) (ce : CombatEvent)
    (cause : EventCause) (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.rules evTurn (.combat ce) cause b) = false := by
  unfold isCombatPhaseBoundaryEvent
  simp [GameEvent.change]

theorem isCombatPhaseBoundaryEvent_of_engine (turn evTurn : Nat) (ec : EngineChange)
    (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.engine evTurn ec b) = false := by
  unfold isCombatPhaseBoundaryEvent
  simp [GameEvent.change]

theorem isDeclareAttackersStepBeganEvent_iff (turn evTurn : Nat) (ap : PlayerId)
    (cause : EventCause) (b : Option BatchId) :
    isDeclareAttackersStepBeganEvent turn (.rules evTurn (.turn (.stepBegan .declareAttackers ap)) cause b) = true ↔
      evTurn = turn := by
  unfold isDeclareAttackersStepBeganEvent
  simp [GameEvent.turn, GameEvent.change]

theorem isDeclareAttackersStepBeganEvent_of_ne_turn (turn : Nat) (ev : GameEvent) (hne : ev.turn ≠ turn) :
    isDeclareAttackersStepBeganEvent turn ev = false := by
  unfold isDeclareAttackersStepBeganEvent
  have hb : (ev.turn == turn) = false := beq_false_of_ne hne
  simp [hb]

theorem isDeclareAttackersStepBeganEvent_of_engine (turn evTurn : Nat) (ec : EngineChange)
    (b : Option BatchId) :
    isDeclareAttackersStepBeganEvent turn (.engine evTurn ec b) = false := by
  unfold isDeclareAttackersStepBeganEvent
  simp [GameEvent.change]

private theorem isCombatPhaseBoundaryEvent_of_player (turn evTurn : Nat) (pe : PlayerEvent)
    (cause : EventCause) (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.rules evTurn (.player pe) cause b) = false := by
  unfold isCombatPhaseBoundaryEvent; simp [GameEvent.change]

private theorem isDeclareAttackersStepBeganEvent_of_player (turn evTurn : Nat) (pe : PlayerEvent)
    (cause : EventCause) (b : Option BatchId) :
    isDeclareAttackersStepBeganEvent turn (.rules evTurn (.player pe) cause b) = false := by
  unfold isDeclareAttackersStepBeganEvent; simp [GameEvent.change]

private theorem isCombatPhaseBoundaryEvent_of_permanent (turn evTurn : Nat) (pe : PermanentEvent)
    (cause : EventCause) (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.rules evTurn (.permanent pe) cause b) = false := by
  unfold isCombatPhaseBoundaryEvent; simp [GameEvent.change]

private theorem isDeclareAttackersStepBeganEvent_of_permanent (turn evTurn : Nat) (pe : PermanentEvent)
    (cause : EventCause) (b : Option BatchId) :
    isDeclareAttackersStepBeganEvent turn (.rules evTurn (.permanent pe) cause b) = false := by
  unfold isDeclareAttackersStepBeganEvent; simp [GameEvent.change]

private theorem isCombatPhaseBoundaryEvent_of_trigger (turn evTurn : Nat) (te : TriggerQueueEvent)
    (cause : EventCause) (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.rules evTurn (.triggerQueue te) cause b) = false := by
  unfold isCombatPhaseBoundaryEvent; simp [GameEvent.change]

private theorem isDeclareAttackersStepBeganEvent_of_trigger (turn evTurn : Nat) (te : TriggerQueueEvent)
    (cause : EventCause) (b : Option BatchId) :
    isDeclareAttackersStepBeganEvent turn (.rules evTurn (.triggerQueue te) cause b) = false := by
  unfold isDeclareAttackersStepBeganEvent; simp [GameEvent.change]

private theorem isCombatPhaseBoundaryEvent_of_delayedTrigger (turn evTurn : Nat) (de : DelayedTriggerEvent)
    (cause : EventCause) (b : Option BatchId) :
    isCombatPhaseBoundaryEvent turn (.rules evTurn (.delayedTrigger de) cause b) = false := by
  unfold isCombatPhaseBoundaryEvent; simp [GameEvent.change]

private theorem isDeclareAttackersStepBeganEvent_of_delayedTrigger (turn evTurn : Nat) (de : DelayedTriggerEvent)
    (cause : EventCause) (b : Option BatchId) :
    isDeclareAttackersStepBeganEvent turn (.rules evTurn (.delayedTrigger de) cause b) = false := by
  unfold isDeclareAttackersStepBeganEvent; simp [GameEvent.change]

private theorem isDeclareAttackersStepBeganEvent_of_combat (turn evTurn : Nat) (ce : CombatEvent)
    (cause : EventCause) (b : Option BatchId) :
    isDeclareAttackersStepBeganEvent turn (.rules evTurn (.combat ce) cause b) = false := by
  unfold isDeclareAttackersStepBeganEvent; simp [GameEvent.change]

/-! ### Exact Semantics of `(List.range n).reverse.find?` and `currentCombatEventSlice` -/

private theorem range_reverse_find?_eq_some_iff (n : Nat) (p : Nat → Bool) (k : Nat) :
    (List.range n).reverse.find? p = some k ↔
      k < n ∧ p k = true ∧ ∀ j, k < j → j < n → p j = false := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
    cases hpm : p m with
    | true =>
      simp only [Option.some.injEq]
      constructor
      · intro h
        subst h
        exact ⟨Nat.lt_succ_self m, hpm, fun j hj1 hj2 => by omega⟩
      · rintro ⟨hk, hpk, hmax⟩
        by_cases hkm : k = m
        · exact hkm.symm
        · have hlt : k < m := by omega
          have hfalse := hmax m hlt (Nat.lt_succ_self m)
          rw [hpm] at hfalse
          cases hfalse
    | false =>
      simp only [ih]
      constructor
      · rintro ⟨hk, hpk, hmax⟩
        refine ⟨Nat.lt_succ_of_lt hk, hpk, fun j hj1 hj2 => ?_⟩
        by_cases hjm : j = m
        · subst hjm; exact hpm
        · exact hmax j hj1 (by omega)
      · rintro ⟨hk, hpk, hmax⟩
        have hkm : k ≠ m := by
          intro heq
          subst heq
          rw [hpm] at hpk
          cases hpk
        refine ⟨by omega, hpk, fun j hj1 hj2 => hmax j hj1 (Nat.lt_succ_of_lt hj2)⟩

private theorem range_reverse_find?_eq_none_iff (n : Nat) (p : Nat → Bool) :
    (List.range n).reverse.find? p = none ↔ ∀ j, j < n → p j = false := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
    cases hpm : p m with
    | true =>
      simp only [reduceCtorEq, false_iff]
      intro hall
      have hfalse := hall m (Nat.lt_succ_self m)
      rw [hpm] at hfalse
      cases hfalse
    | false =>
      simp only [ih]
      constructor
      · intro h j hj
        by_cases hjm : j = m
        · subst hjm; exact hpm
        · exact h j (by omega)
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)

private theorem option_any_getElem?_eq (arr : Array GameEvent) (p : GameEvent → Bool) (i : Nat)
    (hi : i < arr.size) :
    (arr[i]?).any p = p (arr[i]'hi) := by
  simp [Array.getElem?_eq_getElem hi]

/-- CR 508.8 / 500.8: When `boundIdx < g.events.size` is the latest combat-phase
boundary (`phaseBegan .combat` or `phaseEnded .combat`) on `g.turnNumber`,
`g.currentCombatEventSlice` is the exact suffix `g.events.extract (boundIdx + 1) g.events.size`. -/
theorem currentCombatEventSlice_eq_extract_of_last_boundary (g : Game) (boundIdx : Nat)
    (hbound : boundIdx < g.events.size)
    (hisBound : isCombatPhaseBoundaryEvent g.turnNumber (g.events[boundIdx]'hbound) = true)
    (hlast : ∀ (j : Nat) (hj : j < g.events.size), boundIdx < j →
      isCombatPhaseBoundaryEvent g.turnNumber (g.events[j]'hj) = false) :
    g.currentCombatEventSlice = g.events.extract (boundIdx + 1) g.events.size := by
  unfold currentCombatEventSlice
  have hfind :
      ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isCombatPhaseBoundaryEvent g.turnNumber)) = some boundIdx := by
    rw [range_reverse_find?_eq_some_iff]
    refine ⟨hbound, ?_, fun j hj1 hj2 => ?_⟩
    · rw [option_any_getElem?_eq g.events _ boundIdx hbound]; exact hisBound
    · rw [option_any_getElem?_eq g.events _ j hj2]; exact hlast j hj2 hj1
  rw [hfind]

/-- CR 508.8: When no combat-phase boundary occurred on `g.turnNumber` and
`startIdx < g.events.size` is the latest `stepBegan .declareAttackers` on
`g.turnNumber`, `g.currentCombatEventSlice` is `g.events.extract (startIdx + 1) g.events.size`. -/
theorem currentCombatEventSlice_of_no_boundary_last_stepBegan (g : Game) (startIdx : Nat)
    (hnoBound : ∀ (j : Nat) (hj : j < g.events.size),
      isCombatPhaseBoundaryEvent g.turnNumber (g.events[j]'hj) = false)
    (hstart : startIdx < g.events.size)
    (hisStart : isDeclareAttackersStepBeganEvent g.turnNumber (g.events[startIdx]'hstart) = true)
    (hlast : ∀ (j : Nat) (hj : j < g.events.size), startIdx < j →
      isDeclareAttackersStepBeganEvent g.turnNumber (g.events[j]'hj) = false) :
    g.currentCombatEventSlice = g.events.extract (startIdx + 1) g.events.size := by
  unfold currentCombatEventSlice
  have hfind1 :
      ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isCombatPhaseBoundaryEvent g.turnNumber)) = none := by
    rw [range_reverse_find?_eq_none_iff]
    intro j hj
    rw [option_any_getElem?_eq g.events _ j hj]
    exact hnoBound j hj
  have hfind2 :
      ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isDeclareAttackersStepBeganEvent g.turnNumber)) = some startIdx := by
    rw [range_reverse_find?_eq_some_iff]
    refine ⟨hstart, ?_, fun j hj1 hj2 => ?_⟩
    · rw [option_any_getElem?_eq g.events _ startIdx hstart]; exact hisStart
    · rw [option_any_getElem?_eq g.events _ j hj2]; exact hlast j hj2 hj1
  rw [hfind1, hfind2]

/-- CR 508.8: When neither a combat-phase boundary nor a `stepBegan .declareAttackers`
exists on `g.turnNumber`, `g.currentCombatEventSlice` falls back to
`g.events.filter (·.turn == g.turnNumber)`. -/
theorem currentCombatEventSlice_of_no_boundary_no_stepBegan (g : Game)
    (hnoBound : ∀ (j : Nat) (hj : j < g.events.size),
      isCombatPhaseBoundaryEvent g.turnNumber (g.events[j]'hj) = false)
    (hnoStart : ∀ (j : Nat) (hj : j < g.events.size),
      isDeclareAttackersStepBeganEvent g.turnNumber (g.events[j]'hj) = false) :
    g.currentCombatEventSlice = g.events.filter (·.turn == g.turnNumber) := by
  unfold currentCombatEventSlice
  have hfind1 :
      ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isCombatPhaseBoundaryEvent g.turnNumber)) = none := by
    rw [range_reverse_find?_eq_none_iff]
    intro j hj
    rw [option_any_getElem?_eq g.events _ j hj]
    exact hnoBound j hj
  have hfind2 :
      ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isDeclareAttackersStepBeganEvent g.turnNumber)) = none := by
    rw [range_reverse_find?_eq_none_iff]
    intro j hj
    rw [option_any_getElem?_eq g.events _ j hj]
    exact hnoStart j hj
  rw [hfind1, hfind2]

/-- CR 508.8: Every event strictly after the latest combat-phase boundary on
`g.turnNumber` belongs to `g.currentCombatEventSlice`. -/
theorem currentCombatEventSlice_mem_after_boundary (g : Game) (boundIdx k : Nat)
    (hbound : boundIdx < g.events.size)
    (hisBound : isCombatPhaseBoundaryEvent g.turnNumber (g.events[boundIdx]'hbound) = true)
    (hlast : ∀ (j : Nat) (hj : j < g.events.size), boundIdx < j →
      isCombatPhaseBoundaryEvent g.turnNumber (g.events[j]'hj) = false)
    (hk : k < g.events.size) (hgt : boundIdx < k) :
    (g.events[k]'hk) ∈ g.currentCombatEventSlice := by
  rw [currentCombatEventSlice_eq_extract_of_last_boundary g boundIdx hbound hisBound hlast]
  rw [Array.mem_iff_getElem]
  have hlt : k - (boundIdx + 1) < (g.events.extract (boundIdx + 1) g.events.size).size := by
    rw [Array.size_extract]
    omega
  refine ⟨k - (boundIdx + 1), hlt, ?_⟩
  rw [Array.getElem_extract]
  congr 1
  omega

/-- CR 508.8 / 500.8 (Multi-combat isolation): If `boundIdx` is the latest
combat-phase boundary on `g.turnNumber` and no event strictly after `boundIdx`
is an attacker-entered-combat event, then `g.currentCombatEventSlice` contains
ZERO attacker-entered-combat events — regardless of any attackers from earlier
combat phases on the same turn or earlier turns. -/
theorem currentCombatEventSlice_excludes_before_combat_boundary (g : Game) (boundIdx : Nat)
    (hbound : boundIdx < g.events.size)
    (hisBound : isCombatPhaseBoundaryEvent g.turnNumber (g.events[boundIdx]'hbound) = true)
    (hlast : ∀ (j : Nat) (hj : j < g.events.size), boundIdx < j →
      isCombatPhaseBoundaryEvent g.turnNumber (g.events[j]'hj) = false)
    (hnoAfter : ∀ (k : Nat) (hk : k < g.events.size), boundIdx < k →
      isAttackerEnteredCombatEvent (g.events[k]'hk) = false) :
    g.currentCombatEventSlice.any isAttackerEnteredCombatEvent = false := by
  rw [currentCombatEventSlice_eq_extract_of_last_boundary g boundIdx hbound hisBound hlast]
  rw [Bool.eq_false_iff]
  intro hany
  rw [Array.any_eq_true] at hany
  rcases hany with ⟨i, hi, hpred⟩
  rw [Array.getElem_extract] at hpred
  have hlt : boundIdx + 1 + i < g.events.size := by
    rw [Array.size_extract] at hi
    omega
  have hfalse := hnoAfter (boundIdx + 1 + i) hlt (by omega)
  exact Bool.noConfusion (hfalse.symm.trans hpred)

/-- CR 508.8: Outside `.declareAttackers`, `hadAttackersThisCombat` is always `true`
so non-declare-attackers steps never take the CR 508.8 skip branch. -/
theorem hadAttackersThisCombat_of_ne_declareAttackers (g : Game) (hne : g.step ≠ .declareAttackers) :
    g.hadAttackersThisCombat = true := by
  unfold hadAttackersThisCombat
  have hb : (g.step != .declareAttackers) = true := by
    simp [bne, beq_false_of_ne hne]
  simp [hb]

private theorem array_filter_isEmpty_eq_false_iff {α : Type} (arr : Array α) (p : α → Bool) :
    (arr.filter p).isEmpty = false ↔ ∃ x ∈ arr, p x = true := by
  rw [Array.isEmpty_eq_false_iff]
  constructor
  · intro hne
    have hpos : 0 < (arr.filter p).size := Array.size_pos_iff.mpr hne
    have hmem : (arr.filter p)[0]'hpos ∈ arr.filter p := Array.getElem_mem hpos
    rw [Array.mem_filter] at hmem
    exact ⟨_, hmem.1, hmem.2⟩
  · rintro ⟨x, hx, hpx⟩
    have hmem : x ∈ arr.filter p := Array.mem_filter.mpr ⟨hx, hpx⟩
    intro hemp
    rw [hemp] at hmem
    exact absurd hmem (by simp)

private theorem array_filter_isEmpty_eq_true_iff {α : Type} (arr : Array α) (p : α → Bool) :
    (arr.filter p).isEmpty = true ↔ ∀ x ∈ arr, p x = false := by
  constructor
  · intro hemp x hx
    cases hpx : p x with
    | false => rfl
    | true =>
      have hfalse := (array_filter_isEmpty_eq_false_iff arr p).mpr ⟨x, hx, hpx⟩
      rw [hemp] at hfalse
      cases hfalse
  · intro hall
    cases h : (arr.filter p).isEmpty with
    | true => rfl
    | false =>
      rcases (array_filter_isEmpty_eq_false_iff arr p).mp h with ⟨x, hx, hpx⟩
      have hf := hall x hx
      rw [hf] at hpx
      cases hpx

/-- CR 508.8: Exact positive characterization of `hadAttackersThisCombat` during
`.declareAttackers`: true iff either a live battlefield permanent is currently
attacking or an attacker-entered-combat event (`attackersDeclared` with
`!decls.isEmpty`, or `becameAttacking`) appears in `currentCombatEventSlice`. -/
theorem hadAttackersThisCombat_iff_of_declareAttackers (g : Game)
    (hstep : g.step = .declareAttackers) :
    g.hadAttackersThisCombat = true ↔
      (∃ o ∈ g.battlefield, o.status.attacking = true) ∨
      (∃ ev ∈ g.currentCombatEventSlice, isAttackerEnteredCombatEvent ev = true) := by
  unfold hadAttackersThisCombat
  rw [hstep]
  have hne : (Step.declareAttackers != Step.declareAttackers) = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true',
    array_filter_isEmpty_eq_false_iff, Array.any_eq_true]
  constructor
  · rintro (h | ⟨i, hi, hpred⟩)
    · exact Or.inl h
    · exact Or.inr ⟨_, Array.getElem_mem hi, hpred⟩
  · rintro (h | ⟨ev, hmem, hpred⟩)
    · exact Or.inl h
    · rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
      exact Or.inr ⟨i, hi, hpred⟩

/-- CR 508.8: Exact negative characterization of `hadAttackersThisCombat` during
`.declareAttackers`: false iff NO battlefield permanent is attacking AND NO
event in `currentCombatEventSlice` is an attacker-entered-combat event. -/
theorem hadAttackersThisCombat_false_iff_of_declareAttackers (g : Game)
    (hstep : g.step = .declareAttackers) :
    g.hadAttackersThisCombat = false ↔
      (∀ o ∈ g.battlefield, o.status.attacking = false) ∧
      (∀ ev ∈ g.currentCombatEventSlice, isAttackerEnteredCombatEvent ev = false) := by
  unfold hadAttackersThisCombat
  rw [hstep]
  have hne : (Step.declareAttackers != Step.declareAttackers) = false := rfl
  simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_eq_false',
    array_filter_isEmpty_eq_true_iff]
  constructor
  · rintro ⟨hbf, hany⟩
    refine ⟨hbf, fun ev hmem => ?_⟩
    cases hpred : isAttackerEnteredCombatEvent ev with
    | false => rfl
    | true =>
      rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
      have htrue : g.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true :=
        Array.any_eq_true.mpr ⟨i, hi, hpred⟩
      rw [hany] at htrue
      cases htrue
  · rintro ⟨hbf, hslice⟩
    refine ⟨hbf, ?_⟩
    rw [Bool.eq_false_iff]
    intro hany
    rcases Array.any_eq_true.mp hany with ⟨i, hi, hpred⟩
    have hf := hslice _ (Array.getElem_mem hi)
    exact Bool.noConfusion (hf.symm.trans hpred)

/-- CR 508.8: Any live attacking permanent on the battlefield witnesses
`hadAttackersThisCombat = true`. -/
theorem hadAttackersThisCombat_of_live_attacker (g : Game) (o : GameObject)
    (hmem : o ∈ g.battlefield) (hatk : o.status.attacking = true) :
    g.hadAttackersThisCombat = true := by
  by_cases hstep : g.step = .declareAttackers
  · exact (hadAttackersThisCombat_iff_of_declareAttackers g hstep).mpr (Or.inl ⟨o, hmem, hatk⟩)
  · exact hadAttackersThisCombat_of_ne_declareAttackers g hstep

/-- CR 508.8: Any non-empty `attackersDeclared` event in `currentCombatEventSlice`
witnesses `hadAttackersThisCombat = true` — EVEN IF all attacking creatures have
already died or been removed from combat (`g.battlefield` has no attackers). -/
theorem hadAttackersThisCombat_of_attackersDeclared_in_slice (g : Game)
    (turn : Nat) (p : PlayerId) (decls : Array (EventObject × AttackTarget))
    (cause : EventCause) (b : Option BatchId)
    (hmem : (.rules turn (.combat (.attackersDeclared p decls)) cause b) ∈ g.currentCombatEventSlice)
    (hne : decls.isEmpty = false) :
    g.hadAttackersThisCombat = true := by
  by_cases hstep : g.step = .declareAttackers
  · exact (hadAttackersThisCombat_iff_of_declareAttackers g hstep).mpr
      (Or.inr ⟨_, hmem, (isAttackerEnteredCombatEvent_attackersDeclared_iff ..).mpr hne⟩)
  · exact hadAttackersThisCombat_of_ne_declareAttackers g hstep

/-- CR 508.8 / 508.4: Any `becameAttacking` event in `currentCombatEventSlice`
witnesses `hadAttackersThisCombat = true` — EVEN IF zero creatures were declared
as attackers and zero attacking creatures remain on the battlefield. -/
theorem hadAttackersThisCombat_of_becameAttacking_in_slice (g : Game)
    (turn : Nat) (eo : EventObject) (tgt : AttackTarget)
    (cause : EventCause) (b : Option BatchId)
    (hmem : (.rules turn (.combat (.becameAttacking eo tgt)) cause b) ∈ g.currentCombatEventSlice) :
    g.hadAttackersThisCombat = true := by
  by_cases hstep : g.step = .declareAttackers
  · exact (hadAttackersThisCombat_iff_of_declareAttackers g hstep).mpr
      (Or.inr ⟨_, hmem, isAttackerEnteredCombatEvent_becameAttacking ..⟩)
  · exact hadAttackersThisCombat_of_ne_declareAttackers g hstep

/-- CR 508.8 / 500.8 (Extra combat phase isolation): In an additional combat
phase on the same turn (`phaseBegan .combat` at `boundIdx`), attackers from an
earlier combat phase (at indices `< boundIdx`) NEVER prevent CR 508.8 from
skipping declare blockers and combat damage when the new combat has no attackers. -/
theorem hadAttackersThisCombat_false_in_extra_combat_after_prior_combat_attackers
    (g : Game) (boundIdx : Nat)
    (hstep : g.step = .declareAttackers)
    (hnoLive : ∀ o ∈ g.battlefield, o.status.attacking = false)
    (hbound : boundIdx < g.events.size)
    (hisBound : isCombatPhaseBoundaryEvent g.turnNumber (g.events[boundIdx]'hbound) = true)
    (hlast : ∀ (j : Nat) (hj : j < g.events.size), boundIdx < j →
      isCombatPhaseBoundaryEvent g.turnNumber (g.events[j]'hj) = false)
    (hnoAfter : ∀ (k : Nat) (hk : k < g.events.size), boundIdx < k →
      isAttackerEnteredCombatEvent (g.events[k]'hk) = false) :
    g.hadAttackersThisCombat = false := by
  have hsliceFalse :=
    currentCombatEventSlice_excludes_before_combat_boundary g boundIdx hbound hisBound hlast hnoAfter
  unfold hadAttackersThisCombat
  rw [hstep]
  have hbfEmpty : (g.battlefield.filter (·.status.attacking)).isEmpty = true :=
    (array_filter_isEmpty_eq_true_iff g.battlefield (·.status.attacking)).mpr hnoLive
  simp [hbfEmpty, hsliceFalse]

/-- CR 508.8 (Turn isolation): When no battlefield permanent is attacking and no
event on `g.turnNumber` is an attacker-entered-combat event (even if arbitrary
attackers occurred on prior turns and no combat boundary was logged),
`hadAttackersThisCombat = false`. -/
theorem hadAttackersThisCombat_false_when_only_prior_turn_events (g : Game)
    (hstep : g.step = .declareAttackers)
    (hnoLive : ∀ o ∈ g.battlefield, o.status.attacking = false)
    (hnoTurnAtk : ∀ ev ∈ g.events, ev.turn = g.turnNumber → isAttackerEnteredCombatEvent ev = false)
    (hnoBound : ∀ (j : Nat) (hj : j < g.events.size),
      isCombatPhaseBoundaryEvent g.turnNumber (g.events[j]'hj) = false)
    (hnoStart : ∀ (j : Nat) (hj : j < g.events.size),
      isDeclareAttackersStepBeganEvent g.turnNumber (g.events[j]'hj) = false) :
    g.hadAttackersThisCombat = false := by
  rw [hadAttackersThisCombat_false_iff_of_declareAttackers g hstep]
  refine ⟨hnoLive, ?_⟩
  rw [currentCombatEventSlice_of_no_boundary_no_stepBegan g hnoBound hnoStart]
  intro ev hmem
  rw [Array.mem_filter] at hmem
  exact hnoTurnAtk ev hmem.1 (beq_iff_eq.mp hmem.2)

/-! ## Section 3: Event-Journal Reducers, Batch/Mana-Pool Invariants & Persistence -/

/-- CR 508.4: `applyCombatEvent (.becameAttacking creature target)` marks the
live object at `creature.id` as attacking (`status.attacking = true`). -/
theorem applyCombatEvent_becameAttacking_sets_attacking (g : Game) (creature : EventObject)
    (target : AttackTarget) (i : Nat)
    (hfind : creature.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.becameAttacking creature target)
    ∃ (hi' : i < g'.objects.size), (g'.objects[i]'hi').status.attacking = true := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt creature.id i hfind
  unfold applyCombatEvent
  dsimp only
  split
  · rename_i i' hfind'
    rw [hfind] at hfind'
    cases hfind'
    have hsz : (g.setObjectAt i { g.objects[i] with status := { (g.objects[i]).status with attackingTarget := some target } } hi rfl rfl).objects.size = g.objects.size := by
      simp [Game.setObjectAt]
    refine ⟨by rw [hsz]; exact hi, ?_⟩
    simp [Game.setObjectAt, Status.attacking]
  · rename_i hnone
    rw [hfind] at hnone
    cases hnone

/-- CR 506.4: `applyCombatEvent (.removedFromCombat object)` clears
`status.attacking` (setting `attackingTarget := none`) on the matching object
without touching `g.events`. -/
theorem applyCombatEvent_removedFromCombat_clears_attacking_preserves_events (g : Game) (object : EventObject)
    (i : Nat) (hfind : object.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.removedFromCombat object)
    g'.events = g.events ∧
    ∃ (hi' : i < g'.objects.size), (g'.objects[i]'hi').status.attacking = false := by
  have hi : i < g.objects.size := g.option_bind_findObjectIdx?_lt object.id i hfind
  unfold applyCombatEvent
  dsimp only
  split
  · rename_i i' hfind'
    rw [hfind] at hfind'
    cases hfind'
    have hsz : (g.setObjectAt i { g.objects[i] with status := { (g.objects[i]).status with attackingTarget := none, blocking := #[], blocked := false } } hi rfl rfl).objects.size = g.objects.size := by
      simp [Game.setObjectAt]
    refine ⟨rfl, by rw [hsz]; exact hi, ?_⟩
    simp [Game.setObjectAt, Status.attacking]
  · rename_i hnone
    rw [hfind] at hnone
    cases hnone

theorem applyTurnEvent_stepEnded_declareAttackers_eq (g : Game) :
    g.applyTurnEvent (.stepEnded .declareAttackers) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

theorem applyTurnEvent_stepEnded_declareBlockers_eq (g : Game) :
    g.applyTurnEvent (.stepEnded .declareBlockers) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

theorem applyTurnEvent_stepBegan_endOfCombat_step (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .endOfCombat ap)).step = .endOfCombat := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

theorem applyTurnEvent_stepBegan_declareBlockers_step (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .declareBlockers ap)).step = .declareBlockers := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

theorem applyTurnEvent_stepBegan_combatDamage_step (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .combatDamage ap)).step = .combatDamage := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-! ### Reusable `StateIndex` & `applyChange` Projections and `CombatSlicePreserved` -/

private theorem recordEventFlags_preserves_bf (ix : StateIndex) (e : GameEvent) :
    (ix.recordEventFlags e).battlefieldIds = ix.battlefieldIds := by
  unfold StateIndex.recordEventFlags
  split
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
  · rfl
  · rfl
  · split <;> rfl
  · rfl

private theorem recordEvent_battlefieldIds (ix : StateIndex) (e : GameEvent) (evIdx : Nat) :
    (ix.recordEvent e evIdx).battlefieldIds = ix.battlefieldIds := by
  unfold StateIndex.recordEvent
  dsimp only
  have hf := recordEventFlags_preserves_bf ix e
  have h1 : ∀ (ix1 : StateIndex), ix1.battlefieldIds = ix.battlefieldIds →
      (if evIdx == 0 then
        { ix1 with
          turnRanges := (Array.replicate (e.turn + 1) (0, 0)).set e.turn (0, 1) (by simp)
          turnsMonotonic := true, maxRecordedTurn := e.turn, indexedEventsSize := 1 }
      else if ix1.turnsMonotonic && e.turn >= ix1.maxRecordedTurn then
        if e.turn == ix1.maxRecordedTurn then
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                let (lo, _) := ix1.turnRanges[e.turn]
                ix1.turnRanges.set e.turn (lo, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            indexedEventsSize := evIdx + 1 }
        else
          { ix1 with
            turnRanges :=
              if h : e.turn < ix1.turnRanges.size then
                ix1.turnRanges.set e.turn (evIdx, evIdx + 1) h
              else
                let grown := ix1.turnRanges ++ Array.replicate (e.turn + 1 - ix1.turnRanges.size) (0, 0)
                grown.set e.turn (evIdx, evIdx + 1) (by simp [grown]; omega)
            maxRecordedTurn := e.turn, indexedEventsSize := evIdx + 1 }
      else
        { ix1 with turnsMonotonic := false, indexedEventsSize := evIdx + 1 }).battlefieldIds =
          ix.battlefieldIds := by
    intro ix1 hbf
    split <;> try exact hbf
    split <;> try exact hbf
    split <;> exact hbf
  apply h1
  split <;> try exact hf
  split <;> exact hf

private theorem rebuildEventsLoop_battlefieldIds (cur : StateIndex) (evs : Array GameEvent) (i : Nat) :
    (StateIndex.rebuildEventsLoop cur evs i).battlefieldIds = cur.battlefieldIds := by
  unfold StateIndex.rebuildEventsLoop
  split
  · have hstep := recordEvent_battlefieldIds cur evs[i] i
    have ih := rebuildEventsLoop_battlefieldIds (cur.recordEvent evs[i] i) evs (i + 1)
    exact ih.trans hstep
  · rfl
termination_by evs.size - i

private theorem rebuildEvents_battlefieldIds (ix : StateIndex) (evs : Array GameEvent) :
    (ix.rebuildEvents evs).battlefieldIds = ix.battlefieldIds :=
  rebuildEventsLoop_battlefieldIds ix.clearEventCaches evs 0

private abbrev ObjCombatSig := ObjectId × Zone × Bool × Option AttackTarget × Array ObjectId
private abbrev ObjIndexSig := Nat × Array Nat × Std.HashMap ObjectId Nat × Array ObjectId

private def objCombatSig (o : GameObject) : ObjCombatSig :=
  (o.id, o.zone, o.status.phasedOut, o.status.attackingTarget, o.status.blocking)

private def objIndexSig (ix : StateIndex) : ObjIndexSig :=
  (ix.objCount, ix.objSlots, ix.objOverflow, ix.battlefieldIds)

private theorem pushEvent_objIndexSig (g : Game) (ev : GameEvent) :
    objIndexSig (g.pushEvent ev).stateIndex = objIndexSig g.stateIndex := by
  unfold pushEvent objIndexSig
  dsimp only
  split
  · have h1 := StateIndex.recordEvent_objFields g.stateIndex ev g.events.size
    have h2 := recordEvent_battlefieldIds g.stateIndex ev g.events.size
    exact Prod.ext h1.1 (Prod.ext h1.2.1 (Prod.ext h1.2.2 h2))
  · have h1 := StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push ev)
    have h2 := rebuildEvents_battlefieldIds g.stateIndex (g.events.push ev)
    exact Prod.ext h1.1 (Prod.ext h1.2.1 (Prod.ext h1.2.2 h2))

private structure CombatCoreFields where
  step : Step
  turnNumber : Nat
  result : Option GameResult
  pendingExtraSteps : Array Step
  pending : Pending
  tasks : Array TaskFrame
  taskInsertBase : Option Nat
  activePlayer : PlayerId
  events : Array GameEvent
  idxSig : ObjIndexSig
  combatSig : Array ObjCombatSig

private def combatCoreFields (g : Game) : CombatCoreFields :=
  { step := g.step
    turnNumber := g.turnNumber
    result := g.result
    pendingExtraSteps := g.pendingExtraSteps
    pending := g.pending
    tasks := g.tasks
    taskInsertBase := g.taskInsertBase
    activePlayer := g.activePlayer
    events := g.events
    idxSig := objIndexSig g.stateIndex
    combatSig := g.objects.map objCombatSig }

private structure TrampCoreFields where
  step : Step
  turnNumber : Nat
  result : Option GameResult
  pendingExtraSteps : Array Step
  pending : Pending
  tasks : Array TaskFrame
  activePlayer : PlayerId

private def trampCoreFields (g : Game) : TrampCoreFields :=
  { step := g.step
    turnNumber := g.turnNumber
    result := g.result
    pendingExtraSteps := g.pendingExtraSteps
    pending := g.pending
    tasks := g.tasks
    activePlayer := g.activePlayer }

private theorem applyChange_proj_nas {α : Type} (proj : Game → α)
    (hset : ∀ (st : Game) (i : Nat) (o' : GameObject) (hi : i < st.objects.size)
      (h1 : (st.objects[i]'hi).id = o'.id) (h2 : (st.objects[i]'hi).zone = o'.zone),
      (st.objects[i]'hi).status.phasedOut = o'.status.phasedOut →
      (st.objects[i]'hi).status.attackingTarget = o'.status.attackingTarget →
      (st.objects[i]'hi).status.blocking = o'.status.blocking →
      proj (st.setObjectAt i o' hi h1 h2) = proj st)
    (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    proj (g.applyChange c evIdx?) =
      proj (match c with
        | .rules r => g.applyRulesEvent r evIdx?
        | .engine e => g.applyEngineChange e evIdx?) := by
  have hph : ∀ (st : Game) (oid : ObjectId) (pIdx? : Option Nat) (pCtrl? : Option PlayerId),
      proj (setPhasedFields st oid pIdx? pCtrl?) = proj st := by
    intro st oid pIdx? pCtrl?
    unfold setPhasedFields
    split
    · apply hset <;> rfl
    · rfl
  have hupd : ∀ (st st1 : Game) (ch : GameChange) (ev? : Option Nat),
      proj (updatePhasedOutTracking st st1 ch ev?) = proj st1 := by
    intro st st1 ch ev?
    unfold updatePhasedOutTracking
    split
    · split
      · dsimp only; exact hph ..
      · rfl
    · split
      · rfl
      · dsimp only; split
        · split
          · exact hph ..
          · rw [hph, hph]
        · rw [hph, hph]
    · split
      · rfl
      · dsimp only; rw [hph, hph]
    · split
      · dsimp only; split
        · exact hph ..
        · rw [hph, hph]
      · split
        · exact hph ..
        · rfl
    · rfl
  have hsync : ∀ (st : Game) (ch : GameChange) (preBf : Array (ObjectId × Option PlayerId))
      (ev? : Option Nat),
      proj (syncBattlefieldControlChanges st ch preBf ev?) = proj st := by
    intro st ch preBf ev?
    unfold syncBattlefieldControlChanges
    extract_lets nonInitMatId?
    rw [← Array.foldl_toList]
    have hfold : ∀ (ls : List GameObject) (acc : Game),
        proj (ls.foldl (syncBattlefieldControlChangesStep st nonInitMatId? preBf ev?) acc) =
          proj acc := by
      intro ls
      induction ls with
      | nil => intro acc; rfl
      | cons x rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        unfold syncBattlefieldControlChangesStep
        extract_lets res sick' cc' echo' echoIdx'
        split
        · split
          · apply hset <;> rfl
          · rfl
        · rfl
    exact hfold _ st
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1' : proj g1' = proj g1 := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p =>
      dsimp only
      split
      · apply hset <;> rfl
      · rfl
  have hg2 : proj g2 = proj g1 := (hupd g g1' c evIdx?).trans hg1'
  split
  · exact hg2
  · exact (hsync g2 c preBf evIdx?).trans hg2

private theorem setObjectAt_combatSig_eq (st : Game) (i : Nat) (o' : GameObject)
    (hi : i < st.objects.size)
    (h1 : (st.objects[i]'hi).id = o'.id)
    (h2 : (st.objects[i]'hi).zone = o'.zone)
    (h3 : (st.objects[i]'hi).status.phasedOut = o'.status.phasedOut)
    (h4 : (st.objects[i]'hi).status.attackingTarget = o'.status.attackingTarget)
    (h5 : (st.objects[i]'hi).status.blocking = o'.status.blocking) :
    (st.setObjectAt i o' hi h1 h2).objects.map objCombatSig = st.objects.map objCombatSig := by
  apply Array.ext
  · simp [Game.setObjectAt]
  · intro k hk1 hk2
    simp only [Game.setObjectAt, Array.getElem_map, Array.getElem_set]
    split
    · rename_i heq
      subst heq
      unfold objCombatSig
      exact Prod.ext h1.symm (Prod.ext h2.symm (Prod.ext h3.symm (Prod.ext h4.symm h5.symm)))
    · rfl

private theorem applyChange_rules_combatCoreFields (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) :
    combatCoreFields (g.applyChange (.rules r) evIdx?) =
      combatCoreFields (g.applyRulesEvent r evIdx?) := by
  apply applyChange_proj_nas combatCoreFields _ g (.rules r) evIdx?
  intro st i o' hi h1 h2 h3 h4 h5
  unfold combatCoreFields
  rw [setObjectAt_combatSig_eq st i o' hi h1 h2 h3 h4 h5]
  rfl

private theorem applyChange_engine_combatCoreFields (g : Game) (e : EngineChange)
    (evIdx? : Option Nat) :
    combatCoreFields (g.applyChange (.engine e) evIdx?) =
      combatCoreFields (g.applyEngineChange e evIdx?) := by
  apply applyChange_proj_nas combatCoreFields _ g (.engine e) evIdx?
  intro st i o' hi h1 h2 h3 h4 h5
  unfold combatCoreFields
  rw [setObjectAt_combatSig_eq st i o' hi h1 h2 h3 h4 h5]
  rfl

private theorem applyChange_engine_trampCoreFields (g : Game) (e : EngineChange)
    (evIdx? : Option Nat) :
    trampCoreFields (g.applyChange (.engine e) evIdx?) =
      trampCoreFields (g.applyEngineChange e evIdx?) :=
  applyChange_proj_nas trampCoreFields (fun _ _ _ _ _ _ _ _ _ => rfl) g (.engine e) evIdx?

private theorem applyChange_engine_players (g : Game) (e : EngineChange) (evIdx? : Option Nat) :
    (g.applyChange (.engine e) evIdx?).players = (g.applyEngineChange e evIdx?).players :=
  applyChange_proj_nas (·.players) (fun _ _ _ _ _ _ _ _ _ => rfl) g (.engine e) evIdx?

private theorem pushEvent_combatCoreFields (g : Game) (ev : GameEvent) :
    combatCoreFields (g.pushEvent ev) =
      { combatCoreFields g with events := g.events.push ev } := by
  unfold combatCoreFields
  have hix := pushEvent_objIndexSig g ev
  dsimp only [pushEvent] at hix ⊢
  rw [hix]

private theorem array_findIdx?_loop_eq_of_same_pred {α β : Type} (a : Array α) (b : Array β)
    (pa : α → Bool) (pb : β → Bool)
    (hsz : a.size = b.size)
    (heq : ∀ (i : Nat) (hi : i < a.size), pa (a[i]'hi) = pb (b[i]'(hsz ▸ hi)))
    (i : Nat) :
    Array.findIdx?.loop pa a i = Array.findIdx?.loop pb b i := by
  unfold Array.findIdx?.loop
  by_cases hi : i < a.size
  · have hi' : i < b.size := hsz ▸ hi
    simp only [hi, hi', ↓reduceDIte]
    rw [heq i hi]
    cases pb (b[i]'hi') with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact array_findIdx?_loop_eq_of_same_pred a b pa pb hsz heq (i + 1)
  · have hi' : ¬(i < b.size) := by omega
    simp only [hi, hi', ↓reduceDIte]
termination_by a.size - i

private theorem array_findIdx?_eq_of_same_pred {α β : Type} (a : Array α) (b : Array β)
    (pa : α → Bool) (pb : β → Bool)
    (hsz : a.size = b.size)
    (heq : ∀ (i : Nat) (hi : i < a.size), pa (a[i]'hi) = pb (b[i]'(hsz ▸ hi))) :
    a.findIdx? pa = b.findIdx? pb :=
  array_findIdx?_loop_eq_of_same_pred a b pa pb hsz heq 0

private theorem findObjectIdx?_eq_of_same_objIdx_and_ids {g1 g2 : Game}
    (hcnt : g2.stateIndex.objCount = g1.stateIndex.objCount)
    (hslots : g2.stateIndex.objSlots = g1.stateIndex.objSlots)
    (hov : g2.stateIndex.objOverflow = g1.stateIndex.objOverflow)
    (hsz : g2.objects.size = g1.objects.size)
    (hids : ∀ (k : Nat) (hk : k < g2.objects.size),
      (g2.objects[k]'hk).id = (g1.objects[k]'(hsz ▸ hk)).id)
    (id : ObjectId) :
    g2.findObjectIdx? id = g1.findObjectIdx? id := by
  have hixFind : g2.stateIndex.findObjIdx? id = g1.stateIndex.findObjIdx? id := by
    unfold StateIndex.findObjIdx?
    rw [hslots, hov]
  have hlin : g2.objects.findIdx? (·.id == id) = g1.objects.findIdx? (·.id == id) :=
    array_findIdx?_eq_of_same_pred g2.objects g1.objects (·.id == id) (·.id == id) hsz
      (fun k hk => by rw [hids k hk])
  unfold findObjectIdx?
  dsimp only
  have hcntEq : (g2.stateIndex.objCount == g2.objects.size) = (g1.stateIndex.objCount == g1.objects.size) := by
    rw [hcnt, hsz]
  rw [hcntEq, hixFind]
  split
  · cases g1.stateIndex.findObjIdx? id with
    | none => rfl
    | some idx =>
      dsimp only
      by_cases hlt : idx < g1.objects.size
      · have hlt2 : idx < g2.objects.size := by omega
        simp only [hlt, hlt2, ↓reduceDIte]
        rw [hids idx hlt2]
        split
        · rfl
        · exact hlin
      · have hlt2 : ¬(idx < g2.objects.size) := by omega
        simp only [hlt, hlt2, ↓reduceDIte]
        exact hlin
  · exact hlin

private theorem battlefield_sig_eq_of_same_idx_and_sig {g1 g2 : Game}
    (hidx : objIndexSig g2.stateIndex = objIndexSig g1.stateIndex)
    (hsig : g2.objects.map objCombatSig = g1.objects.map objCombatSig) :
    g2.battlefield.map objCombatSig = g1.battlefield.map objCombatSig := by
  have hcnt : g2.stateIndex.objCount = g1.stateIndex.objCount := congrArg Prod.fst hidx
  have hslots : g2.stateIndex.objSlots = g1.stateIndex.objSlots := congrArg (fun x => x.2.1) hidx
  have hov : g2.stateIndex.objOverflow = g1.stateIndex.objOverflow := congrArg (fun x => x.2.2.1) hidx
  have hbfIds : g2.stateIndex.battlefieldIds = g1.stateIndex.battlefieldIds := congrArg (fun x => x.2.2.2) hidx
  have hsz : g2.objects.size = g1.objects.size := by
    have := congrArg Array.size hsig
    simp only [Array.size_map] at this
    exact this
  have hget : ∀ (k : Nat) (hk : k < g2.objects.size),
      objCombatSig (g2.objects[k]'hk) = objCombatSig (g1.objects[k]'(hsz ▸ hk)) := by
    intro k hk
    have hk1 : k < (g2.objects.map objCombatSig).size := by simp [hk]
    have h := congrArg (fun a => a[k]?) hsig
    simp only [Array.getElem?_map, Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem (hsz ▸ hk),
      Option.map_some, Option.some.injEq] at h
    exact h
  have hids : ∀ (k : Nat) (hk : k < g2.objects.size),
      (g2.objects[k]'hk).id = (g1.objects[k]'(hsz ▸ hk)).id :=
    fun k hk => congrArg Prod.fst (hget k hk)
  have hfind : ∀ id, g2.findObjectIdx? id = g1.findObjectIdx? id :=
    findObjectIdx?_eq_of_same_objIdx_and_ids hcnt hslots hov hsz hids
  have hzone : (g2.zoneObjects .battlefield).map objCombatSig = (g1.zoneObjects .battlefield).map objCombatSig := by
    unfold zoneObjects StateIndex.zoneIds?
    dsimp only
    have hcntEq : (g2.stateIndex.objCount == g2.objects.size) = (g1.stateIndex.objCount == g1.objects.size) := by
      rw [hcnt, hsz]
    rw [hcntEq, hbfIds]
    split
    · -- fast path using `battlefieldIds`
      have hfm : ∀ (ids : Array ObjectId),
          (ids.filterMap (fun id =>
            match g2.findObject? id with
            | some o => if o.zone.kind == .battlefield then some o else none
            | none => none)).map objCombatSig =
          (ids.filterMap (fun id =>
            match g1.findObject? id with
            | some o => if o.zone.kind == .battlefield then some o else none
            | none => none)).map objCombatSig := by
        intro ids
        rw [← Array.toList_inj, Array.toList_map, Array.toList_map,
            Array.toList_filterMap, Array.toList_filterMap]
        generalize ids.toList = ls
        induction ls with
        | nil => rfl
        | cons id rest ih =>
          simp only [List.filterMap_cons]
          unfold findObject? at ih ⊢
          rw [hfind id]
          cases hidx' : g1.findObjectIdx? id with
          | none => exact ih
          | some k =>
            dsimp only
            by_cases hk : k < g1.objects.size
            · have hk2 : k < g2.objects.size := by omega
              simp only [Array.getElem?_eq_getElem hk, Array.getElem?_eq_getElem hk2]
              have hzk : (g2.objects[k]'hk2).zone = (g1.objects[k]'hk).zone :=
                congrArg (fun x => x.2.1) (hget k hk2)
              rw [hzk]
              by_cases hz : ((g1.objects[k]'hk).zone.kind == .battlefield) = true
              · simp only [hz, ↓reduceIte, List.map_cons, hget k hk2]
                exact congrArg (objCombatSig (g1.objects[k]'hk) :: ·) ih
              · simp only [hz, Bool.false_eq_true, ↓reduceIte]
                exact ih
            · have hk2 : ¬(k < g2.objects.size) := by omega
              simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hk),
                Array.getElem?_eq_none (Nat.le_of_not_lt hk2)]
              exact ih
      exact hfm g1.stateIndex.battlefieldIds
    · -- fallback path: `g.objects.filter (·.zone.kind == .battlefield)`
      have hfilt : ∀ (a b : Array GameObject), a.map objCombatSig = b.map objCombatSig →
          (a.filter (·.zone.kind == .battlefield)).map objCombatSig =
          (b.filter (·.zone.kind == .battlefield)).map objCombatSig := by
        intro a b hab
        rw [← Array.toList_inj, Array.toList_map, Array.toList_map,
            Array.toList_filter, Array.toList_filter]
        have hlst : a.toList.map objCombatSig = b.toList.map objCombatSig := by
          rw [← Array.toList_map, ← Array.toList_map, hab]
        generalize a.toList = la at hlst
        generalize b.toList = lb at hlst
        induction la generalizing lb with
        | nil =>
          cases lb with
          | nil => rfl
          | cons _ _ => cases hlst
        | cons x xs ih =>
          cases lb with
          | nil => cases hlst
          | cons y ys =>
            simp only [List.map_cons, List.cons.injEq] at hlst
            have hxy : objCombatSig x = objCombatSig y := hlst.1
            have hzxy : x.zone = y.zone := congrArg (fun p => p.2.1) hxy
            simp only [List.filter_cons, hzxy]
            by_cases hz : (y.zone.kind == .battlefield) = true
            · simp only [hz, ↓reduceIte, List.map_cons, hxy, ih ys hlst.2]
            · simp only [hz, Bool.false_eq_true, ↓reduceIte, ih ys hlst.2]
      exact hfilt g2.objects g1.objects hsig
  unfold Game.battlefield
  have hph : ∀ (a b : Array GameObject), a.map objCombatSig = b.map objCombatSig →
      (a.filter (!·.status.phasedOut)).map objCombatSig = (b.filter (!·.status.phasedOut)).map objCombatSig := by
    intro a b hab
    rw [← Array.toList_inj, Array.toList_map, Array.toList_map,
        Array.toList_filter, Array.toList_filter]
    have hlst : a.toList.map objCombatSig = b.toList.map objCombatSig := by
      rw [← Array.toList_map, ← Array.toList_map, hab]
    generalize a.toList = la at hlst
    generalize b.toList = lb at hlst
    induction la generalizing lb with
    | nil =>
      cases lb with
      | nil => rfl
      | cons _ _ => simp at hlst
    | cons xa ra ih =>
      cases lb with
      | nil => simp at hlst
      | cons xb rb =>
        simp only [List.map_cons, List.cons.injEq] at hlst
        rcases hlst with ⟨hx, hr⟩
        have hpx : xa.status.phasedOut = xb.status.phasedOut := congrArg (fun s => s.2.2.1) hx
        simp only [List.filter_cons, hpx]
        split
        · simp only [List.map_cons]
          rw [hx, ih rb hr]
        · exact ih rb hr
  exact hph _ _ hzone

private theorem hasLiveAttacker_iff_of_bfSig_eq {g1 g2 : Game}
    (hbf : g2.battlefield.map objCombatSig = g1.battlefield.map objCombatSig) :
    (∃ o ∈ g2.battlefield, o.status.attacking = true) ↔
      (∃ o ∈ g1.battlefield, o.status.attacking = true) := by
  have h : ∀ (a : Array GameObject),
      (∃ o ∈ a, o.status.attacking = true) ↔ ∃ s ∈ a.map objCombatSig, s.2.2.2.1.isSome = true := by
    intro a
    constructor
    · rintro ⟨o, hm, ha⟩; exact ⟨objCombatSig o, Array.mem_map.mpr ⟨o, hm, rfl⟩, ha⟩
    · rintro ⟨s, hm, ha⟩; rcases Array.mem_map.mp hm with ⟨o, ho, rfl⟩; exact ⟨o, ho, ha⟩
  rw [h g2.battlefield, h g1.battlefield, hbf]

private theorem hasLiveBlocker_iff_of_bfSig_eq {g1 g2 : Game}
    (hbf : g2.battlefield.map objCombatSig = g1.battlefield.map objCombatSig) :
    (∃ o ∈ g2.battlefield, o.status.blocking.isEmpty = false) ↔
      (∃ o ∈ g1.battlefield, o.status.blocking.isEmpty = false) := by
  have h : ∀ (a : Array GameObject),
      (∃ o ∈ a, o.status.blocking.isEmpty = false) ↔ ∃ s ∈ a.map objCombatSig, s.2.2.2.2.isEmpty = false := by
    intro a
    constructor
    · rintro ⟨o, hm, hb⟩; exact ⟨objCombatSig o, Array.mem_map.mpr ⟨o, hm, rfl⟩, hb⟩
    · rintro ⟨s, hm, hb⟩; rcases Array.mem_map.mp hm with ⟨o, ho, rfl⟩; exact ⟨o, ho, hb⟩
  rw [h g2.battlefield, h g1.battlefield, hbf]

/-- Monotonic non-combat-interfering state transition relation for CR 508.8:
`g2` preserves `step`, `turnNumber`, `result`, and `pendingExtraSteps` from `g1`,
only appends events that are neither combat-phase boundaries on `g1.turnNumber`,
nor `stepBegan .declareAttackers` on `g1.turnNumber`, nor attacker-entered-combat
events, and never creates a live attacking permanent when `g1` had none. -/
structure CombatSlicePreserved (g1 g2 : Game) : Prop where
  step_eq : g2.step = g1.step
  turn_eq : g2.turnNumber = g1.turnNumber
  result_eq : g2.result = g1.result
  extraSteps_eq : g2.pendingExtraSteps = g1.pendingExtraSteps
  events_size_le : g1.events.size ≤ g2.events.size
  events_prefix : ∀ (i : Nat) (hi : i < g1.events.size),
    g2.events[i]'(Nat.lt_of_lt_of_le hi events_size_le) = g1.events[i]'hi
  events_suffix_clean : ∀ (i : Nat) (hi : i < g2.events.size), g1.events.size ≤ i →
    isCombatPhaseBoundaryEvent g1.turnNumber (g2.events[i]'hi) = false ∧
    isDeclareAttackersStepBeganEvent g1.turnNumber (g2.events[i]'hi) = false ∧
    isAttackerEnteredCombatEvent (g2.events[i]'hi) = false
  no_new_attackers :
    (∀ o ∈ g1.battlefield, o.status.attacking = false) →
      (∀ o ∈ g2.battlefield, o.status.attacking = false)

theorem CombatSlicePreserved.refl (g : Game) : CombatSlicePreserved g g where
  step_eq := rfl
  turn_eq := rfl
  result_eq := rfl
  extraSteps_eq := rfl
  events_size_le := Nat.le_refl _
  events_prefix := fun _ _ => rfl
  events_suffix_clean := fun _ hi hge => absurd hi (Nat.not_lt.mpr hge)
  no_new_attackers := id

theorem CombatSlicePreserved.trans {g1 g2 g3 : Game}
    (h12 : CombatSlicePreserved g1 g2) (h23 : CombatSlicePreserved g2 g3) :
    CombatSlicePreserved g1 g3 where
  step_eq := h23.step_eq.trans h12.step_eq
  turn_eq := h23.turn_eq.trans h12.turn_eq
  result_eq := h23.result_eq.trans h12.result_eq
  extraSteps_eq := h23.extraSteps_eq.trans h12.extraSteps_eq
  events_size_le := Nat.le_trans h12.events_size_le h23.events_size_le
  events_prefix := fun i hi => by
    have hi2 : i < g2.events.size := Nat.lt_of_lt_of_le hi h12.events_size_le
    exact (h23.events_prefix i hi2).trans (h12.events_prefix i hi)
  events_suffix_clean := fun i hi hge => by
    by_cases hlt : i < g2.events.size
    · have heq := h23.events_prefix i hlt
      rw [heq]
      exact h12.events_suffix_clean i hlt hge
    · have hge2 : g2.events.size ≤ i := Nat.le_of_not_lt hlt
      have hc := h23.events_suffix_clean i hi hge2
      rw [h12.turn_eq] at hc
      exact hc
  no_new_attackers := fun h => h23.no_new_attackers (h12.no_new_attackers h)

private theorem findLast_preserved_of_suffix_false (evs1 evs2 : Array GameEvent)
    (p : GameEvent → Bool)
    (hle : evs1.size ≤ evs2.size)
    (hpref : ∀ (i : Nat) (hi : i < evs1.size), evs2[i]'(Nat.lt_of_lt_of_le hi hle) = evs1[i]'hi)
    (hsuf : ∀ (i : Nat) (hi : i < evs2.size), evs1.size ≤ i → p (evs2[i]'hi) = false) :
    ((List.range evs2.size).reverse.find? fun idx => (evs2[idx]?).any p) =
      ((List.range evs1.size).reverse.find? fun idx => (evs1[idx]?).any p) := by
  cases h1 : ((List.range evs1.size).reverse.find? fun idx => (evs1[idx]?).any p) with
  | none =>
    rw [range_reverse_find?_eq_none_iff] at h1 ⊢
    intro j hj
    rw [option_any_getElem?_eq evs2 p j hj]
    by_cases hlt : j < evs1.size
    · rw [hpref j hlt]
      have hj1 := h1 j hlt
      rwa [option_any_getElem?_eq evs1 p j hlt] at hj1
    · exact hsuf j hj (Nat.le_of_not_lt hlt)
  | some k =>
    rw [range_reverse_find?_eq_some_iff] at h1 ⊢
    rcases h1 with ⟨hk, hpk, hmax⟩
    rw [option_any_getElem?_eq evs1 p k hk] at hpk
    refine ⟨Nat.lt_of_lt_of_le hk hle, ?_, fun j hj1 hj2 => ?_⟩
    · rw [option_any_getElem?_eq evs2 p k (Nat.lt_of_lt_of_le hk hle), hpref k hk]
      exact hpk
    · rw [option_any_getElem?_eq evs2 p j hj2]
      by_cases hlt : j < evs1.size
      · rw [hpref j hlt]
        have hj1' := hmax j hj1 hlt
        rwa [option_any_getElem?_eq evs1 p j hlt] at hj1'
      · exact hsuf j hj2 (Nat.le_of_not_lt hlt)

/-- CR 508.8: Any `CombatSlicePreserved` transition preserves whether
`currentCombatEventSlice` contains an attacker-entered-combat event. -/
theorem CombatSlicePreserved.preserves_slice_any {g1 g2 : Game}
    (h : CombatSlicePreserved g1 g2) :
    g2.currentCombatEventSlice.any isAttackerEnteredCombatEvent =
      g1.currentCombatEventSlice.any isAttackerEnteredCombatEvent := by
  have hbFind :
      ((List.range g2.events.size).reverse.find? fun idx =>
        (g2.events[idx]?).any (isCombatPhaseBoundaryEvent g2.turnNumber)) =
      ((List.range g1.events.size).reverse.find? fun idx =>
        (g1.events[idx]?).any (isCombatPhaseBoundaryEvent g1.turnNumber)) := by
    rw [h.turn_eq]
    exact findLast_preserved_of_suffix_false g1.events g2.events
      (isCombatPhaseBoundaryEvent g1.turnNumber)
      h.events_size_le h.events_prefix (fun i hi hge => (h.events_suffix_clean i hi hge).1)
  have hsFind :
      ((List.range g2.events.size).reverse.find? fun idx =>
        (g2.events[idx]?).any (isDeclareAttackersStepBeganEvent g2.turnNumber)) =
      ((List.range g1.events.size).reverse.find? fun idx =>
        (g1.events[idx]?).any (isDeclareAttackersStepBeganEvent g1.turnNumber)) := by
    rw [h.turn_eq]
    exact findLast_preserved_of_suffix_false g1.events g2.events
      (isDeclareAttackersStepBeganEvent g1.turnNumber)
      h.events_size_le h.events_prefix (fun i hi hge => (h.events_suffix_clean i hi hge).2.1)
  have hextract_any : ∀ (start : Nat),
      (g2.events.extract start g2.events.size).any isAttackerEnteredCombatEvent =
        (g1.events.extract start g1.events.size).any isAttackerEnteredCombatEvent := by
    intro start
    apply Bool.eq_iff_iff.mpr
    rw [Array.any_eq_true, Array.any_eq_true]
    constructor
    · rintro ⟨i, hi, hpred⟩
      rw [Array.getElem_extract] at hpred
      rw [Array.size_extract] at hi
      have hidx2 : start + i < g2.events.size := by omega
      by_cases hlt : start + i < g1.events.size
      · have hi1 : i < (g1.events.extract start g1.events.size).size := by
          rw [Array.size_extract]; omega
        refine ⟨i, hi1, ?_⟩
        rw [Array.getElem_extract, ← h.events_prefix (start + i) hlt]
        exact hpred
      · exfalso
        have hf := (h.events_suffix_clean (start + i) hidx2 (Nat.le_of_not_lt hlt)).2.2
        exact Bool.noConfusion (hf.symm.trans hpred)
    · rintro ⟨i, hi, hpred⟩
      rw [Array.getElem_extract] at hpred
      rw [Array.size_extract] at hi
      have hlt : start + i < g1.events.size := by omega
      have hi2 : i < (g2.events.extract start g2.events.size).size := by
        rw [Array.size_extract]; have := h.events_size_le; omega
      refine ⟨i, hi2, ?_⟩
      rw [Array.getElem_extract, h.events_prefix (start + i) hlt]
      exact hpred
  unfold currentCombatEventSlice
  rw [hbFind]
  cases ((List.range g1.events.size).reverse.find? fun idx =>
      (g1.events[idx]?).any (isCombatPhaseBoundaryEvent g1.turnNumber)) with
  | some boundIdx => exact hextract_any (boundIdx + 1)
  | none =>
    rw [hsFind]
    cases ((List.range g1.events.size).reverse.find? fun idx =>
        (g1.events[idx]?).any (isDeclareAttackersStepBeganEvent g1.turnNumber)) with
    | some startIdx => exact hextract_any (startIdx + 1)
    | none =>
      rw [h.turn_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [Array.any_eq_true]
      constructor
      · rintro ⟨i, hi, hpred⟩
        have hmem := Array.getElem_mem hi
        rw [Array.mem_filter] at hmem
        rcases Array.mem_iff_getElem.mp hmem.1 with ⟨k, hk, hkeq⟩
        rw [← hkeq] at hpred
        by_cases hlt : k < g1.events.size
        · have hmem1 : g1.events[k]'hlt ∈ g1.events.filter (·.turn == g1.turnNumber) := by
            rw [Array.mem_filter]
            refine ⟨Array.getElem_mem hlt, ?_⟩
            rw [← h.events_prefix k hlt, hkeq]
            exact hmem.2
          rcases Array.mem_iff_getElem.mp hmem1 with ⟨j, hj, hjeq⟩
          refine ⟨j, hj, ?_⟩
          rw [hjeq, ← h.events_prefix k hlt]
          exact hpred
        · exfalso
          have hf := (h.events_suffix_clean k hk (Nat.le_of_not_lt hlt)).2.2
          exact Bool.noConfusion (hf.symm.trans hpred)
      · rintro ⟨i, hi, hpred⟩
        have hmem := Array.getElem_mem hi
        rw [Array.mem_filter] at hmem
        rcases Array.mem_iff_getElem.mp hmem.1 with ⟨k, hk, hkeq⟩
        have hk2 : k < g2.events.size := Nat.lt_of_lt_of_le hk h.events_size_le
        have hmem2 : g2.events[k]'hk2 ∈ g2.events.filter (·.turn == g1.turnNumber) := by
          rw [Array.mem_filter]
          refine ⟨Array.getElem_mem hk2, ?_⟩
          rw [h.events_prefix k hk, hkeq]
          exact hmem.2
        rcases Array.mem_iff_getElem.mp hmem2 with ⟨j, hj, hjeq⟩
        refine ⟨j, hj, ?_⟩
        rw [hjeq, h.events_prefix k hk, hkeq]
        exact hpred

/-- CR 508.8: Any `CombatSlicePreserved` transition preserves
`hadAttackersThisCombat = false`. -/
theorem CombatSlicePreserved.preserves_hadAttackersThisCombat_false {g1 g2 : Game}
    (h : CombatSlicePreserved g1 g2) (hfalse : g1.hadAttackersThisCombat = false) :
    g2.hadAttackersThisCombat = false := by
  by_cases hstep : g1.step = .declareAttackers
  · have hstep2 : g2.step = .declareAttackers := h.step_eq.trans hstep
    unfold hadAttackersThisCombat at hfalse ⊢
    rw [hstep] at hfalse
    rw [hstep2]
    have hne : (Step.declareAttackers != Step.declareAttackers) = false := rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff, Bool.not_eq_false'] at hfalse ⊢
    refine ⟨?_, ?_⟩
    · rw [array_filter_isEmpty_eq_true_iff] at hfalse ⊢
      exact h.no_new_attackers hfalse.1
    · rw [h.preserves_slice_any]
      exact hfalse.2
  · have htrue := hadAttackersThisCombat_of_ne_declareAttackers g1 hstep
    rw [hfalse] at htrue
    cases htrue

/-- CR 508.8: Once an attacker-entered-combat event is recorded in
`g1.currentCombatEventSlice`, ANY `CombatSlicePreserved` transition preserves
`hadAttackersThisCombat = true` (even if attacking creatures are later removed
from combat). -/
theorem CombatSlicePreserved.preserves_hadAttackersThisCombat_of_slice_any {g1 g2 : Game}
    (h : CombatSlicePreserved g1 g2)
    (hslice : g1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true) :
    g2.hadAttackersThisCombat = true := by
  by_cases hstep : g2.step = .declareAttackers
  · unfold hadAttackersThisCombat
    rw [hstep]
    simp [h.preserves_slice_any, hslice]
  · exact hadAttackersThisCombat_of_ne_declareAttackers g2 hstep

private theorem combatSlicePreserved_congr {g1 g1' g2 g2' : Game}
    (h : CombatSlicePreserved g1 g2)
    (h1 : g1'.step = g1.step ∧ g1'.turnNumber = g1.turnNumber ∧ g1'.result = g1.result ∧
          g1'.pendingExtraSteps = g1.pendingExtraSteps ∧ g1'.events = g1.events ∧
          objIndexSig g1'.stateIndex = objIndexSig g1.stateIndex ∧
          g1'.objects.map objCombatSig = g1.objects.map objCombatSig)
    (h2 : g2'.step = g2.step ∧ g2'.turnNumber = g2.turnNumber ∧ g2'.result = g2.result ∧
          g2'.pendingExtraSteps = g2.pendingExtraSteps ∧ g2'.events = g2.events ∧
          objIndexSig g2'.stateIndex = objIndexSig g2.stateIndex ∧
          g2'.objects.map objCombatSig = g2.objects.map objCombatSig) :
    CombatSlicePreserved g1' g2' where
  step_eq := h2.1.trans (h.step_eq.trans h1.1.symm)
  turn_eq := h2.2.1.trans (h.turn_eq.trans h1.2.1.symm)
  result_eq := h2.2.2.1.trans (h.result_eq.trans h1.2.2.1.symm)
  extraSteps_eq := h2.2.2.2.1.trans (h.extraSteps_eq.trans h1.2.2.2.1.symm)
  events_size_le := by rw [h1.2.2.2.2.1, h2.2.2.2.2.1]; exact h.events_size_le
  events_prefix := fun i hi => by
    have hi1 : i < g1.events.size := by rw [← h1.2.2.2.2.1]; exact hi
    have hpref := h.events_prefix i hi1
    simp only [h1.2.2.2.2.1, h2.2.2.2.2.1] at hpref ⊢
    exact hpref
  events_suffix_clean := fun i hi hge => by
    have hi2 : i < g2.events.size := by rw [← h2.2.2.2.2.1]; exact hi
    have hge1 : g1.events.size ≤ i := by rw [← h1.2.2.2.2.1]; exact hge
    have hc := h.events_suffix_clean i hi2 hge1
    simp only [h1.2.1, h2.2.2.2.2.1] at hc ⊢
    exact hc
  no_new_attackers := fun hall o hmem => by
    have hbf1 := battlefield_sig_eq_of_same_idx_and_sig h1.2.2.2.2.2.1 h1.2.2.2.2.2.2
    have hbf2 := battlefield_sig_eq_of_same_idx_and_sig h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
    have hall1 : ∀ x ∈ g1.battlefield, x.status.attacking = false := by
      intro x hx
      cases hxa : x.status.attacking with
      | false => rfl
      | true =>
        rcases (hasLiveAttacker_iff_of_bfSig_eq hbf1).mpr ⟨x, hx, hxa⟩ with ⟨x', hx', hx'a⟩
        have hf := hall x' hx'
        rw [hf] at hx'a
        cases hx'a
    cases hatk : o.status.attacking with
    | false => rfl
    | true =>
      rcases (hasLiveAttacker_iff_of_bfSig_eq hbf2).mp ⟨o, hmem, hatk⟩ with ⟨o2, ho2, ho2a⟩
      have hf := h.no_new_attackers hall1 o2 ho2
      rw [hf] at ho2a
      cases ho2a

private theorem hadAttackersThisCombat_eq_of_preserved_and_same_bf {g1 g2 : Game}
    (hpres : CombatSlicePreserved g1 g2)
    (hidx : objIndexSig g2.stateIndex = objIndexSig g1.stateIndex)
    (hsig : g2.objects.map objCombatSig = g1.objects.map objCombatSig) :
    g2.hadAttackersThisCombat = g1.hadAttackersThisCombat := by
  have hbf := battlefield_sig_eq_of_same_idx_and_sig hidx hsig
  by_cases hstep : g1.step = .declareAttackers
  · have hstep2 : g2.step = .declareAttackers := hpres.step_eq.trans hstep
    apply Bool.eq_iff_iff.mpr
    rw [hadAttackersThisCombat_iff_of_declareAttackers g2 hstep2,
        hadAttackersThisCombat_iff_of_declareAttackers g1 hstep,
        hasLiveAttacker_iff_of_bfSig_eq hbf]
    have hslice := Bool.eq_iff_iff.mp hpres.preserves_slice_any
    simp only [Array.any_eq_true] at hslice
    constructor
    · rintro (hl | ⟨ev, hmem, hev⟩)
      · exact Or.inl hl
      · rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
        rcases hslice.mp ⟨i, hi, hev⟩ with ⟨j, hj, hjv⟩
        exact Or.inr ⟨_, Array.getElem_mem hj, hjv⟩
    · rintro (hl | ⟨ev, hmem, hev⟩)
      · exact Or.inl hl
      · rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
        rcases hslice.mpr ⟨i, hi, hev⟩ with ⟨j, hj, hjv⟩
        exact Or.inr ⟨_, Array.getElem_mem hj, hjv⟩
  · have hstep2 : g2.step ≠ .declareAttackers := by rw [hpres.step_eq]; exact hstep
    rw [hadAttackersThisCombat_of_ne_declareAttackers g2 hstep2,
        hadAttackersThisCombat_of_ne_declareAttackers g1 hstep]

private theorem combatSlicePreserved_of_pushEvent_and_sameCore {g g' : Game} (ev : GameEvent)
    (hstep : g'.step = g.step)
    (hturn : g'.turnNumber = g.turnNumber)
    (hres : g'.result = g.result)
    (hextra : g'.pendingExtraSteps = g.pendingExtraSteps)
    (hevs : g'.events = g.events.push ev)
    (hclean : isCombatPhaseBoundaryEvent g.turnNumber ev = false ∧
              isDeclareAttackersStepBeganEvent g.turnNumber ev = false ∧
              isAttackerEnteredCombatEvent ev = false)
    (hnoNew : (∀ o ∈ g.battlefield, o.status.attacking = false) →
              (∀ o ∈ g'.battlefield, o.status.attacking = false)) :
    CombatSlicePreserved g g' where
  step_eq := hstep
  turn_eq := hturn
  result_eq := hres
  extraSteps_eq := hextra
  events_size_le := by rw [hevs, Array.size_push]; omega
  events_prefix := fun i hi => by
    simp only [hevs, Array.getElem_push_lt hi]
  events_suffix_clean := fun i hi hge => by
    have hieq : i = g.events.size := by
      rw [hevs, Array.size_push] at hi
      omega
    subst hieq
    simp only [hevs, Array.getElem_push_eq]
    exact hclean
  no_new_attackers := hnoNew

private theorem combatSlicePreserved_of_same_fields_and_sig {g g' : Game} (ev : GameEvent)
    (hcore : combatCoreFields g' = { combatCoreFields g with events := g.events.push ev })
    (hclean : isCombatPhaseBoundaryEvent g.turnNumber ev = false ∧
              isDeclareAttackersStepBeganEvent g.turnNumber ev = false ∧
              isAttackerEnteredCombatEvent ev = false) :
    CombatSlicePreserved g g' := by
  have hbf := battlefield_sig_eq_of_same_idx_and_sig
    (congrArg CombatCoreFields.idxSig hcore) (congrArg CombatCoreFields.combatSig hcore)
  exact combatSlicePreserved_of_pushEvent_and_sameCore ev
    (congrArg CombatCoreFields.step hcore)
    (congrArg CombatCoreFields.turnNumber hcore)
    (congrArg CombatCoreFields.result hcore)
    (congrArg CombatCoreFields.pendingExtraSteps hcore)
    (congrArg CombatCoreFields.events hcore)
    hclean
    (fun hall o hmem => by
      cases hatk : o.status.attacking with
      | false => rfl
      | true =>
        rcases (hasLiveAttacker_iff_of_bfSig_eq hbf).mp ⟨o, hmem, hatk⟩ with ⟨o1, hmem1, hatk1⟩
        have hf := hall o1 hmem1
        rw [hf] at hatk1
        cases hatk1)

private theorem logMsg_combatCoreFields (g : Game) (msg : String) :
    combatCoreFields (g.logMsg msg) =
      { combatCoreFields g with events := g.events.push (GameEvent.engine g.turnNumber (.logMsg msg)) } := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_engine_combatCoreFields]
  dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
  exact pushEvent_combatCoreFields g _

/-- CR 508.8: Logging a message preserves `hadAttackersThisCombat` identically. -/
theorem logMsg_preserves_hadAttackersThisCombat (g : Game) (msg : String) :
    (g.logMsg msg).hadAttackersThisCombat = g.hadAttackersThisCombat := by
  have hcore := logMsg_combatCoreFields g msg
  have hpres : CombatSlicePreserved g (g.logMsg msg) :=
    combatSlicePreserved_of_same_fields_and_sig _ hcore
      ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩
  exact hadAttackersThisCombat_eq_of_preserved_and_same_bf hpres
    (congrArg CombatCoreFields.idxSig hcore) (congrArg CombatCoreFields.combatSig hcore)

private theorem recordTriggeredWithOrigin_combatSlicePreserved (g : Game)
    (source : EventObject) (controller : PlayerId) (ability : TriggeredAbility) (origin : BatchId) :
    CombatSlicePreserved g (g.recordTriggeredWithOrigin source controller ability origin) := by
  let ev := (GameEvent.triggered g.turnNumber source controller ability origin).withBatch origin
  have hcore : combatCoreFields (g.recordTriggeredWithOrigin source controller ability origin) =
      { combatCoreFields g with events := g.events.push ev } := by
    unfold recordTriggeredWithOrigin
    dsimp only [GameEvent.change, GameEvent.withBatch, GameEvent.triggered]
    rw [applyChange_rules_combatCoreFields]
    dsimp only [applyRulesEvent, applyTriggerQueueEvent]
    exact pushEvent_combatCoreFields g ev
  exact combatSlicePreserved_of_same_fields_and_sig ev hcore
    ⟨isCombatPhaseBoundaryEvent_of_trigger .., isDeclareAttackersStepBeganEvent_of_trigger .., rfl⟩

private theorem enqueueWaitingTriggers_combatSlicePreserved (g : Game)
    (wts : Array WaitingTrigger) :
    CombatSlicePreserved g (g.enqueueWaitingTriggers wts) := by
  unfold enqueueWaitingTriggers
  dsimp only
  split
  · exact CombatSlicePreserved.refl g
  · let wts' := wts.filter (fun wt => g.stillInGame wt.controller)
    let ev := GameEvent.engine g.turnNumber (.enqueueWaitingTriggers wts')
    have hcore : combatCoreFields ((g.pushEvent ev).applyEngineChange (.enqueueWaitingTriggers wts')) =
        { combatCoreFields g with events := g.events.push ev } := by
      dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
      split <;> exact pushEvent_combatCoreFields g ev
    exact combatSlicePreserved_of_same_fields_and_sig ev hcore
      ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩

private theorem closeBatchPlayerDesignations_combatSlicePreserved (batchId : BatchId)
    (g : Game) (pl : Player) :
    CombatSlicePreserved g (closeBatchPlayerDesignations batchId g pl) := by
  have hdesig : ∀ (acc : Game) (p : PlayerId) (d : PlayerDesignation),
      CombatSlicePreserved acc (pushInBatch batchId acc
        (GameEvent.gainedDesignation acc.turnNumber p d (cause := some (.gameRule .staticAbility)))) := by
    intro acc p d
    let ev := (GameEvent.gainedDesignation acc.turnNumber p d (cause := some (.gameRule .staticAbility))).withBatch batchId
    have hcore : combatCoreFields (pushInBatch batchId acc
        (GameEvent.gainedDesignation acc.turnNumber p d (cause := some (.gameRule .staticAbility)))) =
        { combatCoreFields acc with events := acc.events.push ev } := by
      unfold pushInBatch
      dsimp only [GameEvent.gainedDesignation, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_combatCoreFields]
      dsimp only [applyRulesEvent, applyPlayerEvent, applyPlayerStatusEvent,
        applyPlayerRingMonarchDesignationEvent]
      split <;> exact pushEvent_combatCoreFields acc ev
    exact combatSlicePreserved_of_same_fields_and_sig ev hcore
      ⟨isCombatPhaseBoundaryEvent_of_player .., isDeclareAttackersStepBeganEvent_of_player .., rfl⟩
  have hlog : ∀ (acc : Game) (msg : String),
      CombatSlicePreserved acc (pushInBatch batchId acc (GameEvent.engine acc.turnNumber (.logMsg msg))) := by
    intro acc msg
    let ev := GameEvent.engine acc.turnNumber (.logMsg msg)
    have hcore : combatCoreFields (pushInBatch batchId acc ev) =
        { combatCoreFields acc with events := acc.events.push ev } := by
      unfold pushInBatch
      dsimp only [ev, GameEvent.change]
      rw [applyChange_engine_combatCoreFields]
      dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
      exact pushEvent_combatCoreFields acc ev
    exact combatSlicePreserved_of_same_fields_and_sig ev hcore
      ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩
  unfold closeBatchPlayerDesignations
  dsimp only
  split
  · split
    · exact ((hdesig _ _ _).trans (hlog _ _)).trans ((hdesig _ _ _).trans (hlog _ _))
    · exact (hdesig _ _ _).trans (hlog _ _)
  · split
    · exact (hdesig _ _ _).trans (hlog _ _)
    · exact CombatSlicePreserved.refl g

private theorem closeBatchRingBearer_combatSlicePreserved (batchId : BatchId)
    (g : Game) (pl : Player) :
    CombatSlicePreserved g (closeBatchRingBearer batchId g pl) := by
  have hrb : ∀ (acc : Game) (snap : EventObject),
      CombatSlicePreserved acc (pushInBatch batchId acc
        (GameEvent.designation acc.turnNumber snap .ringBearer false
          (cause := .gameRule .staticAbility))) := by
    intro acc snap
    let ev := (GameEvent.designation acc.turnNumber snap .ringBearer false
      (cause := .gameRule .staticAbility)).withBatch batchId
    have hcore : combatCoreFields (pushInBatch batchId acc
        (GameEvent.designation acc.turnNumber snap .ringBearer false
          (cause := .gameRule .staticAbility))) =
        { combatCoreFields acc with events := acc.events.push ev } := by
      unfold pushInBatch
      dsimp only [GameEvent.designation, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_combatCoreFields]
      dsimp only [applyRulesEvent, applyPermanentEvent, applyPermanentDesignationEvent]
      split
      · cases snap.controller.orElse _ <;> exact pushEvent_combatCoreFields acc ev
      · cases snap.id with
        | none => exact pushEvent_combatCoreFields acc ev
        | some _ => exact pushEvent_combatCoreFields acc ev
    exact combatSlicePreserved_of_same_fields_and_sig ev hcore
      ⟨isCombatPhaseBoundaryEvent_of_permanent .., isDeclareAttackersStepBeganEvent_of_permanent .., rfl⟩
  unfold closeBatchRingBearer
  cases pl.ringBearerId with
  | none => exact CombatSlicePreserved.refl g
  | some rid =>
    dsimp only
    cases g.findObject? rid with
    | none => exact hrb g _
    | some o =>
      dsimp only
      split
      · exact CombatSlicePreserved.refl g
      · exact hrb g _

private theorem applyCombatEvent_removedFromCombat_noNewAttackers (g : Game) (eo : EventObject) :
    (∀ o ∈ g.battlefield, o.status.attacking = false) →
      ∀ o ∈ (g.applyCombatEvent (.removedFromCombat eo)).battlefield, o.status.attacking = false := by
  intro hall o hmem
  unfold applyCombatEvent at hmem
  dsimp only at hmem
  split at hmem
  · rename_i idx hfind
    have hi : idx < g.objects.size := g.option_bind_findObjectIdx?_lt eo.id idx hfind
    let oNew : GameObject := { g.objects[idx]'hi with
      status := { (g.objects[idx]'hi).status with attackingTarget := none, blocking := #[], blocked := false } }
    let g' : Game := g.setObjectAt idx oNew hi rfl rfl
    have hsz : g'.objects.size = g.objects.size := by simp [g', Game.setObjectAt]
    have hids : ∀ (k : Nat) (hk : k < g'.objects.size),
        (g'.objects[k]'hk).id = (g.objects[k]'(hsz ▸ hk)).id := by
      intro k hk
      simp only [g', Game.setObjectAt, Array.getElem_set]
      split
      · rename_i heq; subst heq; rfl
      · rfl
    have hfindEq : ∀ id, g'.findObjectIdx? id = g.findObjectIdx? id :=
      findObjectIdx?_eq_of_same_objIdx_and_ids rfl rfl rfl hsz hids
    have hmem' : o ∈ g'.battlefield := hmem
    unfold Game.battlefield at hmem'
    rw [Array.mem_filter] at hmem'
    rcases hmem' with ⟨hzone', hph'⟩
    unfold Game.zoneObjects StateIndex.zoneIds? at hzone'
    have hszC : g'.objects.size = g.objects.size := hsz
    dsimp only at hzone'
    by_cases hcnt : (g.stateIndex.objCount == g.objects.size) = true
    · have hcnt' : (g'.stateIndex.objCount == g'.objects.size) = true := by rw [hszC]; exact hcnt
      simp only [hcnt', ↓reduceIte] at hzone'
      rw [Array.mem_filterMap] at hzone'
      rcases hzone' with ⟨id, hidMem, hmap⟩
      unfold findObject? at hmap
      rw [hfindEq id] at hmap
      cases hidxG : g.findObjectIdx? id with
      | none => rw [hidxG] at hmap; cases hmap
      | some k =>
        rw [hidxG] at hmap
        dsimp only at hmap
        by_cases hk : k < g.objects.size
        · have hk' : k < g'.objects.size := by omega
          rw [Array.getElem?_eq_getElem hk'] at hmap
          dsimp only at hmap
          by_cases hki : idx = k
          · subst hki
            have hoEq : g'.objects[idx]'hk' = oNew := by simp [g', Game.setObjectAt]
            rw [hoEq] at hmap
            split at hmap
            · simp only [Option.some.injEq] at hmap
              rw [← hmap]
              rfl
            · cases hmap
          · have hoEq : g'.objects[k]'hk' = g.objects[k]'hk := by
              simp [g', Game.setObjectAt, Array.getElem_set, hki]
            rw [hoEq] at hmap
            split at hmap
            · cases hmap
              have hmemG : g.objects[k]'hk ∈ g.battlefield := by
                unfold Game.battlefield
                rw [Array.mem_filter]
                refine ⟨?_, hph'⟩
                unfold Game.zoneObjects StateIndex.zoneIds?
                simp only [hcnt, ↓reduceIte]
                rw [Array.mem_filterMap]
                refine ⟨id, hidMem, ?_⟩
                unfold findObject?
                rw [hidxG]
                dsimp only
                rw [Array.getElem?_eq_getElem hk]
                simp_all
              exact hall _ hmemG
            · cases hmap
        · have hk' : ¬(k < g'.objects.size) := by omega
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hk')] at hmap
          cases hmap
    · have hcnt' : (g'.stateIndex.objCount == g'.objects.size) = false := by
        rw [hszC]; exact Bool.eq_false_iff.mpr hcnt
      simp only [hcnt', Bool.false_eq_true, ↓reduceIte] at hzone'
      rw [Array.mem_filter] at hzone'
      rcases hzone' with ⟨hobj', hzk'⟩
      rcases Array.mem_iff_getElem.mp hobj' with ⟨k, hk', hkeq⟩
      by_cases hki : idx = k
      · subst hki
        have hoEq : g'.objects[idx]'hk' = oNew := by simp [g', Game.setObjectAt]
        rw [← hkeq, hoEq]; rfl
      · have hk : k < g.objects.size := by omega
        have hoEq : g'.objects[k]'hk' = g.objects[k]'hk := by
          simp [g', Game.setObjectAt, Array.getElem_set, hki]
        rw [← hkeq, hoEq] at hzk' hph' ⊢
        have hmemG : g.objects[k]'hk ∈ g.battlefield := by
          unfold Game.battlefield
          rw [Array.mem_filter]
          refine ⟨?_, hph'⟩
          unfold Game.zoneObjects
          simp only [Bool.eq_false_iff.mpr hcnt, Bool.false_eq_true, ↓reduceIte]
          rw [Array.mem_filter]
          exact ⟨Array.getElem_mem hk, hzk'⟩
        exact hall _ hmemG
  · exact hall o hmem

private theorem closeBatchNonCreatureCombat_combatSlicePreserved (pre : GameSnapshot)
    (batchId : BatchId) (acc : Game) (o : GameObject) :
    CombatSlicePreserved acc (closeBatchNonCreatureCombat pre batchId acc o) := by
  unfold closeBatchNonCreatureCombat
  split
  · unfold pushInBatch
    dsimp only [GameEvent.removedFromCombat, GameEvent.withBatch, GameEvent.change]
    let ev := (GameEvent.removedFromCombat acc.turnNumber (acc.snapshot o) (cause := .gameRule .staticAbility)).withBatch batchId
    let acc1 : Game := { acc.pushEvent ev with nextBatchId := max acc.nextBatchId (batchId.raw + 1) }
    have hcore := applyChange_rules_combatCoreFields acc1
      (.combat (.removedFromCombat (acc.snapshot o))) (some acc.events.size)
    dsimp only [applyRulesEvent] at hcore
    have hbfEq := battlefield_sig_eq_of_same_idx_and_sig
      (congrArg CombatCoreFields.idxSig hcore) (congrArg CombatCoreFields.combatSig hcore)
    have hstep : (acc1.applyCombatEvent (.removedFromCombat (acc.snapshot o))).step = acc.step := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hturn : (acc1.applyCombatEvent (.removedFromCombat (acc.snapshot o))).turnNumber = acc.turnNumber := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hres : (acc1.applyCombatEvent (.removedFromCombat (acc.snapshot o))).result = acc.result := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hextra : (acc1.applyCombatEvent (.removedFromCombat (acc.snapshot o))).pendingExtraSteps = acc.pendingExtraSteps := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hevs : (acc1.applyCombatEvent (.removedFromCombat (acc.snapshot o))).events = acc.events.push ev := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hbfPush : acc1.battlefield.map objCombatSig = acc.battlefield.map objCombatSig :=
      battlefield_sig_eq_of_same_idx_and_sig (pushEvent_objIndexSig acc ev) rfl
    exact combatSlicePreserved_of_pushEvent_and_sameCore ev
      ((congrArg CombatCoreFields.step hcore).trans hstep)
      ((congrArg CombatCoreFields.turnNumber hcore).trans hturn)
      ((congrArg CombatCoreFields.result hcore).trans hres)
      ((congrArg CombatCoreFields.pendingExtraSteps hcore).trans hextra)
      ((congrArg CombatCoreFields.events hcore).trans hevs)
      ⟨isCombatPhaseBoundaryEvent_of_combat .., isDeclareAttackersStepBeganEvent_of_combat ..,
       isAttackerEnteredCombatEvent_removedFromCombat ..⟩
      (fun hall obj hmem => by
        cases hatk : obj.status.attacking with
        | false => rfl
        | true =>
          rcases (hasLiveAttacker_iff_of_bfSig_eq hbfEq).mp ⟨obj, hmem, hatk⟩ with ⟨o1, ho1Mem, ho1Atk⟩
          have hall1 : ∀ x ∈ acc1.battlefield, x.status.attacking = false := by
            intro x hx
            cases hxa : x.status.attacking with
            | false => rfl
            | true =>
              rcases (hasLiveAttacker_iff_of_bfSig_eq hbfPush).mp ⟨x, hx, hxa⟩ with ⟨x0, hx0, hx0a⟩
              have hf := hall x0 hx0
              rw [hf] at hx0a
              cases hx0a
          have hf := applyCombatEvent_removedFromCombat_noNewAttackers acc1 (acc.snapshot o) hall1 o1 ho1Mem
          rw [hf] at ho1Atk
          cases ho1Atk)
  · exact CombatSlicePreserved.refl acc

private theorem closeBatchConsumeDelayed_combatSlicePreserved (batchId : BatchId)
    (acc : Game) (item : PlayerId × DelayedTriggerKind × EventCause) :
    CombatSlicePreserved acc (closeBatchConsumeDelayed batchId acc item) := by
  unfold closeBatchConsumeDelayed
  dsimp only
  split
  · rename_i dt _
    let ev := (GameEvent.delayedTriggerConsumed acc.turnNumber dt).withBatch batchId
    have hcore : combatCoreFields (pushInBatch batchId acc (GameEvent.delayedTriggerConsumed acc.turnNumber dt)) =
        { combatCoreFields acc with events := acc.events.push ev } := by
      unfold pushInBatch
      dsimp only [GameEvent.delayedTriggerConsumed, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_combatCoreFields]
      dsimp only [applyRulesEvent, applyDelayedTriggerEvent]
      split <;> exact pushEvent_combatCoreFields acc ev
    exact combatSlicePreserved_of_same_fields_and_sig ev hcore
      ⟨isCombatPhaseBoundaryEvent_of_delayedTrigger ..,
       isDeclareAttackersStepBeganEvent_of_delayedTrigger .., rfl⟩
  · exact CombatSlicePreserved.refl acc

private theorem closeBatchEnqueueStep_combatSlicePreserved (batchId : BatchId)
    (preWaiting : Array WaitingTrigger)
    (state : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility))
    (wt : WaitingTrigger) :
    CombatSlicePreserved state.1 (closeBatchEnqueueStep batchId preWaiting state wt).1 := by
  unfold closeBatchEnqueueStep
  dsimp only
  split
  · split
    · exact CombatSlicePreserved.refl state.1
    · let newWt := state.1.waitingTriggers.map (fun t =>
        if t.source.id == wt.source.id && t.ability == wt.ability &&
            ((t.pattern == .thisDealtDamage || t.pattern == .thisDealtNoncombatDamage) &&
              t.ability.grouping == .oncePerBatch) then
          { t with lastKnownPower := some (t.lastKnownPower.getD 0 + wt.lastKnownPower.getD 0) }
        else t)
      let ev := GameEvent.engine state.1.turnNumber (.waitingTriggers newWt)
      have hcore : combatCoreFields (pushInBatch batchId state.1 ev) =
          { combatCoreFields state.1 with events := state.1.events.push ev } := by
        unfold pushInBatch
        dsimp only [ev, GameEvent.change]
        rw [applyChange_engine_combatCoreFields]
        dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
        exact pushEvent_combatCoreFields state.1 ev
      exact combatSlicePreserved_of_same_fields_and_sig ev hcore
        ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩
  · exact recordTriggeredWithOrigin_combatSlicePreserved ..

private theorem array_foldl_combatSlicePreserved {α : Type} (xs : Array α) (init : Game)
    (step : Game → α → Game) (hstep : ∀ acc x, CombatSlicePreserved acc (step acc x)) :
    CombatSlicePreserved init (xs.foldl step init) := by
  rw [← Array.foldl_toList]
  generalize xs.toList = ls
  induction ls generalizing init with
  | nil => exact CombatSlicePreserved.refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact (hstep init x).trans (ih (step init x))

/-- CR 508.8: Closing any rules-event batch via `Game.closeBatch` satisfies
`CombatSlicePreserved` unconditionally — preserving `step`, `turnNumber`,
`result`, `pendingExtraSteps`, and `currentCombatEventSlice.any isAttackerEnteredCombatEvent`,
and never introducing new attacking creatures. -/
theorem closeBatch_combatSlicePreserved (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) :
    CombatSlicePreserved g (g.closeBatch pre batchId batchEvents) := by
  unfold closeBatch
  split
  · exact CombatSlicePreserved.refl g
  · dsimp only
    have h1 := array_foldl_combatSlicePreserved g.players g (closeBatchPlayerDesignations batchId)
      (closeBatchPlayerDesignations_combatSlicePreserved batchId)
    let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
    have h2 := array_foldl_combatSlicePreserved g1.players g1 (closeBatchRingBearer batchId)
      (closeBatchRingBearer_combatSlicePreserved batchId)
    let g2 := g1.players.foldl (closeBatchRingBearer batchId) g1
    have h3 := array_foldl_combatSlicePreserved g2.battlefield g2 (closeBatchNonCreatureCombat pre batchId)
      (closeBatchNonCreatureCombat_combatSlicePreserved pre batchId)
    let g3 := g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2
    have h13 : CombatSlicePreserved g g3 := (h1.trans h2).trans h3
    generalize hwts : ((matchTriggers pre g3 batchEvents).filter (fun wt => g3.stillInGame wt.controller)) = wts
    cases hwtsEmp : wts.isEmpty with
    | true =>
      simp only [↓reduceIte]
      exact h13
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let firedDelayed := wts.filterMap
        (fun wt => match wt.delayedTrigger with | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none | none => none)
      have h4 := array_foldl_combatSlicePreserved firedDelayed g3 (closeBatchConsumeDelayed batchId)
        (closeBatchConsumeDelayed_combatSlicePreserved batchId)
      let g4 := firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3
      have h5 : ∀ (ls : List WaitingTrigger)
          (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
          CombatSlicePreserved st.1 (ls.foldl (closeBatchEnqueueStep batchId g4.waitingTriggers) st).1 := by
        intro ls
        induction ls with
        | nil => intro st; exact CombatSlicePreserved.refl st.1
        | cons wt rest ih =>
          intro st
          simp only [List.foldl_cons]
          exact (closeBatchEnqueueStep_combatSlicePreserved batchId g4.waitingTriggers st wt).trans
            (ih (closeBatchEnqueueStep batchId g4.waitingTriggers st wt))
      have h5' := h5 wts.toList (g4, #[], #[])
      rw [Array.foldl_toList] at h5'
      have h15 := (h13.trans h4).trans h5'
      split
      · exact h15
      · exact h15.trans (enqueueWaitingTriggers_combatSlicePreserved ..)

/-- CR 508.8: `Game.flushPendingPfeCheck` satisfies `CombatSlicePreserved`
and preserves `hadAttackersThisCombat` identically. -/
theorem flushPendingPfeCheck_preserves_hadAttackersThisCombat (g : Game)
    (keepStillPlayable : Bool := false) :
    CombatSlicePreserved g (g.flushPendingPfeCheck keepStillPlayable) ∧
    (g.flushPendingPfeCheck keepStillPlayable).hadAttackersThisCombat = g.hadAttackersThisCombat := by
  have hstep1 : ∀ (acc : Game) (oid : ObjectId) (name : String),
      combatCoreFields (recordEngineInline acc (.logPlayFromExileExpired oid name)) =
        { combatCoreFields acc with
          events := acc.events.push (GameEvent.engine acc.turnNumber (.logPlayFromExileExpired oid name)) } := by
    intro acc oid name
    unfold recordEngineInline
    dsimp only [GameEvent.change]
    rw [applyChange_engine_combatCoreFields]
    dsimp only [applyEngineChange, applyQueueLogPfeChange, applyPfeChange]
    exact pushEvent_combatCoreFields acc _
  have hstep2 : ∀ (acc : Game) (oids : Array ObjectId),
      combatCoreFields (recordEngineInline acc (.clearPfeCheck oids)) =
        { combatCoreFields acc with
          events := acc.events.push (GameEvent.engine acc.turnNumber (.clearPfeCheck oids)) } := by
    intro acc oids
    unfold recordEngineInline
    dsimp only [GameEvent.change]
    rw [applyChange_engine_combatCoreFields]
    dsimp only [applyEngineChange, applyQueueLogPfeChange, applyPfeChange]
    split <;> exact pushEvent_combatCoreFields acc _
  have hfold : ∀ (ls : List ObjectId) (st : Game × Array ObjectId),
      CombatSlicePreserved st.1 (ls.foldl (flushPfeStep keepStillPlayable) st).1 ∧
      objIndexSig (ls.foldl (flushPfeStep keepStillPlayable) st).1.stateIndex = objIndexSig st.1.stateIndex ∧
      (ls.foldl (flushPfeStep keepStillPlayable) st).1.objects.map objCombatSig = st.1.objects.map objCombatSig := by
    intro ls
    induction ls with
    | nil => intro st; exact ⟨CombatSlicePreserved.refl st.1, rfl, rfl⟩
    | cons oid rest ih =>
      intro st
      rcases st with ⟨acc, clearAcc⟩
      simp only [List.foldl_cons]
      have hone : CombatSlicePreserved acc (flushPfeStep keepStillPlayable (acc, clearAcc) oid).1 ∧
          objIndexSig (flushPfeStep keepStillPlayable (acc, clearAcc) oid).1.stateIndex = objIndexSig acc.stateIndex ∧
          (flushPfeStep keepStillPlayable (acc, clearAcc) oid).1.objects.map objCombatSig = acc.objects.map objCombatSig := by
        unfold flushPfeStep
        dsimp only
        cases acc.findObject? oid with
        | none => exact ⟨CombatSlicePreserved.refl acc, rfl, rfl⟩
        | some o =>
          dsimp only
          split
          · split
            · have hc := hstep1 acc oid (acc.name o)
              exact ⟨combatSlicePreserved_of_same_fields_and_sig _ hc
                ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩,
                congrArg CombatCoreFields.idxSig hc,
                congrArg CombatCoreFields.combatSig hc⟩
            · split <;> exact ⟨CombatSlicePreserved.refl acc, rfl, rfl⟩
          · exact ⟨CombatSlicePreserved.refl acc, rfl, rfl⟩
      rcases ih (flushPfeStep keepStillPlayable (acc, clearAcc) oid) with ⟨h2, hidx2, hsig2⟩
      exact ⟨hone.1.trans h2, hidx2.trans hone.2.1, hsig2.trans hone.2.2⟩
  have hres : CombatSlicePreserved g (g.flushPendingPfeCheck keepStillPlayable) ∧
      objIndexSig (g.flushPendingPfeCheck keepStillPlayable).stateIndex = objIndexSig g.stateIndex ∧
      (g.flushPendingPfeCheck keepStillPlayable).objects.map objCombatSig = g.objects.map objCombatSig := by
    unfold flushPendingPfeCheck
    split
    · exact ⟨CombatSlicePreserved.refl g, rfl, rfl⟩
    · dsimp only
      have hf := hfold g.pendingPfeCheck.toList (g, #[])
      rw [Array.foldl_toList] at hf
      split
      · exact hf
      · have hc := hstep2 (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).1
          (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).2
        have hp := combatSlicePreserved_of_same_fields_and_sig _ hc
          ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩
        exact ⟨hf.1.trans hp, (congrArg CombatCoreFields.idxSig hc).trans hf.2.1,
               (congrArg CombatCoreFields.combatSig hc).trans hf.2.2⟩
  exact ⟨hres.1, hadAttackersThisCombat_eq_of_preserved_and_same_bf hres.1 hres.2.1 hres.2.2⟩

/-- CR 508.8: Closing an open synchronous batch via `Game.finishOpenBatchSync`
satisfies `CombatSlicePreserved` unconditionally. -/
theorem finishOpenBatchSync_combatSlicePreserved (g : Game) (batchId : BatchId)
    (startIdx : Nat) (suppressInteractive : Bool := false) :
    CombatSlicePreserved g (g.finishOpenBatchSync batchId startIdx suppressInteractive) := by
  unfold finishOpenBatchSync
  let g2 : Game := { g with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }
  let slice := g2.events.extract (min startIdx g2.events.size) g2.events.size
  let batchEvents := slice.filter (fun ev =>
    match ev.change with
    | .rules _ => ev.batch == some batchId
    | .engine _ => false)
  let g3 : Game :=
    if suppressInteractive || g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty then g2
    else g2.closeBatch (g.withOpenBatchSnapshot g.openBatch (eventsEnd? := some startIdx)) batchId batchEvents
  have hg2 : CombatSlicePreserved g g2 :=
    combatSlicePreserved_congr (CombatSlicePreserved.refl g)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hg3 : CombatSlicePreserved g g3 := by
    by_cases hcond : (suppressInteractive || g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty) = true
    · simp only [g3, hcond, ↓reduceIte]
      exact hg2
    · simp only [g3, hcond, Bool.false_eq_true, ↓reduceIte]
      exact hg2.trans (closeBatch_combatSlicePreserved g2 _ batchId batchEvents)
  change CombatSlicePreserved g
    (if suppressInteractive || g3.suppressInteractiveReplay then g3
     else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork))
  by_cases hsup : (suppressInteractive || g3.suppressInteractiveReplay) = true
  · simp only [hsup, ↓reduceIte]
    exact hg3
  · simp only [hsup, Bool.false_eq_true, ↓reduceIte]
    exact hg3.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1

/-- Helper: pushing an attacker-entered-combat event onto `g.events` (on `g.turnNumber`,
which is neither a combat boundary nor `stepBegan .declareAttackers`) makes
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true`. -/
private theorem currentCombatEventSlice_any_true_of_push_attackerEvent (g g' : Game) (ev : GameEvent)
    (hturn : g'.turnNumber = g.turnNumber)
    (hevs : g'.events = g.events.push ev)
    (hevTurn : ev.turn = g.turnNumber)
    (hnoBound : isCombatPhaseBoundaryEvent g.turnNumber ev = false)
    (hnoStep : isDeclareAttackersStepBeganEvent g.turnNumber ev = false)
    (hatk : isAttackerEnteredCombatEvent ev = true) :
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true := by
  have hbFind :
      ((List.range g'.events.size).reverse.find? fun idx =>
        (g'.events[idx]?).any (isCombatPhaseBoundaryEvent g'.turnNumber)) =
      ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isCombatPhaseBoundaryEvent g.turnNumber)) := by
    rw [hturn]
    apply findLast_preserved_of_suffix_false g.events g'.events
      (isCombatPhaseBoundaryEvent g.turnNumber) (by rw [hevs, Array.size_push]; omega)
      (fun i hi => by simp only [hevs, Array.getElem_push_lt hi])
    intro i hi hge
    have hieq : i = g.events.size := by rw [hevs, Array.size_push] at hi; omega
    subst hieq
    simp only [hevs, Array.getElem_push_eq]
    exact hnoBound
  have hsFind :
      ((List.range g'.events.size).reverse.find? fun idx =>
        (g'.events[idx]?).any (isDeclareAttackersStepBeganEvent g'.turnNumber)) =
      ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isDeclareAttackersStepBeganEvent g.turnNumber)) := by
    rw [hturn]
    apply findLast_preserved_of_suffix_false g.events g'.events
      (isDeclareAttackersStepBeganEvent g.turnNumber) (by rw [hevs, Array.size_push]; omega)
      (fun i hi => by simp only [hevs, Array.getElem_push_lt hi])
    intro i hi hge
    have hieq : i = g.events.size := by rw [hevs, Array.size_push] at hi; omega
    subst hieq
    simp only [hevs, Array.getElem_push_eq]
    exact hnoStep
  have hextract_has : ∀ (start : Nat), start ≤ g.events.size →
      (g'.events.extract start g'.events.size).any isAttackerEnteredCombatEvent = true := by
    intro start hle
    rw [Array.any_eq_true]
    have hlt : g.events.size - start < (g'.events.extract start g'.events.size).size := by
      rw [Array.size_extract, hevs, Array.size_push]; omega
    refine ⟨g.events.size - start, hlt, ?_⟩
    rw [Array.getElem_extract]
    have hidx : start + (g.events.size - start) = g.events.size := by omega
    simp only [hevs, hidx, Array.getElem_push_eq]
    exact hatk
  unfold currentCombatEventSlice
  rw [hbFind]
  cases h1 : ((List.range g.events.size).reverse.find? fun idx =>
      (g.events[idx]?).any (isCombatPhaseBoundaryEvent g.turnNumber)) with
  | some boundIdx =>
    have hlt : boundIdx < g.events.size := ((range_reverse_find?_eq_some_iff ..).mp h1).1
    exact hextract_has (boundIdx + 1) (by omega)
  | none =>
    rw [hsFind]
    cases h2 : ((List.range g.events.size).reverse.find? fun idx =>
        (g.events[idx]?).any (isDeclareAttackersStepBeganEvent g.turnNumber)) with
    | some startIdx =>
      have hlt : startIdx < g.events.size := ((range_reverse_find?_eq_some_iff ..).mp h2).1
      exact hextract_has (startIdx + 1) (by omega)
    | none =>
      rw [Array.any_eq_true]
      have hmem : ev ∈ g'.events.filter (·.turn == g'.turnNumber) := by
        rw [Array.mem_filter, hevs]
        exact ⟨Array.mem_push_self .., by rw [hevTurn, hturn]; exact beq_self_eq_true _⟩
      rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, hieq⟩
      exact ⟨i, hi, by rw [hieq]; exact hatk⟩

private theorem applyCombatEvent_step_turn_events (g : Game) (ce : CombatEvent) :
    (g.applyCombatEvent ce).step = g.step ∧
    (g.applyCombatEvent ce).turnNumber = g.turnNumber ∧
    (g.applyCombatEvent ce).events = g.events := by
  cases ce with
  | attackersDeclared p decls =>
    unfold applyCombatEvent
    dsimp only
    rw [← Array.foldl_toList]
    suffices ∀ (ls : List (EventObject × AttackTarget)) (acc : Game),
        (ls.foldl (fun acc (attacker, target) =>
          match h : attacker.id.bind acc.findObjectIdx? with
          | some i =>
            have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt attacker.id i h
            let o := acc.objects[i]
            acc.setObjectAt i { o with status := { o.status with attackingTarget := some target } } hi rfl rfl
          | none => acc) acc).step = acc.step ∧
        (ls.foldl (fun acc (attacker, target) =>
          match h : attacker.id.bind acc.findObjectIdx? with
          | some i =>
            have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt attacker.id i h
            let o := acc.objects[i]
            acc.setObjectAt i { o with status := { o.status with attackingTarget := some target } } hi rfl rfl
          | none => acc) acc).turnNumber = acc.turnNumber ∧
        (ls.foldl (fun acc (attacker, target) =>
          match h : attacker.id.bind acc.findObjectIdx? with
          | some i =>
            have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt attacker.id i h
            let o := acc.objects[i]
            acc.setObjectAt i { o with status := { o.status with attackingTarget := some target } } hi rfl rfl
          | none => acc) acc).events = acc.events from this decls.toList g
    intro ls
    induction ls with
    | nil => intro acc; exact ⟨rfl, rfl, rfl⟩
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih _ with ⟨hs, ht, he⟩
      refine ⟨hs.trans ?_, ht.trans ?_, he.trans ?_⟩ <;> (split <;> rfl)
  | becameAttacking eo tgt =>
    unfold applyCombatEvent; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  | blockersDeclared p decls =>
    unfold applyCombatEvent
    dsimp only
    rw [← Array.foldl_toList]
    suffices ∀ (ls : List (EventObject × ObjectId)) (acc : Game),
        (ls.foldl (fun acc (blocker, attackerId) =>
          match h : blocker.id.bind acc.findObjectIdx? with
          | some i =>
            have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt blocker.id i h
            let o := acc.objects[i]
            let st := { o.status with blocking := if o.status.blocking.contains attackerId then o.status.blocking else o.status.blocking.push attackerId }
            acc.setObjectAt i { o with status := st } hi rfl rfl
          | none => acc) acc).step = acc.step ∧
        (ls.foldl (fun acc (blocker, attackerId) =>
          match h : blocker.id.bind acc.findObjectIdx? with
          | some i =>
            have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt blocker.id i h
            let o := acc.objects[i]
            let st := { o.status with blocking := if o.status.blocking.contains attackerId then o.status.blocking else o.status.blocking.push attackerId }
            acc.setObjectAt i { o with status := st } hi rfl rfl
          | none => acc) acc).turnNumber = acc.turnNumber ∧
        (ls.foldl (fun acc (blocker, attackerId) =>
          match h : blocker.id.bind acc.findObjectIdx? with
          | some i =>
            have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt blocker.id i h
            let o := acc.objects[i]
            let st := { o.status with blocking := if o.status.blocking.contains attackerId then o.status.blocking else o.status.blocking.push attackerId }
            acc.setObjectAt i { o with status := st } hi rfl rfl
          | none => acc) acc).events = acc.events from this decls.toList g
    intro ls
    induction ls with
    | nil => intro acc; exact ⟨rfl, rfl, rfl⟩
    | cons x rest ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases ih _ with ⟨hs, ht, he⟩
      refine ⟨hs.trans ?_, ht.trans ?_, he.trans ?_⟩ <;> (split <;> rfl)
  | becameBlocked eo bl =>
    unfold applyCombatEvent; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  | addedBlockers _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
  | remainedUnblocked _ => exact ⟨rfl, rfl, rfl⟩
  | damageAssigned _ forAtk _ =>
    unfold applyCombatEvent; cases forAtk <;> exact ⟨rfl, rfl, rfl⟩
  | removedFromCombat eo =>
    unfold applyCombatEvent; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

/-- CR 508.8 / 508.1: Recording a non-empty `GameEvent.attackersDeclared` on
`g.turnNumber` (whether inside or outside an open batch) guarantees that
`currentCombatEventSlice` contains an attacker-entered-combat event and
`hadAttackersThisCombat = true`. -/
theorem record_attackersDeclared_makes_hadAttackersThisCombat (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget)) (cause : Option EventCause := none)
    (hne : decls.isEmpty = false) :
    let g' := g.record (GameEvent.attackersDeclared g.turnNumber p decls cause)
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      let r1 := (st.applySingleRulesEventInBatch bid
        (GameEvent.attackersDeclared st.turnNumber p decls cause)).1
      r1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true := by
    intro st bid
    unfold applySingleRulesEventInBatch GameEvent.attackersDeclared
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join (cause.getD (.turnBased .declareAttackers))
    let ev' : GameEvent := .rules st.turnNumber (.combat (.attackersDeclared p decls)) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hcore := applyChange_rules_combatCoreFields st1 (.combat (.attackersDeclared p decls)) (some st.events.size)
    dsimp only [applyRulesEvent] at hcore
    have hce := applyCombatEvent_step_turn_events st1 (.attackersDeclared p decls)
    have hturn : (st1.applyChange (.rules (.combat (.attackersDeclared p decls))) (some st.events.size)).turnNumber = st.turnNumber :=
      (congrArg CombatCoreFields.turnNumber hcore).trans hce.2.1
    have hevs : (st1.applyChange (.rules (.combat (.attackersDeclared p decls))) (some st.events.size)).events = st.events.push ev' :=
      (congrArg CombatCoreFields.events hcore).trans hce.2.2
    have hok : (st1.applyChange (.rules (.combat (.attackersDeclared p decls))) (some st.events.size)).currentCombatEventSlice.any isAttackerEnteredCombatEvent = true :=
      currentCombatEventSlice_any_true_of_push_attackerEvent st _ ev' hturn hevs rfl
        (isCombatPhaseBoundaryEvent_of_combat ..)
        (isDeclareAttackersStepBeganEvent_of_combat ..)
        ((isAttackerEnteredCombatEvent_attackersDeclared_iff ..).mpr hne)
    cases resCause.2.1 with
    | none => exact hok
    | some _ => exact hok
  dsimp only
  unfold record applyEvent
  dsimp only [GameEvent.attackersDeclared]
  cases hcb : g.currentBatch with
  | some pair =>
    dsimp only
    have hslice := hsingle g pair.1
    exact ⟨hslice, (CombatSlicePreserved.refl _).preserves_hadAttackersThisCombat_of_slice_any hslice⟩
  | none =>
    dsimp only
    have hslice : (({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.attackersDeclared p decls)) (cause.getD (.turnBased .declareAttackers)) none)).1.currentCombatEventSlice.any
        isAttackerEnteredCombatEvent = true :=
      hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
    generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.attackersDeclared p decls)) (cause.getD (.turnBased .declareAttackers)) none) = res at hslice ⊢
    have hcl := closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]
    let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
    have hslice3 : g3.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true := by
      rw [hcl.preserves_slice_any]
      exact hslice
    split
    · exact ⟨hslice3, (CombatSlicePreserved.refl _).preserves_hadAttackersThisCombat_of_slice_any hslice3⟩
    · have hpfe := (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1
      have hslice4 : (g3.flushPendingPfeCheck g3.hasPendingPfeWork).currentCombatEventSlice.any
          isAttackerEnteredCombatEvent = true := by
        rw [hpfe.preserves_slice_any]
        exact hslice3
      exact ⟨hslice4, hpfe.preserves_hadAttackersThisCombat_of_slice_any hslice3⟩

/-- CR 508.8 / 508.4: Recording `GameEvent.becameAttacking` on `g.turnNumber`
(from `Movement.lean`, `Tokens.lean`, `ResolutionChoices/Option.lean`, or
`TriggerMatch/Batch.lean`, whether inside or outside an open batch) guarantees
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`hadAttackersThisCombat = true`. -/
theorem record_becameAttacking_makes_hadAttackersThisCombat (g : Game)
    (creature : EventObject) (target : AttackTarget) (cause : EventCause) :
    let g' := g.record (GameEvent.becameAttacking g.turnNumber creature target cause)
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      let r1 := (st.applySingleRulesEventInBatch bid
        (GameEvent.becameAttacking st.turnNumber creature target cause)).1
      r1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true := by
    intro st bid
    unfold applySingleRulesEventInBatch GameEvent.becameAttacking
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join cause
    let ev' : GameEvent := .rules st.turnNumber (.combat (.becameAttacking creature target)) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hcore := applyChange_rules_combatCoreFields st1 (.combat (.becameAttacking creature target)) (some st.events.size)
    dsimp only [applyRulesEvent] at hcore
    have hce := applyCombatEvent_step_turn_events st1 (.becameAttacking creature target)
    have hturn : (st1.applyChange (.rules (.combat (.becameAttacking creature target))) (some st.events.size)).turnNumber = st.turnNumber :=
      (congrArg CombatCoreFields.turnNumber hcore).trans hce.2.1
    have hevs : (st1.applyChange (.rules (.combat (.becameAttacking creature target))) (some st.events.size)).events = st.events.push ev' :=
      (congrArg CombatCoreFields.events hcore).trans hce.2.2
    have hok : (st1.applyChange (.rules (.combat (.becameAttacking creature target))) (some st.events.size)).currentCombatEventSlice.any isAttackerEnteredCombatEvent = true :=
      currentCombatEventSlice_any_true_of_push_attackerEvent st _ ev' hturn hevs rfl
        (isCombatPhaseBoundaryEvent_of_combat ..)
        (isDeclareAttackersStepBeganEvent_of_combat ..)
        (isAttackerEnteredCombatEvent_becameAttacking ..)
    cases resCause.2.1 with
    | none => exact hok
    | some _ => exact hok
  dsimp only
  unfold record applyEvent
  dsimp only [GameEvent.becameAttacking]
  cases hcb : g.currentBatch with
  | some pair =>
    dsimp only
    have hslice := hsingle g pair.1
    exact ⟨hslice, (CombatSlicePreserved.refl _).preserves_hadAttackersThisCombat_of_slice_any hslice⟩
  | none =>
    dsimp only
    have hslice : (({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.becameAttacking creature target)) cause none)).1.currentCombatEventSlice.any
        isAttackerEnteredCombatEvent = true :=
      hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
    generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.becameAttacking creature target)) cause none) = res at hslice ⊢
    have hcl := closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]
    let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
    have hslice3 : g3.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true := by
      rw [hcl.preserves_slice_any]
      exact hslice
    split
    · exact ⟨hslice3, (CombatSlicePreserved.refl _).preserves_hadAttackersThisCombat_of_slice_any hslice3⟩
    · have hpfe := (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1
      have hslice4 : (g3.flushPendingPfeCheck g3.hasPendingPfeWork).currentCombatEventSlice.any
          isAttackerEnteredCombatEvent = true := by
        rw [hpfe.preserves_slice_any]
        exact hslice3
      exact ⟨hslice4, hpfe.preserves_hadAttackersThisCombat_of_slice_any hslice3⟩

/-- CR 508.8: Recording an empty `attackersDeclared _ #[]` satisfies
`CombatSlicePreserved` and leaves `hadAttackersThisCombat = false` unchanged. -/
theorem record_attackersDeclared_empty_preserves_hadAttackersThisCombat_false (g : Game)
    (p : PlayerId) (cause : Option EventCause := none) :
    CombatSlicePreserved g (g.record (GameEvent.attackersDeclared g.turnNumber p #[] cause)) ∧
    (g.hadAttackersThisCombat = false →
      (g.record (GameEvent.attackersDeclared g.turnNumber p #[] cause)).hadAttackersThisCombat = false) := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      CombatSlicePreserved st
        (st.applySingleRulesEventInBatch bid
          (GameEvent.attackersDeclared st.turnNumber p #[] cause)).1 := by
    intro st bid
    unfold applySingleRulesEventInBatch GameEvent.attackersDeclared
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join (cause.getD (.turnBased .declareAttackers))
    let ev' : GameEvent := .rules st.turnNumber (.combat (.attackersDeclared p #[])) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hcore := applyChange_rules_combatCoreFields st1 (.combat (.attackersDeclared p #[])) (some st.events.size)
    dsimp only [applyRulesEvent, applyCombatEvent] at hcore
    have hfinal : combatCoreFields (st1.applyChange (.rules (.combat (.attackersDeclared p #[]))) (some st.events.size)) =
        { combatCoreFields st with events := st.events.push ev' } :=
      hcore.trans (pushEvent_combatCoreFields st ev')
    have hok := combatSlicePreserved_of_same_fields_and_sig ev' hfinal
      ⟨isCombatPhaseBoundaryEvent_of_combat .., isDeclareAttackersStepBeganEvent_of_combat ..,
       isAttackerEnteredCombatEvent_attackersDeclared_empty ..⟩
    cases resCause.2.1 with
    | none => exact hok
    | some _ =>
      exact combatSlicePreserved_congr hok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpres : CombatSlicePreserved g (g.record (GameEvent.attackersDeclared g.turnNumber p #[] cause)) := by
    unfold record applyEvent
    dsimp only [GameEvent.attackersDeclared]
    cases hcb : g.currentBatch with
    | some pair => exact hsingle g pair.1
    | none =>
      dsimp only
      have h1 : CombatSlicePreserved { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
          (({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
            ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.attackersDeclared p #[])) (cause.getD (.turnBased .declareAttackers)) none)).1 :=
        hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
      generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
        ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.attackersDeclared p #[])) (cause.getD (.turnBased .declareAttackers)) none) = res at h1 ⊢
      have h1' : CombatSlicePreserved g { res.1 with currentBatch := none } :=
        combatSlicePreserved_congr h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
      have h2 : CombatSlicePreserved g g3 :=
        h1'.trans (closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2])
      split
      · exact h2
      · exact h2.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1
  exact ⟨hpres, hpres.preserves_hadAttackersThisCombat_false⟩

/-- CR 508.8 / 506.4: Recording `GameEvent.removedFromCombat` satisfies
`CombatSlicePreserved`, so removing attackers from combat NEVER erases a prior
`attackersDeclared` or `becameAttacking` event from `currentCombatEventSlice`. -/
theorem record_removedFromCombat_combatSlicePreserved (g : Game)
    (eo : EventObject) (cause : EventCause) :
    CombatSlicePreserved g (g.record (GameEvent.removedFromCombat g.turnNumber eo cause)) := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      CombatSlicePreserved st
        (st.applySingleRulesEventInBatch bid
          (GameEvent.removedFromCombat st.turnNumber eo cause)).1 := by
    intro st bid
    unfold applySingleRulesEventInBatch GameEvent.removedFromCombat
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join cause
    let ev' : GameEvent := .rules st.turnNumber (.combat (.removedFromCombat eo)) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hcore := applyChange_rules_combatCoreFields st1 (.combat (.removedFromCombat eo)) (some st.events.size)
    dsimp only [applyRulesEvent] at hcore
    have hce := applyCombatEvent_step_turn_events st1 (.removedFromCombat eo)
    have hres : (st1.applyCombatEvent (.removedFromCombat eo)).result = st.result := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hextra : (st1.applyCombatEvent (.removedFromCombat eo)).pendingExtraSteps = st.pendingExtraSteps := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hbfEq := battlefield_sig_eq_of_same_idx_and_sig
      (congrArg CombatCoreFields.idxSig hcore) (congrArg CombatCoreFields.combatSig hcore)
    have hbfPush : st1.battlefield.map objCombatSig = st.battlefield.map objCombatSig :=
      battlefield_sig_eq_of_same_idx_and_sig (pushEvent_objIndexSig st ev') rfl
    have hpres : CombatSlicePreserved st (st1.applyChange (.rules (.combat (.removedFromCombat eo))) (some st.events.size)) :=
      combatSlicePreserved_of_pushEvent_and_sameCore ev'
        ((congrArg CombatCoreFields.step hcore).trans hce.1)
        ((congrArg CombatCoreFields.turnNumber hcore).trans hce.2.1)
        ((congrArg CombatCoreFields.result hcore).trans hres)
        ((congrArg CombatCoreFields.pendingExtraSteps hcore).trans hextra)
        ((congrArg CombatCoreFields.events hcore).trans hce.2.2)
        ⟨isCombatPhaseBoundaryEvent_of_combat .., isDeclareAttackersStepBeganEvent_of_combat ..,
         isAttackerEnteredCombatEvent_removedFromCombat ..⟩
        (fun hall obj hmem => by
          cases hatk : obj.status.attacking with
          | false => rfl
          | true =>
            rcases (hasLiveAttacker_iff_of_bfSig_eq hbfEq).mp ⟨obj, hmem, hatk⟩ with ⟨o1, ho1Mem, ho1Atk⟩
            have hall1 : ∀ x ∈ st1.battlefield, x.status.attacking = false := by
              intro x hx
              cases hxa : x.status.attacking with
              | false => rfl
              | true =>
                rcases (hasLiveAttacker_iff_of_bfSig_eq hbfPush).mp ⟨x, hx, hxa⟩ with ⟨x0, hx0, hx0a⟩
                have hf := hall x0 hx0
                rw [hf] at hx0a
                cases hx0a
            have hf := applyCombatEvent_removedFromCombat_noNewAttackers st1 eo hall1 o1 ho1Mem
            rw [hf] at ho1Atk
            cases ho1Atk)
    cases resCause.2.1 with
    | none => exact hpres
    | some _ =>
      exact combatSlicePreserved_congr hpres ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold record applyEvent
  dsimp only [GameEvent.removedFromCombat]
  cases hcb : g.currentBatch with
  | some pair => exact hsingle g pair.1
  | none =>
    dsimp only
    have h1 : CombatSlicePreserved { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
        (({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
          ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.removedFromCombat eo)) cause none)).1 :=
      hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
    generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber (.combat (.removedFromCombat eo)) cause none) = res at h1 ⊢
    have h1' : CombatSlicePreserved g { res.1 with currentBatch := none } :=
      combatSlicePreserved_congr h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
    have h2 : CombatSlicePreserved g g3 :=
      h1'.trans (closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2])
    split
    · exact h2
    · exact h2.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1

/-- CR 508.8 / 506.4: Once an attacker was declared or entered attacking during
this combat, removing it from combat via `GameEvent.removedFromCombat` STILL
leaves `hadAttackersThisCombat = true` (so declare blockers and combat damage
are NOT skipped). -/
theorem record_removedFromCombat_preserves_hadAttackersThisCombat_true (g : Game)
    (eo : EventObject) (cause : EventCause)
    (hslice : g.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true) :
    (g.record (GameEvent.removedFromCombat g.turnNumber eo cause)).hadAttackersThisCombat = true :=
  (record_removedFromCombat_combatSlicePreserved g eo cause).preserves_hadAttackersThisCombat_of_slice_any hslice

theorem record_removedFromCombat_preserves_hadAttackersThisCombat_false (g : Game)
    (eo : EventObject) (cause : EventCause)
    (hfalse : g.hadAttackersThisCombat = false) :
    (g.record (GameEvent.removedFromCombat g.turnNumber eo cause)).hadAttackersThisCombat = false :=
  (record_removedFromCombat_combatSlicePreserved g eo cause).preserves_hadAttackersThisCombat_false hfalse

/-- CR 508.8 / 703.4q: Recording `GameEvent.manaEmptied` satisfies
`CombatSlicePreserved`. -/
theorem record_manaEmptied_preserves_hadAttackersThisCombat (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (keptColorless : Bool) (cause : Option EventCause)
    (keptColor? : Option Color) :
    CombatSlicePreserved g
      (g.record (GameEvent.manaEmptied g.turnNumber p units keptColorless cause keptColor?)) := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      CombatSlicePreserved st
        (st.applySingleRulesEventInBatch bid
          (GameEvent.manaEmptied st.turnNumber p units keptColorless cause keptColor?)).1 := by
    intro st bid
    unfold applySingleRulesEventInBatch GameEvent.manaEmptied
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join (cause.getD (.turnBased .emptyManaPools))
    let ev' : GameEvent := .rules st.turnNumber (.player (.manaEmptied p units keptColorless keptColor?)) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hcore := applyChange_rules_combatCoreFields st1
      (.player (.manaEmptied p units keptColorless keptColor?)) (some st.events.size)
    have hpm : combatCoreFields (st1.applyRulesEvent (.player (.manaEmptied p units keptColorless keptColor?)) (some st.events.size)) =
        { combatCoreFields st with events := st.events.push ev' } := by
      dsimp only [applyRulesEvent, applyPlayerEvent, applyPlayerManaEvent]
      split <;> exact pushEvent_combatCoreFields st ev'
    have hfinal := hcore.trans hpm
    have hok := combatSlicePreserved_of_same_fields_and_sig ev' hfinal
      ⟨isCombatPhaseBoundaryEvent_of_player .., isDeclareAttackersStepBeganEvent_of_player ..,
       isAttackerEnteredCombatEvent_player ..⟩
    cases resCause.2.1 with
    | none => exact hok
    | some _ =>
      exact combatSlicePreserved_congr hok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold record applyEvent
  dsimp only [GameEvent.manaEmptied]
  cases hcb : g.currentBatch with
  | some pair => exact hsingle g pair.1
  | none =>
    dsimp only
    have h1 : CombatSlicePreserved { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
        (({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
          ⟨g.nextBatchId⟩ (.rules g.turnNumber (.player (.manaEmptied p units keptColorless keptColor?)) (cause.getD (.turnBased .emptyManaPools)) none)).1 :=
      hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
    generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber (.player (.manaEmptied p units keptColorless keptColor?)) (cause.getD (.turnBased .emptyManaPools)) none) = res at h1 ⊢
    have h1' : CombatSlicePreserved g { res.1 with currentBatch := none } :=
      combatSlicePreserved_congr h1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
    have h2 : CombatSlicePreserved g g3 :=
      h1'.trans (closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2])
    split
    · exact h2
    · exact h2.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1

/-- CR 508.8 / 703.4q: When no living player has unspent mana in their mana pool,
`g.emptyManaPools` is definitionally the identity `g`. -/
theorem emptyManaPools_eq_self_of_empty (g : Game) (endingCombat : Bool := false)
    (hemp : g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    g.emptyManaPools endingCombat = g := by
  unfold emptyManaPools
  simp [hemp]

/-- CR 508.8 / 703.4q: Even when players hold unspent mana, each mana-emptying
step (`record (.manaEmptied ..)` paired with `logMsg`) satisfies
`CombatSlicePreserved`, leaving `step`, `turnNumber`, `over`, `pendingExtraSteps`,
`hadAttackersThisCombat = false`, and
`currentCombatEventSlice.any isAttackerEnteredCombatEvent` invariant. -/
theorem emptyManaPools_step_combatSlicePreserved (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (keptColorless : Bool) (cause : Option EventCause)
    (keptColor? : Option Color) (msg : String) :
    CombatSlicePreserved g
      ((g.record (GameEvent.manaEmptied g.turnNumber p units keptColorless cause keptColor?)).logMsg msg) ∧
    CombatSlicePreserved g
      ((g.logMsg msg).record (GameEvent.manaEmptied (g.logMsg msg).turnNumber p units keptColorless cause keptColor?)) := by
  have hlog : ∀ (st : Game), CombatSlicePreserved st (st.logMsg msg) := fun st =>
    combatSlicePreserved_of_same_fields_and_sig _ (logMsg_combatCoreFields st msg)
      ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩
  exact ⟨(record_manaEmptied_preserves_hadAttackersThisCombat g p units keptColorless cause keptColor?).trans (hlog _),
         (hlog g).trans (record_manaEmptied_preserves_hadAttackersThisCombat (g.logMsg msg) p units keptColorless cause keptColor?)⟩

/-- CR 508.8 / 508.1: Declaring zero attackers (`ids = #[]`) via
`declareAttackersWith` never opens an Enlist choice and delegates directly to
`commitDeclaredAttackersWith drain p #[] ...`. -/
theorem declareAttackersWith_empty_eq_commit (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[]) :
    g.declareAttackersWith drain p #[] defender each planeswalkers exertAttackers =
      g.commitDeclaredAttackersWith drain p #[] defender each planeswalkers exertAttackers #[] := by
  unfold declareAttackersWith
  rfl

/-! ## Section 4: Turn-Machine Step Advancement, Full Skip Pipeline & Non-Skip Continuation -/

/-- CR 508.1: Entering `.beginStepBody .declareAttackers` with a living active
player opens `Pending.declareAttackers` so the active player chooses attackers
(possibly none). -/
theorem stepTurnMachineWith_beginStepBody_declareAttackers_alive (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false)
    (halive : g.stillInGame g.activePlayer = true) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —"
    g.stepTurnMachineWith drain (.beginStepBody .declareAttackers) =
      g0.change (.pending .declareAttackers) := by
  have hlogPl : (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").players = g.players := by
    unfold logMsg change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players]; rfl
  have hlogAp : (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").activePlayer = g.activePlayer :=
    congrArg CombatCoreFields.activePlayer (logMsg_combatCoreFields g s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —")
  have halive0 : (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").stillInGame
      (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").activePlayer = true := by
    unfold stillInGame Game.HasPlayer Game.playerOf
    simp only [hlogPl, hlogAp]
    exact halive
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, halive0, Bool.not_true]

/-- CR 508.8 / 800.4j: Entering `.beginStepBody .declareAttackers` when the
active player has already left the game skips `Pending.declareAttackers` and
chains `.receivePriority`, keeping `hadAttackersThisCombat = false` so
advancing out of `.declareAttackers` takes the CR 508.8 skip. -/
theorem stepTurnMachineWith_beginStepBody_declareAttackers_departed (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false)
    (hdead : g.stillInGame g.activePlayer = false) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —"
    g.stepTurnMachineWith drain (.beginStepBody .declareAttackers) =
      g0.chainTask (.driver (.receivePriority g0.activePlayer)) := by
  have hlogPl : (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").players = g.players := by
    unfold logMsg change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players]; rfl
  have hlogAp : (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").activePlayer = g.activePlayer :=
    congrArg CombatCoreFields.activePlayer (logMsg_combatCoreFields g s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —")
  have hdead0 : (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").stillInGame
      (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —").activePlayer = false := by
    unfold stillInGame Game.HasPlayer Game.playerOf
    simp only [hlogPl, hlogAp]
    exact hdead
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hdead0, Bool.not_false]

/-- **Core CR 508.8 Skip Theorem**: Advancing from `.declareAttackers` when
`hadAttackersThisCombat = false` (no creatures were declared as attackers or
put onto the battlefield attacking this combat) skips BOTH `.declareBlockers`
and `.combatDamage`, recording `stepEnded .declareAttackers` and chaining
`.driver (.turnStep (.beginStepCont .endOfCombat))` directly (even if
`pendingExtraSteps` were non-empty). -/
theorem stepTurnMachineWith_advanceStep_declareAttackers_skip (g : Game)
    (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.emptyManaPools.step = .declareAttackers)
    (hnoAtk : g.emptyManaPools.hadAttackersThisCombat = false) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .declareAttackers
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hstep, Step.declareAttackers_next?,
    beq_self_eq_true, hnoAtk, Bool.not_false, Bool.and_self]

/-- CR 508.8 Skip Corollary (empty mana pools): When no living player has unspent
mana, `g.step = .declareAttackers`, and `g.hadAttackersThisCombat = false`,
`stepTurnMachineWith drain .advanceStep` skips straight to `.beginStepCont .endOfCombat`. -/
theorem stepTurnMachineWith_advanceStep_declareAttackers_skip_emptyMana (g : Game)
    (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .declareAttackers)
    (hnoAtk : g.hadAttackersThisCombat = false)
    (hmana : g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := g.recordStepEnded .declareAttackers
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  have heq : g.emptyManaPools = g := emptyManaPools_eq_self_of_empty g false hmana
  have h := stepTurnMachineWith_advanceStep_declareAttackers_skip g drain hover
    (by rw [heq]; exact hstep) (by rw [heq]; exact hnoAtk)
  simpa only [heq] using h

/-- CR 508.8 Skip Pipeline Stage 2: `.beginStepCont .endOfCombat` reached directly
from `.declareAttackers` does NOT call `clearCombat` and chains `.beginStep .endOfCombat`. -/
theorem stepTurnMachineWith_beginStepCont_endOfCombat_from_declareAttackers (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) (hstep : g.step = .declareAttackers) :
    g.stepTurnMachineWith drain (.beginStepCont .endOfCombat) =
      g.chainTask (.driver (.turnStep (.beginStep .endOfCombat))) := by
  unfold stepTurnMachineWith
  have hne : (Step.declareAttackers == Step.endOfCombat) = false := rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hstep, hne, Bool.false_and]

/-- CR 508.8 Skip Pipeline Stage 3: `.beginStep .endOfCombat` clears proposal
scopes and step flags, emits ZERO `phaseBegan` events (`isPhaseStartStep .endOfCombat = false`,
staying inside the same combat phase), and chains `.beginStepAfterPhaseBegan .endOfCombat`. -/
theorem stepTurnMachineWith_beginStep_endOfCombat (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]
    g.stepTurnMachineWith drain (.beginStep .endOfCombat) =
      if g0.over then g0
      else g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 508.8 Skip Pipeline Stage 4: `.beginStepAfterPhaseBegan .endOfCombat`
records `stepBegan .endOfCombat` (moving `step` directly from `.declareAttackers`
to `.endOfCombat` without ever entering `.declareBlockers` or `.combatDamage`)
and chains `.beginStepBody .endOfCombat`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_endOfCombat (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) :
    let g1 := g.recordStepBegan .endOfCombat
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .endOfCombat) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .endOfCombat))) := by
  unfold stepTurnMachineWith
  have hne : (Step.endOfCombat == Step.draw) = false := rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]

/-- CR 508.8 Skip Pipeline Stage 5: `.beginStepBody .endOfCombat` logs the step
banner and chains `.driver (.receivePriority activePlayer)` directly — opening
NEITHER `Pending.declareBlockers` NOR `Pending.assignCombatDamage`. -/
theorem stepTurnMachineWith_beginStepBody_endOfCombat (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let gLog := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.endOfCombat} —"
    g.stepTurnMachineWith drain (.beginStepBody .endOfCombat) =
      gLog.chainTask (.driver (.receivePriority gLog.activePlayer)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- **Core CR 508.8 Non-Skip Theorem**: Advancing from `.declareAttackers` when
`hadAttackersThisCombat = true` (at least one creature was declared as an
attacker or put onto the battlefield attacking this combat) with no pending
extra steps does NOT skip — it records `stepEnded .declareAttackers` and chains
`.driver (.turnStep (.beginStepCont .declareBlockers))`. -/
theorem stepTurnMachineWith_advanceStep_declareAttackers_noSkip (g : Game)
    (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.emptyManaPools.step = .declareAttackers)
    (hatk : g.emptyManaPools.hadAttackersThisCombat = true)
    (hnoExtra : g.emptyManaPools.pendingExtraSteps.back? = none) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .declareAttackers
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  have hnextExtra : g.emptyManaPools.nextStepIsExtraCombat = false :=
    nextStepIsExtraCombat_of_declareAttackers g.emptyManaPools hstep
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hstep, Step.declareAttackers_next?,
    beq_self_eq_true, hatk, Bool.not_true, Bool.and_false, hnoExtra, hnextExtra,
    Step.declareAttackers_phase, Step.declareBlockers_phase]
  rfl

/-- CR 508.8 Non-Skip Corollary (empty mana pools). -/
theorem stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana (g : Game)
    (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .declareAttackers)
    (hatk : g.hadAttackersThisCombat = true)
    (hnoExtra : g.pendingExtraSteps.back? = none)
    (hmana : g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := g.recordStepEnded .declareAttackers
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  have heq : g.emptyManaPools = g := emptyManaPools_eq_self_of_empty g false hmana
  have h := stepTurnMachineWith_advanceStep_declareAttackers_noSkip g drain hover
    (by rw [heq]; exact hstep) (by rw [heq]; exact hatk) (by rw [heq]; exact hnoExtra)
  simpa only [heq] using h

/-- CR 508.8 Non-Skip Corollary (declared attackers, even if removed before step end):
If a non-empty `attackersDeclared` event appears in `currentCombatEventSlice`,
`.advanceStep` proceeds to `.beginStepCont .declareBlockers` even if zero
attacking creatures remain on the battlefield. -/
theorem stepTurnMachineWith_advanceStep_declareAttackers_noSkip_of_declared (g : Game)
    (drain : TrampolineDrain)
    (turn : Nat) (p : PlayerId) (decls : Array (EventObject × AttackTarget))
    (cause : EventCause) (b : Option BatchId)
    (hover : g.over = false)
    (hstep : g.step = .declareAttackers)
    (hnoExtra : g.pendingExtraSteps.back? = none)
    (hmana : g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false)
    (hmem : (.rules turn (.combat (.attackersDeclared p decls)) cause b) ∈ g.currentCombatEventSlice)
    (hne : decls.isEmpty = false) :
    let g2 := g.recordStepEnded .declareAttackers
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) :=
  stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana g drain hover hstep
    (hadAttackersThisCombat_of_attackersDeclared_in_slice g turn p decls cause b hmem hne)
    hnoExtra hmana

/-- CR 508.8 / 508.4 Non-Skip Corollary (put onto the battlefield attacking, even
if zero creatures were declared as attackers or none remain on the battlefield):
If a `becameAttacking` event appears in `currentCombatEventSlice`, `.advanceStep`
proceeds to `.beginStepCont .declareBlockers`. -/
theorem stepTurnMachineWith_advanceStep_declareAttackers_noSkip_of_becameAttacking (g : Game)
    (drain : TrampolineDrain)
    (turn : Nat) (eo : EventObject) (tgt : AttackTarget) (cause : EventCause) (b : Option BatchId)
    (hover : g.over = false)
    (hstep : g.step = .declareAttackers)
    (hnoExtra : g.pendingExtraSteps.back? = none)
    (hmana : g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false)
    (hmem : (.rules turn (.combat (.becameAttacking eo tgt)) cause b) ∈ g.currentCombatEventSlice) :
    let g2 := g.recordStepEnded .declareAttackers
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) :=
  stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana g drain hover hstep
    (hadAttackersThisCombat_of_becameAttacking_in_slice g turn eo tgt cause b hmem)
    hnoExtra hmana

theorem stepTurnMachineWith_beginStepCont_declareBlockers_from_declareAttackers (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) (hstep : g.step = .declareAttackers) :
    g.stepTurnMachineWith drain (.beginStepCont .declareBlockers) =
      g.chainTask (.driver (.turnStep (.beginStep .declareBlockers))) := by
  unfold stepTurnMachineWith
  have hne : (Step.declareAttackers == Step.endOfCombat) = false := rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hstep, hne, Bool.false_and]

theorem stepTurnMachineWith_beginStep_declareBlockers (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]
    g.stepTurnMachineWith drain (.beginStep .declareBlockers) =
      if g0.over then g0
      else g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .declareBlockers))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem stepTurnMachineWith_beginStepAfterPhaseBegan_declareBlockers (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) :
    let g1 := g.recordStepBegan .declareBlockers
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .declareBlockers) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .declareBlockers))) := by
  unfold stepTurnMachineWith
  have hne : (Step.declareBlockers == Step.draw) = false := rfl
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]

/-- CR 508.8 / 509.1: When `.declareBlockers` is NOT skipped because creatures
attacked earlier this combat, yet NO attacking creatures remain on the
battlefield, `.beginStepBody .declareBlockers` skips blocker declaration, clears
`blockersQueue`, and chains `.driver (.receivePriority activePlayer)`. -/
theorem stepTurnMachineWith_beginStepBody_declareBlockers_emptyAttackers (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false)
    (hnoAtk : ∀ o ∈ g.battlefield, o.status.attacking = false) :
    let gLog := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareBlockers} —"
    g.stepTurnMachineWith drain (.beginStepBody .declareBlockers) =
      (gLog.change (.blockersQueue #[])).chainTask (.driver (.receivePriority gLog.activePlayer)) := by
  have hlogCore := logMsg_combatCoreFields g s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareBlockers} —"
  have hbf := battlefield_sig_eq_of_same_idx_and_sig
    (congrArg CombatCoreFields.idxSig hlogCore) (congrArg CombatCoreFields.combatSig hlogCore)
  have hemp : ((g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareBlockers} —").battlefield.filter (·.status.attacking)).isEmpty = true := by
    rw [array_filter_isEmpty_eq_true_iff]
    intro o hmem
    cases hatk : o.status.attacking with
    | false => rfl
    | true =>
      rcases (hasLiveAttacker_iff_of_bfSig_eq hbf).mp ⟨o, hmem, hatk⟩ with ⟨o1, hmem1, hatk1⟩
      have hf := hnoAtk o1 hmem1
      rw [hf] at hatk1
      cases hatk1
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hemp]

/-- CR 508.8 / 510.1: Once `.declareBlockers` has occurred, advancing from
`.declareBlockers` (with no pending extra steps) ALWAYS proceeds to
`.beginStepCont .combatDamage` — even if zero attackers remain on the battlefield. -/
theorem stepTurnMachineWith_advanceStep_declareBlockers_to_combatDamage (g : Game)
    (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.emptyManaPools.step = .declareBlockers)
    (hnoExtra : g.emptyManaPools.pendingExtraSteps.back? = none) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .declareBlockers
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .combatDamage))) := by
  have hnextExtra : g.emptyManaPools.nextStepIsExtraCombat = false :=
    nextStepIsExtraCombat_of_declareBlockers g.emptyManaPools hstep
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hstep, Step.declareBlockers_next?,
    hnoExtra, hnextExtra, Step.declareBlockers_phase, Step.combatDamage_phase]
  rfl

/-- CR 508.8 / 510.1: When no battlefield permanent is attacking or blocking,
`creaturesAssigningCombatDamage` is empty for both attackers and blockers. -/
theorem creaturesAssigningCombatDamage_empty_of_no_combatants (g : Game)
    (hnoAtk : ∀ o ∈ g.battlefield, o.status.attacking = false)
    (hnoBlk : ∀ o ∈ g.battlefield, o.status.blocking.isEmpty = true) :
    (g.creaturesAssigningCombatDamage true).isEmpty = true ∧
    (g.creaturesAssigningCombatDamage false).isEmpty = true := by
  have hallTrue : g.battlefield.filter (fun o => g.isCreature o && o.status.attacking) = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    rw [← Array.isEmpty_iff_size_eq_zero, array_filter_isEmpty_eq_true_iff]
    intro o hmem
    simp [hnoAtk o hmem]
  have hallFalse : g.battlefield.filter (fun o => g.isCreature o && !o.status.blocking.isEmpty) = #[] := by
    apply Array.eq_empty_of_size_eq_zero
    rw [← Array.isEmpty_iff_size_eq_zero, array_filter_isEmpty_eq_true_iff]
    intro o hmem
    simp [hnoBlk o hmem]
  constructor
  · unfold creaturesAssigningCombatDamage
    simp only [↓reduceIte, hallTrue]
    split
    · rfl
    · split <;> rfl
  · unfold creaturesAssigningCombatDamage
    simp only [Bool.false_eq_true, ↓reduceIte, hallFalse]
    split
    · rfl
    · split <;> rfl

/-- CR 508.8 / 510.1: When `.combatDamage` is NOT skipped because creatures
attacked earlier this combat, yet no attacking or blocking creatures remain on
the battlefield, `.beginStepBody .combatDamage` skips combat-damage-assignment
prompts and grants priority via `ensureControlOwnerAndDrainIfIdleWith`. -/
theorem stepTurnMachineWith_beginStepBody_combatDamage_emptyCombatants (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false)
    (hnoAtk : ∀ o ∈ g.battlefield, o.status.attacking = false)
    (hnoBlk : ∀ o ∈ g.battlefield, o.status.blocking.isEmpty = true) :
    let gLog := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.combatDamage} —"
    let g1 := gLog.changes #[.pending .none, .pendingBlockerAssignments #[]]
    g.stepTurnMachineWith drain (.beginStepBody .combatDamage) =
      g1.ensureControlOwnerAndDrainIfIdleWith drain g1.activePlayer := by
  let msg := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.combatDamage} —"
  let gLog := g.logMsg msg
  let g1 := gLog.changes #[.pending .none, .pendingBlockerAssignments #[]]
  have hlogCore := logMsg_combatCoreFields g msg
  have hpendCore : ∀ (st : Game),
      combatCoreFields (st.change (.pending .none)) =
        { combatCoreFields st with
          pending := .none
          events := st.events.push (GameEvent.engine st.turnNumber (.pending .none)) } := by
    intro st
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_combatCoreFields]
    have hpe := pushEvent_combatCoreFields st (GameEvent.engine st.turnNumber (.pending .none))
    unfold combatCoreFields at hpe ⊢
    dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA]
    have hix := pushEvent_objIndexSig st (GameEvent.engine st.turnNumber (.pending .none))
    dsimp only [pushEvent] at hix ⊢
    rw [hix]
  have hblkCore : ∀ (st : Game),
      combatCoreFields (st.change (.pendingBlockerAssignments #[])) =
        { combatCoreFields st with
          events := st.events.push (GameEvent.engine st.turnNumber (.pendingBlockerAssignments #[])) } := by
    intro st
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_combatCoreFields]
    dsimp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA]
    exact pushEvent_combatCoreFields st _
  have hidx : objIndexSig g1.stateIndex = objIndexSig g.stateIndex := by
    have h1 : objIndexSig gLog.stateIndex = objIndexSig g.stateIndex :=
      congrArg CombatCoreFields.idxSig hlogCore
    have h2 : objIndexSig (gLog.change (.pending .none)).stateIndex = objIndexSig gLog.stateIndex :=
      congrArg CombatCoreFields.idxSig (hpendCore gLog)
    have h3 : objIndexSig ((gLog.change (.pending .none)).change (.pendingBlockerAssignments #[])).stateIndex =
        objIndexSig (gLog.change (.pending .none)).stateIndex :=
      congrArg CombatCoreFields.idxSig (hblkCore (gLog.change (.pending .none)))
    exact (h3.trans h2).trans h1
  have hsig : g1.objects.map objCombatSig = g.objects.map objCombatSig := by
    have h1 : gLog.objects.map objCombatSig = g.objects.map objCombatSig :=
      congrArg CombatCoreFields.combatSig hlogCore
    have h2 : (gLog.change (.pending .none)).objects.map objCombatSig = gLog.objects.map objCombatSig :=
      congrArg CombatCoreFields.combatSig (hpendCore gLog)
    have h3 : ((gLog.change (.pending .none)).change (.pendingBlockerAssignments #[])).objects.map objCombatSig =
        (gLog.change (.pending .none)).objects.map objCombatSig :=
      congrArg CombatCoreFields.combatSig (hblkCore (gLog.change (.pending .none)))
    exact (h3.trans h2).trans h1
  have hbf := battlefield_sig_eq_of_same_idx_and_sig hidx hsig
  have hnoAtk1 : ∀ o ∈ g1.battlefield, o.status.attacking = false := by
    intro o hmem
    cases hatk : o.status.attacking with
    | false => rfl
    | true =>
      rcases (hasLiveAttacker_iff_of_bfSig_eq hbf).mp ⟨o, hmem, hatk⟩ with ⟨o1, hmem1, hatk1⟩
      have hf := hnoAtk o1 hmem1
      rw [hf] at hatk1
      cases hatk1
  have hnoBlk1 : ∀ o ∈ g1.battlefield, o.status.blocking.isEmpty = true := by
    intro o hmem
    cases hblk : o.status.blocking.isEmpty with
    | true => rfl
    | false =>
      rcases (hasLiveBlocker_iff_of_bfSig_eq hbf).mp ⟨o, hmem, hblk⟩ with ⟨o1, hmem1, hblk1⟩
      have hf := hnoBlk o1 hmem1
      rw [hf] at hblk1
      cases hblk1
  have hemp := creaturesAssigningCombatDamage_empty_of_no_combatants g1 hnoAtk1 hnoBlk1
  unfold stepTurnMachineWith beginCombatDamageAssignmentWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  have hif :
      (if (g1.creaturesAssigningCombatDamage true).isEmpty && (g1.creaturesAssigningCombatDamage false).isEmpty then
        g1.ensureControlOwnerAndDrainIfIdleWith drain g1.activePlayer
      else if g1.needsCombatDamageChoice true then
        (g1.change (.pending (.assignCombatDamage g1.activePlayer true))).logMsg
          s!"{g1.playerName g1.activePlayer} assigns combat damage (CR 510.1c)"
      else
        (g1.withFreshTaskScope fun g =>
          match g.storeCombatAssignments true #[] with
          | .ok g' => (g'.finishAttackerCombatAssignmentWith drain, ())
          | .error e => (g.logMsg s!"Combat damage assignment failed: {e}", ())).1) =
      g1.ensureControlOwnerAndDrainIfIdleWith drain g1.activePlayer := by
    simp only [hemp.1, hemp.2, Bool.and_self, ↓reduceIte]
  exact hif

/-! ## Section 5: Priority Passing & Trampoline Step Integration -/

private theorem change_consecutivePasses_preserves_hadAttackers (g : Game) (n : Nat) :
    CombatSlicePreserved g (g.change (.consecutivePasses n)) ∧
    (g.change (.consecutivePasses n)).hadAttackersThisCombat = g.hadAttackersThisCombat ∧
    (g.change (.consecutivePasses n)).players = g.players ∧
    (g.change (.consecutivePasses n)).stack = g.stack := by
  have hcore : combatCoreFields (g.change (.consecutivePasses n)) =
      { combatCoreFields g with events := g.events.push (GameEvent.engine g.turnNumber (.consecutivePasses n)) } := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_combatCoreFields]
    exact pushEvent_combatCoreFields g _
  have hpres : CombatSlicePreserved g (g.change (.consecutivePasses n)) :=
    combatSlicePreserved_of_same_fields_and_sig _ hcore
      ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩
  have hpl : (g.change (.consecutivePasses n)).players = g.players := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players]; rfl
  have hstk : (g.change (.consecutivePasses n)).stack = g.stack := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    exact applyChange_proj_nas (·.stack) (fun _ _ _ _ _ _ _ _ _ => rfl) _ _ _
  have hhad := hadAttackersThisCombat_eq_of_preserved_and_same_bf hpres
    (congrArg CombatCoreFields.idxSig hcore) (congrArg CombatCoreFields.combatSig hcore)
  exact ⟨hpres, hhad, hpl, hstk⟩

/-- CR 508.8 / 117.4 / 500.2: When all living players pass priority during
`.declareAttackers` with an empty stack, `Game.pass g p` succeeds with
`.ok gFinal.advanceStep`, where `gFinal` preserves `step = .declareAttackers`,
`pendingExtraSteps`, and `hadAttackersThisCombat` identically (so
`gFinal.advanceStep` takes the CR 508.8 skip iff `g.hadAttackersThisCombat = false`). -/
theorem pass_declareAttackers_all_passed_calls_advanceStep (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hstep : g.step = .declareAttackers)
    (hprio : g.priority = p)
    (hstk : g.stack.isEmpty = true)
    (hall : g.consecutivePasses + 1 ≥ g.livingPlayers.size) :
    let gLog := g.logMsg s!"{g.playerName p} passes priority"
    let gInc := gLog.change (.consecutivePasses (gLog.consecutivePasses + 1))
    let gFinal := gInc.change (.consecutivePasses 0)
    g.pass p = Except.ok gFinal.advanceStep ∧
    gFinal.step = .declareAttackers ∧
    gFinal.hadAttackersThisCombat = g.hadAttackersThisCombat ∧
    gFinal.pendingExtraSteps = g.pendingExtraSteps := by
  let msg := s!"{g.playerName p} passes priority"
  let gLog := g.logMsg msg
  let gInc := gLog.change (.consecutivePasses (gLog.consecutivePasses + 1))
  let gFinal := gInc.change (.consecutivePasses 0)
  have hlogCore := logMsg_combatCoreFields g msg
  have hlogPl : gLog.players = g.players := by
    unfold gLog logMsg change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players]; rfl
  have hlogCp : gLog.consecutivePasses = g.consecutivePasses := by
    unfold gLog logMsg change applyEngineEvent; dsimp only [GameEvent.change]
    exact applyChange_proj_nas (·.consecutivePasses) (fun _ _ _ _ _ _ _ _ _ => rfl) _ _ _
  have hlogStk : gLog.stack = g.stack := by
    unfold gLog logMsg change applyEngineEvent; dsimp only [GameEvent.change]
    exact applyChange_proj_nas (·.stack) (fun _ _ _ _ _ _ _ _ _ => rfl) _ _ _
  have hincCp : gInc.consecutivePasses = gLog.consecutivePasses + 1 := by
    unfold gInc change applyEngineEvent; dsimp only [GameEvent.change]
    exact applyChange_proj_nas (·.consecutivePasses) (fun _ _ _ _ _ _ _ _ _ => rfl) _ _ _
  have hinc := change_consecutivePasses_preserves_hadAttackers gLog (gLog.consecutivePasses + 1)
  have hfin := change_consecutivePasses_preserves_hadAttackers gInc 0
  have hliving : gInc.livingPlayers.size = g.livingPlayers.size := by
    unfold livingPlayers
    rw [hinc.2.2.1, hlogPl]
  have hge : gInc.consecutivePasses ≥ gInc.livingPlayers.size := by
    rw [hincCp, hlogCp, hliving]
    exact hall
  have hstkFin : gFinal.stack.isEmpty = true := by
    rw [hfin.2.2.2, hinc.2.2.2, hlogStk]
    exact hstk
  have hpr : g.playersReceivePriority = true := playersReceivePriority_of_declareAttackers g hstep
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hprne : (g.priority != p) = false := by
    rw [hprio]
    cases p with
    | mk idx =>
      change (!(idx == idx)) = false
      simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pass
    simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hpr, Bool.not_true, hprne]
    change (if gInc.consecutivePasses ≥ gInc.livingPlayers.size then
        if !gFinal.stack.isEmpty then _ else pure gFinal.advanceStep
      else _) = Except.ok gFinal.advanceStep
    simp only [hge, ↓reduceIte, hstkFin, Bool.not_true, Bool.false_eq_true]
    rfl
  · exact hfin.1.step_eq.trans (hinc.1.step_eq.trans ((congrArg CombatCoreFields.step hlogCore).trans hstep))
  · exact hfin.2.1.trans (hinc.2.1.trans (logMsg_preserves_hadAttackersThisCombat g msg))
  · exact hfin.1.extraSteps_eq.trans (hinc.1.extraSteps_eq.trans (congrArg CombatCoreFields.pendingExtraSteps hlogCore))

/-! ### Trampoline Step Helpers & CR 508.8 Trampoline Theorems -/

private theorem popEmptyTopContinuationFrames_trampCoreFields (g : Game) :
    trampCoreFields g.popEmptyTopContinuationFrames = trampCoreFields g := by
  unfold popEmptyTopContinuationFrames
  suffices ∀ (k fuel : Nat) (st : Game),
      trampCoreFields (popEmptyTopContinuationFramesAux k st fuel) = trampCoreFields st from this _ _ g
  intro k fuel
  induction fuel with
  | zero => intro st; rfl
  | succ fuel ih =>
    intro st
    unfold popEmptyTopContinuationFramesAux
    split
    · rw [ih]
      unfold change applyEngineEvent
      dsimp only [GameEvent.change]
      rw [applyChange_engine_trampCoreFields]
      dsimp only [applyEngineChange, applyTaskOrBatchChange, applyContinuationChange]
      rfl
    · rfl

private theorem popEmptyTopContinuationFrames_players (g : Game) :
    g.popEmptyTopContinuationFrames.players = g.players := by
  unfold popEmptyTopContinuationFrames
  suffices ∀ (k fuel : Nat) (st : Game),
      (popEmptyTopContinuationFramesAux k st fuel).players = st.players from this _ _ g
  intro k fuel
  induction fuel with
  | zero => intro st; rfl
  | succ fuel ih =>
    intro st
    unfold popEmptyTopContinuationFramesAux
    split
    · rw [ih]
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_engine_players]; rfl
    · rfl

private theorem change_popTask_trampCoreFields (g : Game) :
    trampCoreFields (g.change .popTask) = { trampCoreFields g with tasks := g.tasks.pop } := by
  unfold change applyEngineEvent; dsimp only [GameEvent.change]
  rw [applyChange_engine_trampCoreFields]
  dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange]
  rfl

private theorem change_popTask_players (g : Game) :
    (g.change .popTask).players = g.players := by
  unfold change applyEngineEvent; dsimp only [GameEvent.change]
  rw [applyChange_engine_players]; rfl

private theorem logMsg_players (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  unfold logMsg change applyEngineEvent; dsimp only [GameEvent.change]
  rw [applyChange_engine_players]; rfl

private theorem chainTask_players (g : Game) (frame : TaskFrame) :
    (g.chainTask frame).players = g.players := by
  unfold chainTask
  extract_lets base
  split <;> (unfold change applyEngineEvent; dsimp only [GameEvent.change]; rw [applyChange_engine_players]; rfl)

private theorem chainTask_tasks_at_end (g : Game) (frame : TaskFrame)
    (hbase : g.taskInsertBase = some g.tasks.size) :
    (g.chainTask frame).tasks = g.tasks.push frame := by
  unfold chainTask
  rw [hbase]
  dsimp only
  simp only [Nat.min_self, Nat.lt_irrefl, ↓reduceIte]
  unfold change applyEngineEvent; dsimp only [GameEvent.change]
  have hc := applyChange_engine_trampCoreFields
    (g.pushEvent (GameEvent.engine g.turnNumber (.pushTask frame))) (.pushTask frame) (some g.events.size)
  dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange] at hc
  exact congrArg TrampCoreFields.tasks hc

private theorem chainTask_step (g : Game) (frame : TaskFrame) :
    (g.chainTask frame).step = g.step := by
  unfold chainTask
  extract_lets base
  split
  · unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have hc := applyChange_engine_trampCoreFields
      (g.pushEvent (GameEvent.engine g.turnNumber (.insertTask base frame))) (.insertTask base frame) (some g.events.size)
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange] at hc
    exact congrArg TrampCoreFields.step hc
  · unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have hc := applyChange_engine_trampCoreFields
      (g.pushEvent (GameEvent.engine g.turnNumber (.pushTask frame))) (.pushTask frame) (some g.events.size)
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange] at hc
    exact congrArg TrampCoreFields.step hc

private theorem withFreshTaskScope_unit_eq_of_step {gPop gStep : Game} {f : Game → Game}
    (h : f { gPop with taskInsertBase := some gPop.tasks.size } = gStep) :
    gPop.withFreshTaskScope (fun g => (f g, ())) =
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) }, ()) := by
  unfold withFreshTaskScope
  dsimp only
  rw [h]

private theorem newlyDeparted_empty_of_same_players {gBefore g2 : Game}
    (haligned : PlayerSeatsAligned gBefore.players) (hpl : g2.players = gBefore.players) :
    (g2.players.foldl (fun acc pl =>
      if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
          !acc.contains pl.id then
        acc.push pl.id
      else acc) #[]) = #[] := by
  rw [hpl]
  have hmem : ∀ pl ∈ gBefore.players,
      (pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame)) = false := by
    intro pl hmemPl
    rcases Array.mem_iff_getElem.mp hmemPl with ⟨i, hi, rfl⟩
    have hidIdx : (gBefore.players[i]'hi).id.idx = i := haligned i hi
    have hhp : gBefore.HasPlayer (gBefore.players[i]'hi).id := by
      unfold Game.HasPlayer
      rw [hidIdx]
      exact hi
    have hplEq : gBefore.playerOf (gBefore.players[i]'hi).id hhp = gBefore.players[i]'hi := by
      unfold Game.playerOf
      simp only [hidIdx]
    unfold findPlayer?
    simp only [hhp, ↓reduceDIte, hplEq, Option.any_some]
    cases (gBefore.players[i]'hi).leftTheGame <;> rfl
  rw [← Array.foldl_toList]
  have hfold : ∀ (ls : List Player),
      (∀ pl ∈ ls, (pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame)) = false) →
      ls.foldl (fun acc pl =>
        if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
            !acc.contains pl.id then
          acc.push pl.id
        else acc) #[] = #[] := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons pl rest ih =>
      simp only [List.foldl_cons]
      have h0 := hls pl (List.mem_cons_self ..)
      simp only [h0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => hls q (List.mem_cons_of_mem pl hq))
  exact hfold gBefore.players.toList (fun pl h => hmem pl (Array.mem_toList_iff.mp h))

private theorem clearProposalScopesFuel_noop (g : Game) (fuel : Nat)
    (hno : g.tasks.any TaskFrame.isProposalScope = false) :
    g.clearProposalScopesFuel fuel = g := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold clearProposalScopesFuel
    simp [hno]

/-- CR 508.8 (Trampoline Skip Step): One trampoline step popping
`.driver (.turnStep .advanceStep)` during `.declareAttackers` when
`hadAttackersThisCombat = false` (after `emptyManaPools` and `recordStepEnded`,
with aligned seats and no new player departure) pops `.advanceStep` and schedules
`.driver (.turnStep (.beginStepCont .endOfCombat))` on top of `baseTasks` —
skipping `.declareBlockers` and `.combatDamage`. -/
theorem stepTrampolineOnceWith_advanceStep_declareAttackers_skip
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep .advanceStep)))
    (hstep :
      let gScoped := { g.popEmptyTopContinuationFrames.change .popTask with
        taskInsertBase := some (g.popEmptyTopContinuationFrames.change .popTask).tasks.size }
      gScoped.emptyManaPools.step = .declareAttackers ∧
      gScoped.emptyManaPools.hadAttackersThisCombat = false)
    (hpost :
      let gScoped := { g.popEmptyTopContinuationFrames.change .popTask with
        taskInsertBase := some (g.popEmptyTopContinuationFrames.change .popTask).tasks.size }
      let g2 := gScoped.emptyManaPools.recordStepEnded .declareAttackers
      g2.over = false ∧ g2.tasks = baseTasks ∧ g2.taskInsertBase = some baseTasks.size ∧
      g2.players = g.players) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep .advanceStep)) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_trampCoreFields g
  have hPopTask := change_popTask_trampCoreFields g.popEmptyTopContinuationFrames
  have hPopRes0 : (g.popEmptyTopContinuationFrames.change .popTask).result = g.result :=
    (congrArg TrampCoreFields.result hPopTask).trans (congrArg TrampCoreFields.result hPopCont)
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopRes0]
    exact hover
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopOver0 hstep hpost ⊢
  dsimp only at hstep hpost
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  let g2 : Game := gScoped.emptyManaPools.recordStepEnded .declareAttackers
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.turnStep .advanceStep)) =
      g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
    unfold stepTaskFrameWith
    dsimp only
    rw [stepTurnMachineWith_advanceStep_declareAttackers_skip gScoped drain hPopOver0 hstep.1 hstep.2]
    change (if g2.over then g2 else g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat)))) = _
    have h2over : g2.over = false := hpost.1
    rw [h2over]
    rfl
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hPlFinal : (g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat)))).players = g.players := by
    rw [chainTask_players]
    exact hpost.2.2.2
  have hDep :
      ({ g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            (g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat)))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have hbase2 : g2.taskInsertBase = some g2.tasks.size := by
    rw [hpost.2.1, hpost.2.2.1]
  rw [chainTask_tasks_at_end g2 _ hbase2, hpost.2.1]

/-- CR 508.8 (Trampoline Non-Skip Step): One trampoline step popping
`.driver (.turnStep .advanceStep)` during `.declareAttackers` when
`hadAttackersThisCombat = true` (with no pending extra steps) schedules
`.driver (.turnStep (.beginStepCont .declareBlockers))` on top of `baseTasks`. -/
theorem stepTrampolineOnceWith_advanceStep_declareAttackers_noSkip
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep .advanceStep)))
    (hstep :
      let gScoped := { g.popEmptyTopContinuationFrames.change .popTask with
        taskInsertBase := some (g.popEmptyTopContinuationFrames.change .popTask).tasks.size }
      gScoped.emptyManaPools.step = .declareAttackers ∧
      gScoped.emptyManaPools.hadAttackersThisCombat = true ∧
      gScoped.emptyManaPools.pendingExtraSteps.back? = none)
    (hpost :
      let gScoped := { g.popEmptyTopContinuationFrames.change .popTask with
        taskInsertBase := some (g.popEmptyTopContinuationFrames.change .popTask).tasks.size }
      let g2 := gScoped.emptyManaPools.recordStepEnded .declareAttackers
      g2.over = false ∧ g2.tasks = baseTasks ∧ g2.taskInsertBase = some baseTasks.size ∧
      g2.players = g.players) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep .advanceStep)) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_trampCoreFields g
  have hPopTask := change_popTask_trampCoreFields g.popEmptyTopContinuationFrames
  have hPopRes0 : (g.popEmptyTopContinuationFrames.change .popTask).result = g.result :=
    (congrArg TrampCoreFields.result hPopTask).trans (congrArg TrampCoreFields.result hPopCont)
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopRes0]
    exact hover
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopOver0 hstep hpost ⊢
  dsimp only at hstep hpost
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  let g2 : Game := gScoped.emptyManaPools.recordStepEnded .declareAttackers
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.turnStep .advanceStep)) =
      g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
    unfold stepTaskFrameWith
    dsimp only
    rw [stepTurnMachineWith_advanceStep_declareAttackers_noSkip gScoped drain hPopOver0
      hstep.1 hstep.2.1 hstep.2.2]
    change (if g2.over then g2 else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers)))) = _
    have h2over : g2.over = false := hpost.1
    rw [h2over]
    rfl
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hPlFinal : (g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers)))).players = g.players := by
    rw [chainTask_players]
    exact hpost.2.2.2
  have hDep :
      ({ g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            (g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers)))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have hbase2 : g2.taskInsertBase = some g2.tasks.size := by
    rw [hpost.2.1, hpost.2.2.1]
  rw [chainTask_tasks_at_end g2 _ hbase2, hpost.2.1]

/-- CR 508.8 (Trampoline Skip Stage 2): One trampoline step popping
`.driver (.turnStep (.beginStepCont .endOfCombat))` while `g.step = .declareAttackers`
schedules `.driver (.turnStep (.beginStep .endOfCombat))` on top of `baseTasks`. -/
theorem stepTrampolineOnceWith_beginStepCont_endOfCombat_from_declareAttackers
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstep : g.step = .declareAttackers)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepCont .endOfCombat)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStep .endOfCombat))) ∧
    res.1.step = .declareAttackers := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_trampCoreFields g
  have hPopTask := change_popTask_trampCoreFields g.popEmptyTopContinuationFrames
  have hPopTasks0 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = baseTasks := by
    have h1 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = g.popEmptyTopContinuationFrames.tasks.pop :=
      congrArg TrampCoreFields.tasks hPopTask
    have h2 : g.popEmptyTopContinuationFrames.tasks = g.tasks := congrArg TrampCoreFields.tasks hPopCont
    rw [h1, h2, htasks, Array.pop_push]
  have hPopRes0 : (g.popEmptyTopContinuationFrames.change .popTask).result = g.result :=
    (congrArg TrampCoreFields.result hPopTask).trans (congrArg TrampCoreFields.result hPopCont)
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopRes0]
    exact hover
  have hPopStep0 : (g.popEmptyTopContinuationFrames.change .popTask).step = .declareAttackers := by
    have h1 : (g.popEmptyTopContinuationFrames.change .popTask).step = g.popEmptyTopContinuationFrames.step :=
      congrArg TrampCoreFields.step hPopTask
    have h2 : g.popEmptyTopContinuationFrames.step = g.step :=
      congrArg TrampCoreFields.step hPopCont
    exact (h1.trans h2).trans hstep
  have hPopPl0 : (g.popEmptyTopContinuationFrames.change .popTask).players = g.players := by
    rw [change_popTask_players, popEmptyTopContinuationFrames_players]
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopTasks0 hPopOver0 hPopStep0 hPopPl0 ⊢
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.turnStep (.beginStepCont .endOfCombat))) =
      gScoped.chainTask (.driver (.turnStep (.beginStep .endOfCombat))) := by
    unfold stepTaskFrameWith
    dsimp only
    exact stepTurnMachineWith_beginStepCont_endOfCombat_from_declareAttackers gScoped drain hPopOver0 hPopStep0
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hPlFinal : (gScoped.chainTask (.driver (.turnStep (.beginStep .endOfCombat)))).players = g.players := by
    rw [chainTask_players]; exact hPopPl0
  have hDep :
      ({ gScoped.chainTask (.driver (.turnStep (.beginStep .endOfCombat))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            (gScoped.chainTask (.driver (.turnStep (.beginStep .endOfCombat)))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_, ?_⟩
  · rw [chainTask_tasks_at_end gScoped _ rfl]
    change gPop.tasks.push _ = _
    rw [hPopTasks0]
  · exact (chainTask_step gScoped _).trans hPopStep0

/-- CR 508.8 (Trampoline Skip Stage 3): One trampoline step popping
`.driver (.turnStep (.beginStep .endOfCombat))` (with no `.proposalScope`
frames in `baseTasks`) emits ZERO `phaseBegan` events and schedules
`.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))` on top of `baseTasks`. -/
theorem stepTrampolineOnceWith_beginStep_endOfCombat
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStep .endOfCombat))))
    (hnoScope : baseTasks.any TaskFrame.isProposalScope = false) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))) := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStep .endOfCombat))) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_trampCoreFields g
  have hPopTask := change_popTask_trampCoreFields g.popEmptyTopContinuationFrames
  have hPopTasks0 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = baseTasks := by
    have h1 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = g.popEmptyTopContinuationFrames.tasks.pop :=
      congrArg TrampCoreFields.tasks hPopTask
    have h2 : g.popEmptyTopContinuationFrames.tasks = g.tasks := congrArg TrampCoreFields.tasks hPopCont
    rw [h1, h2, htasks, Array.pop_push]
  have hPopRes0 : (g.popEmptyTopContinuationFrames.change .popTask).result = g.result :=
    (congrArg TrampCoreFields.result hPopTask).trans (congrArg TrampCoreFields.result hPopCont)
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopRes0]
    exact hover
  have hPopPl0 : (g.popEmptyTopContinuationFrames.change .popTask).players = g.players := by
    rw [change_popTask_players, popEmptyTopContinuationFrames_players]
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopTasks0 hPopOver0 hPopPl0 ⊢
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hclr : gScoped.clearProposalScopesFuel gScoped.tasks.size = gScoped :=
    clearProposalScopesFuel_noop gScoped gScoped.tasks.size (by change gPop.tasks.any _ = false; rw [hPopTasks0]; exact hnoScope)
  let g0 : Game := gScoped.changes #[.pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]
  have hch_core : ∀ (st : Game) (ec : EngineChange),
      (ec = .pending .none ∨ ec = .consecutivePasses 0 ∨ ec = .cleanupGivesPriority false ∨ ec = .proposedSpell none) →
      (st.change ec).tasks = st.tasks ∧ (st.change ec).taskInsertBase = st.taskInsertBase ∧
      (st.change ec).result = st.result ∧ (st.change ec).players = st.players := by
    intro st ec hec
    have hc := applyChange_engine_combatCoreFields (st.pushEvent (GameEvent.engine st.turnNumber ec)) ec (some st.events.size)
    have hp := applyChange_engine_players (st.pushEvent (GameEvent.engine st.turnNumber ec)) ec (some st.events.size)
    rcases hec with rfl | rfl | rfl | rfl <;>
      (unfold change applyEngineEvent; dsimp only [GameEvent.change]
       exact ⟨congrArg CombatCoreFields.tasks hc, congrArg CombatCoreFields.taskInsertBase hc,
              congrArg CombatCoreFields.result hc, hp⟩)
  have hg0Fields : g0.tasks = baseTasks ∧ g0.taskInsertBase = some baseTasks.size ∧
      g0.over = false ∧ g0.players = g.players := by
    have h1 := hch_core gScoped (.pending .none) (Or.inl rfl)
    have h2 := hch_core (gScoped.change (.pending .none)) (.consecutivePasses 0) (Or.inr (Or.inl rfl))
    have h3 := hch_core ((gScoped.change (.pending .none)).change (.consecutivePasses 0))
      (.cleanupGivesPriority false) (Or.inr (Or.inr (Or.inl rfl)))
    have h4 := hch_core (((gScoped.change (.pending .none)).change (.consecutivePasses 0)).change (.cleanupGivesPriority false))
      (.proposedSpell none) (Or.inr (Or.inr (Or.inr rfl)))
    have htasks0 : g0.tasks = baseTasks := by
      change ((((gScoped.change (.pending .none)).change (.consecutivePasses 0)).change (.cleanupGivesPriority false)).change (.proposedSpell none)).tasks = baseTasks
      rw [h4.1, h3.1, h2.1, h1.1]; exact hPopTasks0
    have hbase0 : g0.taskInsertBase = some baseTasks.size := by
      change ((((gScoped.change (.pending .none)).change (.consecutivePasses 0)).change (.cleanupGivesPriority false)).change (.proposedSpell none)).taskInsertBase = some baseTasks.size
      rw [h4.2.1, h3.2.1, h2.2.1, h1.2.1]
      change some gPop.tasks.size = some baseTasks.size
      rw [hPopTasks0]
    have hover0 : g0.over = false := by
      unfold Game.over at hPopOver0 ⊢
      change ((((gScoped.change (.pending .none)).change (.consecutivePasses 0)).change (.cleanupGivesPriority false)).change (.proposedSpell none)).result.isSome = false
      rw [h4.2.2.1, h3.2.2.1, h2.2.2.1, h1.2.2.1]
      exact hPopOver0
    have hpl0 : g0.players = g.players := by
      change ((((gScoped.change (.pending .none)).change (.consecutivePasses 0)).change (.cleanupGivesPriority false)).change (.proposedSpell none)).players = g.players
      rw [h4.2.2.2, h3.2.2.2, h2.2.2.2, h1.2.2.2]
      exact hPopPl0
    exact ⟨htasks0, hbase0, hover0, hpl0⟩
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.turnStep (.beginStep .endOfCombat))) =
      g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))) := by
    unfold stepTaskFrameWith
    dsimp only
    rw [stepTurnMachineWith_beginStep_endOfCombat gScoped drain hPopOver0, hclr]
    change (if g0.over then g0 else g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat)))) = _
    simp only [hg0Fields.2.2.1, Bool.false_eq_true, ↓reduceIte]
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hPlFinal : (g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat)))).players = g.players := by
    rw [chainTask_players]; exact hg0Fields.2.2.2
  have hDep :
      ({ g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            (g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat)))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have hbase0 : g0.taskInsertBase = some g0.tasks.size := by
    rw [hg0Fields.1, hg0Fields.2.1]
  rw [chainTask_tasks_at_end g0 _ hbase0, hg0Fields.1]

/-- CR 508.8 (Trampoline Skip Stage 4): One trampoline step popping
`.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))` records
`stepBegan .endOfCombat` and schedules `.driver (.turnStep (.beginStepBody .endOfCombat))`
on top of `baseTasks` without ever entering `.declareBlockers` or `.combatDamage`. -/
theorem stepTrampolineOnceWith_beginStepAfterPhaseBegan_endOfCombat
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))))
    (hpost :
      let gScoped := { g.popEmptyTopContinuationFrames.change .popTask with
        taskInsertBase := some (g.popEmptyTopContinuationFrames.change .popTask).tasks.size }
      let g1 := gScoped.recordStepBegan .endOfCombat
      g1.over = false ∧ g1.tasks = baseTasks ∧ g1.taskInsertBase = some baseTasks.size ∧
      g1.players = g.players) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .endOfCombat))) := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_trampCoreFields g
  have hPopTask := change_popTask_trampCoreFields g.popEmptyTopContinuationFrames
  have hPopRes0 : (g.popEmptyTopContinuationFrames.change .popTask).result = g.result :=
    (congrArg TrampCoreFields.result hPopTask).trans (congrArg TrampCoreFields.result hPopCont)
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopRes0]
    exact hover
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopOver0 hpost ⊢
  dsimp only at hpost
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  let g1 : Game := gScoped.recordStepBegan .endOfCombat
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.turnStep (.beginStepAfterPhaseBegan .endOfCombat))) =
      g1.chainTask (.driver (.turnStep (.beginStepBody .endOfCombat))) := by
    unfold stepTaskFrameWith
    dsimp only
    rw [stepTurnMachineWith_beginStepAfterPhaseBegan_endOfCombat gScoped drain hPopOver0]
    change (if g1.over then g1 else g1.chainTask (.driver (.turnStep (.beginStepBody .endOfCombat)))) = _
    have h1over : g1.over = false := hpost.1
    rw [h1over]
    rfl
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hPlFinal : (g1.chainTask (.driver (.turnStep (.beginStepBody .endOfCombat)))).players = g.players := by
    rw [chainTask_players]
    exact hpost.2.2.2
  have hDep :
      ({ g1.chainTask (.driver (.turnStep (.beginStepBody .endOfCombat))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            (g1.chainTask (.driver (.turnStep (.beginStepBody .endOfCombat)))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have hbase1 : g1.taskInsertBase = some g1.tasks.size := by
    rw [hpost.2.1, hpost.2.2.1]
  rw [chainTask_tasks_at_end g1 _ hbase1, hpost.2.1]

/-- CR 508.8 (Trampoline Skip Stage 5): One trampoline step popping
`.driver (.turnStep (.beginStepBody .endOfCombat))` schedules
`.driver (.receivePriority g.activePlayer)` on top of `baseTasks` without
opening `Pending.declareBlockers` or `Pending.assignCombatDamage`. -/
theorem stepTrampolineOnceWith_beginStepBody_endOfCombat
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .endOfCombat)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.receivePriority g.activePlayer)) := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStepBody .endOfCombat))) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  have hPopCont := popEmptyTopContinuationFrames_trampCoreFields g
  have hPopTask := change_popTask_trampCoreFields g.popEmptyTopContinuationFrames
  have hPopTasks0 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = baseTasks := by
    have h1 : (g.popEmptyTopContinuationFrames.change .popTask).tasks = g.popEmptyTopContinuationFrames.tasks.pop :=
      congrArg TrampCoreFields.tasks hPopTask
    have h2 : g.popEmptyTopContinuationFrames.tasks = g.tasks := congrArg TrampCoreFields.tasks hPopCont
    rw [h1, h2, htasks, Array.pop_push]
  have hPopRes0 : (g.popEmptyTopContinuationFrames.change .popTask).result = g.result :=
    (congrArg TrampCoreFields.result hPopTask).trans (congrArg TrampCoreFields.result hPopCont)
  have hPopOver0 : (g.popEmptyTopContinuationFrames.change .popTask).over = false := by
    unfold Game.over at hover ⊢
    rw [hPopRes0]
    exact hover
  have hPopAp0 : (g.popEmptyTopContinuationFrames.change .popTask).activePlayer = g.activePlayer :=
    (congrArg TrampCoreFields.activePlayer hPopTask).trans (congrArg TrampCoreFields.activePlayer hPopCont)
  have hPopPl0 : (g.popEmptyTopContinuationFrames.change .popTask).players = g.players := by
    rw [change_popTask_players, popEmptyTopContinuationFrames_players]
  generalize hgPop : g.popEmptyTopContinuationFrames.change .popTask = gPop at hPopTasks0 hPopOver0 hPopAp0 hPopPl0 ⊢
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  let msg := s!"— Turn {gScoped.turnNumber}, {gScoped.playerName gScoped.activePlayer}: {Step.endOfCombat} —"
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.turnStep (.beginStepBody .endOfCombat))) =
      (gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer)) := by
    unfold stepTaskFrameWith
    dsimp only
    exact stepTurnMachineWith_beginStepBody_endOfCombat gScoped drain hPopOver0
  have hLogCore := logMsg_combatCoreFields gScoped msg
  have hLogTasks : (gScoped.logMsg msg).tasks = baseTasks :=
    (congrArg CombatCoreFields.tasks hLogCore).trans hPopTasks0
  have hLogBase : (gScoped.logMsg msg).taskInsertBase = some baseTasks.size := by
    have h1 : (gScoped.logMsg msg).taskInsertBase = gScoped.taskInsertBase :=
      congrArg CombatCoreFields.taskInsertBase hLogCore
    rw [h1]
    change some gPop.tasks.size = some baseTasks.size
    rw [hPopTasks0]
  have hLogAp : (gScoped.logMsg msg).activePlayer = g.activePlayer :=
    (congrArg CombatCoreFields.activePlayer hLogCore).trans hPopAp0
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hPlFinal :
      ((gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer))).players =
        g.players := by
    rw [chainTask_players, logMsg_players]
    exact hPopPl0
  have hDep :
      ({ (gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer)) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            ((gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer))).tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  refine ⟨trivial, ?_⟩
  have hbaseL : (gScoped.logMsg msg).taskInsertBase = some (gScoped.logMsg msg).tasks.size := by
    rw [hLogTasks, hLogBase]
  rw [chainTask_tasks_at_end (gScoped.logMsg msg) _ hbaseL, hLogTasks, hLogAp]

end Game
end Mtg.Engine
