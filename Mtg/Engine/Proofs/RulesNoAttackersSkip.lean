import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreActions

/-!
# CR 508.8 Skipping Declare Blockers and Combat Damage Proofs (`Mtg.Engine.Proofs.RulesNoAttackersSkip`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every clause
of **CR 508.8** (6 November 2026 Comprehensive Rules):

> **508.8.** If no creatures are declared as attackers or put onto the
> battlefield attacking, skip the declare blockers and combat damage steps.

The suite is organized across these proof layers:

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
   - `Game.applyCombatEvent_attackersDeclared_sets_attacking`,
     `Game.applyCombatEvent_becameAttacking_sets_attacking`,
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
     `Game.CombatSliceTruePreserved`,
     `Game.CombatSliceTruePreserved.refl`,
     `Game.CombatSliceTruePreserved.trans`,
     `Game.CombatSlicePreserved.toSliceTruePreserved`,
     `Game.CombatSliceTruePreserved.preserves_slice_any_true`,
     `Game.CombatSliceTruePreserved.preserves_hadAttackersThisCombat_true`,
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

4. **Runtime Attacker Declaration, Post-Enlist Continuation &
   Put-Onto-The-Battlefield-Attacking Paths (`Combat.lean`,
   `ResolutionChoices/BoolAndObjects.lean`, `TriggerMatch/Batch.lean`,
   `Movement.lean`, `Tokens.lean`, `ResolutionChoices/Option.lean`,
   CR 508.8 / 508.1 / 508.4 / 702.154a)**:
   - `Game.collectDeclaredAttackers_empty`,
     `Game.collectDeclaredAttackers_decls_size`,
     `Game.applyDeclaredEnlistPairs_preserves_all`,
     `Game.commitDeclaredAttackersWith_empty_ok_preserves_hadAttackersThisCombat`,
     `Game.declareAttackersWith_empty_ok_preserves_hadAttackersThisCombat`,
     `Game.commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat`,
     `Game.declareAttackersWith_nonempty_ok_noEnlist_makes_hadAttackersThisCombat`,
     `Game.answerChooseObjects_enlistCreature_final_ok_makes_hadAttackersThisCombat`,
     `Game.markAttacking_makes_hadAttackersThisCombat`,
     `Game.recordEnteredAttackingIfNeeded_makes_hadAttackersThisCombat`,
     `Game.finishMoveArrivalBecameAttacking_makes_hadAttackersThisCombat`,
     `Game.createOneTokenCommit_attacking_makes_hadAttackersThisCombat`,
     `Game.createOneToken_attacking_makes_hadAttackersThisCombat`,
     `Game.createOneToken_attacking_inBatch_makes_hadAttackersThisCombat`,
     `Game.answerChooseOption_attackTarget_makes_hadAttackersThisCombat`.

5. **Turn-Machine Step Advancement, Full Skip Pipeline & Non-Skip Continuation
   (`Turns.lean`, `Combat.lean`, `CombatAssignment.lean`, CR 508.8 / 509.1 /
   510.1 / 800.4j)**:
   - `Game.stepTurnMachineWith_beginStepBody_declareAttackers_alive`,
     `Game.stepTurnMachineWith_beginStepBody_declareAttackers_departed`,
     `Game.stepTurnMachineWith_beginStepBody_declareAttackers_departed_preserves_hadAttackersThisCombat`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_skip`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_skip_emptyMana`,
     `Game.declareAttackersWith_empty_ok_advanceStep_skips`,
     `Game.stepTurnMachineWith_beginStepCont_endOfCombat_from_declareAttackers`,
     `Game.stepTurnMachineWith_beginStep_endOfCombat`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_endOfCombat`,
     `Game.stepTurnMachineWith_beginStepBody_endOfCombat`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip_of_declared`,
     `Game.stepTurnMachineWith_advanceStep_declareAttackers_noSkip_of_becameAttacking`,
     `Game.commitDeclaredAttackersWith_nonempty_ok_advanceStep_noSkip`,
     `Game.stepTurnMachineWith_beginStepCont_declareBlockers_from_declareAttackers`,
     `Game.stepTurnMachineWith_beginStep_declareBlockers`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_declareBlockers`,
     `Game.stepTurnMachineWith_beginStepBody_declareBlockers_emptyAttackers`,
     `Game.stepTurnMachineWith_advanceStep_declareBlockers_to_combatDamage`,
     `Game.creaturesAssigningCombatDamage_empty_of_no_combatants`,
     `Game.stepTurnMachineWith_beginStepBody_combatDamage_emptyCombatants`.

6. **Priority Passing & Single-Step Trampoline Integration (`PriorityActions.lean`,
   `Trampoline.lean`, CR 508.8 / 117.4 / 500.2)**:
   - `Game.pass_declareAttackers_all_passed_calls_advanceStep`,
     `Game.stepTrampolineOnceWith_advanceStep_declareAttackers_skip`,
     `Game.stepTrampolineOnceWith_advanceStep_declareAttackers_noSkip`,
     `Game.stepTrampolineOnceWith_beginStepCont_endOfCombat_from_declareAttackers`,
     `Game.stepTrampolineOnceWith_beginStep_endOfCombat`,
     `Game.stepTrampolineOnceWith_beginStepAfterPhaseBegan_endOfCombat`,
     `Game.stepTrampolineOnceWith_beginStepBody_endOfCombat`.

7. **Real `trampolineDrain` Preservation & End-to-End Hook-Free `Game.declareAttackers` /
   Post-Enlist Skip & Non-Skip Compositions (`Trampoline.lean`, `Entering.lean`,
   `StateBasedActions.lean`, `Leaving/PlayerLeave.lean`, `Combat.lean`,
   `ResolutionChoices/BoolAndObjects.lean`, CR 508.8 / 702.154a / 704.3 / 603.3b)**:
   - `Game.PriorityCheckCore`,
     `Game.priorityCheckCore`,
     `Game.finishRunUntilIdleOrPromptWith_combatSlicePreserved`,
     `Game.stepTrampolineOnceWith_preserves_combatSlice`,
     `Game.runTrampolineLoopFuelWith_preserves_combatSlice`,
     `Game.runUntilIdleOrPromptFuelWith_preserves_combatSlice`,
     `Game.runUntilIdleOrPromptFuelWith_preserves_sliceTrue`,
     `Game.trampolineDrain_stopped_combatSlicePreserved`,
     `Game.trampolineDrain_receivePriority_clean_combatSlicePreserved`,
     `Game.trampolineDrain_receivePriority_chooseTriggerToStack_combatSlicePreserved`,
     `Game.CleanPostDeclarationDrainState`,
     `Game.trampolineDrain_cleanPostDeclaration_combatSlicePreserved`,
     `Game.declareAttackers_empty_ok_advanceStep_skips`,
     `Game.commitDeclaredAttackersWith_nonempty_ok_trampoline_advanceStep_noSkip`,
     `Game.declareAttackers_nonempty_ok_noEnlist_advanceStep_noSkip`,
     `Game.answerChooseObjects_enlistCreature_final_ok_advanceStep_noSkip`.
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

/-- CR 508.1 / 508.8: `applyCombatEvent (.attackersDeclared p decls)` marks
every live declared attacker `(eo, target) ∈ decls` as attacking on the
battlefield (`status.attacking = true`). -/
theorem applyCombatEvent_attackersDeclared_sets_attacking (g : Game) (p : PlayerId)
    (decls : Array (EventObject × AttackTarget))
    (eo : EventObject) (target : AttackTarget)
    (hmem : (eo, target) ∈ decls) (i : Nat)
    (hfind : eo.id.bind g.findObjectIdx? = some i) :
    let g' := g.applyCombatEvent (.attackersDeclared p decls)
    ∃ (hi' : i < g'.objects.size), (g'.objects[i]'hi').status.attacking = true := by
  let step : Game → (EventObject × AttackTarget) → Game := fun acc pair =>
    match h : pair.1.id.bind acc.findObjectIdx? with
    | some j =>
      have hj : j < acc.objects.size := acc.option_bind_findObjectIdx?_lt pair.1.id j h
      let o := acc.objects[j]
      acc.setObjectAt j { o with status := { o.status with attackingTarget := some pair.2 } } hj rfl rfl
    | none => acc
  have hstep_sz : ∀ (acc : Game) (pair : EventObject × AttackTarget),
      (step acc pair).objects.size = acc.objects.size := by
    intro acc pair; dsimp only [step]; split <;> simp [Game.setObjectAt]
  have hstep_inv : ∀ (acc : Game) (pair : EventObject × AttackTarget),
      objIndexSig (step acc pair).stateIndex = objIndexSig acc.stateIndex ∧
      (∀ (k : Nat) (hk : k < (step acc pair).objects.size),
        ((step acc pair).objects[k]'hk).id = (acc.objects[k]'(hstep_sz acc pair ▸ hk)).id) ∧
      (∀ (k : Nat) (hk : k < acc.objects.size) (hk' : k < (step acc pair).objects.size),
        (acc.objects[k]'hk).status.attacking = true →
        ((step acc pair).objects[k]'hk').status.attacking = true) := by
    intro acc pair
    have h1 : objIndexSig (step acc pair).stateIndex = objIndexSig acc.stateIndex := by
      dsimp only [step]; split <;> rfl
    have hstep_none : ∀ (h : pair.1.id.bind acc.findObjectIdx? = none), step acc pair = acc := by
      intro h; dsimp only [step]; split
      · rename_i j h'; rw [h] at h'; cases h'
      · rfl
    have hstep_some : ∀ (j : Nat) (h : pair.1.id.bind acc.findObjectIdx? = some j),
        step acc pair = acc.setObjectAt j
          { acc.objects[j]'(acc.option_bind_findObjectIdx?_lt pair.1.id j h) with
            status := { (acc.objects[j]'(acc.option_bind_findObjectIdx?_lt pair.1.id j h)).status with attackingTarget := some pair.2 } }
          (acc.option_bind_findObjectIdx?_lt pair.1.id j h) rfl rfl := by
      intro j h; dsimp only [step]; split
      · rename_i j' h'; rw [h] at h'; cases h'; rfl
      · rename_i h'; rw [h] at h'; cases h'
    have h2 : ∀ (k : Nat) (hk : k < (step acc pair).objects.size),
        ((step acc pair).objects[k]'hk).id = (acc.objects[k]'(hstep_sz acc pair ▸ hk)).id := by
      intro k hk
      cases hfj : pair.1.id.bind acc.findObjectIdx? with
      | none => simp only [hstep_none hfj]
      | some j =>
        simp only [hstep_some j hfj, Game.setObjectAt, Array.getElem_set]
        split
        · rename_i heq; subst heq; rfl
        · rfl
    have h3 : ∀ (k : Nat) (hk : k < acc.objects.size) (hk' : k < (step acc pair).objects.size),
        (acc.objects[k]'hk).status.attacking = true →
        ((step acc pair).objects[k]'hk').status.attacking = true := by
      intro k hk hk' hatk
      cases hfj : pair.1.id.bind acc.findObjectIdx? with
      | none => simp only [hstep_none hfj]; exact hatk
      | some j =>
        simp only [hstep_some j hfj, Game.setObjectAt, Array.getElem_set]
        split
        · rfl
        · exact hatk
    exact ⟨h1, h2, h3⟩
  have hstep_find : ∀ (acc : Game) (pair : EventObject × AttackTarget) (id : ObjectId),
      (step acc pair).findObjectIdx? id = acc.findObjectIdx? id := by
    intro acc pair id
    have hinv := hstep_inv acc pair
    exact findObjectIdx?_eq_of_same_objIdx_and_ids
      (congrArg Prod.fst hinv.1) (congrArg (fun x => x.2.1) hinv.1)
      (congrArg (fun x => x.2.2.1) hinv.1) (hstep_sz acc pair) hinv.2.1 id
  have hfold_pres : ∀ (ls : List (EventObject × AttackTarget)) (acc : Game) (k : Nat)
      (hk : k < acc.objects.size),
      (acc.objects[k]'hk).status.attacking = true →
      ∃ (hk' : k < (ls.foldl step acc).objects.size),
        ((ls.foldl step acc).objects[k]'hk').status.attacking = true := by
    intro ls
    induction ls with
    | nil => intro acc k hk hatk; exact ⟨hk, hatk⟩
    | cons x rest ih =>
      intro acc k hk hatk
      simp only [List.foldl_cons]
      have hinv := hstep_inv acc x
      have hk1 : k < (step acc x).objects.size := by rw [hstep_sz acc x]; exact hk
      exact ih (step acc x) k hk1 (hinv.2.2 k hk hk1 hatk)
  have hfold_mem : ∀ (ls : List (EventObject × AttackTarget)) (acc : Game),
      (eo, target) ∈ ls →
      eo.id.bind acc.findObjectIdx? = some i →
      ∃ (hi' : i < (ls.foldl step acc).objects.size),
        ((ls.foldl step acc).objects[i]'hi').status.attacking = true := by
    intro ls
    induction ls with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro acc hmemL hfindA
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hmemL with rfl | hrest
      · have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt eo.id i hfindA
        have hstepEq : step acc (eo, target) =
            acc.setObjectAt i { acc.objects[i] with status := { (acc.objects[i]).status with attackingTarget := some target } } hi rfl rfl := by
          dsimp only [step]
          split
          · rename_i j hfj
            rw [hfindA] at hfj
            cases hfj
            rfl
          · rename_i hnone
            rw [hfindA] at hnone
            cases hnone
        have hi1 : i < (step acc (eo, target)).objects.size := by
          rw [hstepEq]; simp [Game.setObjectAt, hi]
        have hatk1 : ((step acc (eo, target)).objects[i]'hi1).status.attacking = true := by
          simp only [hstepEq, Game.setObjectAt, Array.getElem_set_self, Status.attacking, Option.isSome_some]
        exact hfold_pres rest (step acc (eo, target)) i hi1 hatk1
      · have hfind1 : eo.id.bind (step acc x).findObjectIdx? = some i := by
          cases heoid : eo.id with
          | none => rw [heoid] at hfindA; cases hfindA
          | some oid =>
            rw [heoid] at hfindA
            simp only [Option.bind_some] at hfindA ⊢
            rw [hstep_find acc x oid, hfindA]
        exact ih (step acc x) hrest hfind1
  unfold applyCombatEvent
  dsimp only
  rw [← Array.foldl_toList]
  exact hfold_mem decls.toList g (Array.mem_toList_iff.mpr hmem) hfind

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

/-- CR 508.8: Event-journal invariant for a hypothetical empty
`attackersDeclared _ #[]` event: recording it satisfies `CombatSlicePreserved`
and leaves `hadAttackersThisCombat = false` unchanged. (The real empty-declaration
runtime path in `commitDeclaredAttackersWith`, which emits no `attackersDeclared`
event and logs `"does not attack"`, is proved in
`commitDeclaredAttackersWith_empty_ok_preserves_hadAttackersThisCombat`.) -/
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

/-! ## Section 4: Runtime Attacker Declaration & Put-Onto-The-Battlefield-Attacking Paths (`Combat.lean`, `TriggerMatch/Batch.lean`, `Movement.lean`, `Tokens.lean`, `ResolutionChoices/Option.lean`) -/

private abbrev BatchMeta := Array ObjectId × Array StackEntry

private def batchMeta (g : Game) : BatchMeta := (g.queuedLinkedExile, g.stack)

private theorem applyChange_rules_batchMeta (g : Game) (r : RulesEvent) (evIdx? : Option Nat) :
    batchMeta (g.applyChange (.rules r) evIdx?) = batchMeta (g.applyRulesEvent r evIdx?) :=
  applyChange_proj_nas batchMeta (fun _ _ _ _ _ _ _ _ _ => rfl) g (.rules r) evIdx?

private theorem applyChange_engine_batchMeta (g : Game) (e : EngineChange) (evIdx? : Option Nat) :
    batchMeta (g.applyChange (.engine e) evIdx?) = batchMeta (g.applyEngineChange e evIdx?) :=
  applyChange_proj_nas batchMeta (fun _ _ _ _ _ _ _ _ _ => rfl) g (.engine e) evIdx?

private theorem closeBatch_batchMeta (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (batchEvents : Array GameEvent) :
    batchMeta (g.closeBatch pre batchId batchEvents) = batchMeta g := by
  have hfold : ∀ {α : Type} (xs : Array α) (init : Game) (f : Game → α → Game),
      (∀ acc x, batchMeta (f acc x) = batchMeta acc) → batchMeta (xs.foldl f init) = batchMeta init := by
    intro α xs init f hf
    rw [← Array.foldl_toList]
    generalize xs.toList = ls
    induction ls generalizing init with
    | nil => rfl
    | cons x rest ih => simp only [List.foldl_cons]; exact (ih (f init x)).trans (hf init x)
  have h1 : ∀ acc pl, batchMeta (closeBatchPlayerDesignations batchId acc pl) = batchMeta acc := by
    intro acc pl
    have hdesig : ∀ (st : Game) (p : PlayerId) (d : PlayerDesignation),
        batchMeta (pushInBatch batchId st
          (GameEvent.gainedDesignation st.turnNumber p d (cause := some (.gameRule .staticAbility)))) = batchMeta st := by
      intro st p d
      unfold pushInBatch
      dsimp only [GameEvent.gainedDesignation, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_batchMeta]
      dsimp only [applyRulesEvent, applyPlayerEvent, applyPlayerStatusEvent,
        applyPlayerRingMonarchDesignationEvent]
      split <;> rfl
    have hlog : ∀ (st : Game) (msg : String),
        batchMeta (pushInBatch batchId st (GameEvent.engine st.turnNumber (.logMsg msg))) = batchMeta st := by
      intro st msg
      unfold pushInBatch; dsimp only [GameEvent.change]
      rw [applyChange_engine_batchMeta]
      dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]; rfl
    unfold closeBatchPlayerDesignations
    dsimp only
    split
    · split
      · rw [hlog, hdesig, hlog, hdesig]
      · rw [hlog, hdesig]
    · split
      · rw [hlog, hdesig]
      · rfl
  have h2 : ∀ acc pl, batchMeta (closeBatchRingBearer batchId acc pl) = batchMeta acc := by
    intro acc pl
    unfold closeBatchRingBearer
    have hstep : ∀ st snap, batchMeta (pushInBatch batchId st
        (GameEvent.designation st.turnNumber snap .ringBearer false (cause := .gameRule .staticAbility))) = batchMeta st := by
      intro st snap
      unfold pushInBatch; dsimp only [GameEvent.designation, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_batchMeta]
      dsimp only [applyRulesEvent, applyPermanentEvent, applyPermanentDesignationEvent]
      split
      · cases snap.controller.orElse _ <;> rfl
      · cases snap.id <;> rfl
    cases pl.ringBearerId with
    | none => rfl
    | some rid =>
      dsimp only
      cases acc.findObject? rid with
      | none => exact hstep _ _
      | some o =>
        dsimp only; split
        · rfl
        · exact hstep _ _
  have h3 : ∀ acc o, batchMeta (closeBatchNonCreatureCombat pre batchId acc o) = batchMeta acc := by
    intro acc o
    unfold closeBatchNonCreatureCombat
    split
    · unfold pushInBatch; dsimp only [GameEvent.removedFromCombat, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_batchMeta]
      dsimp only [applyRulesEvent, applyCombatEvent]
      split <;> rfl
    · rfl
  have h4 : ∀ acc d, batchMeta (closeBatchConsumeDelayed batchId acc d) = batchMeta acc := by
    intro acc ⟨ctrl, k, c⟩
    unfold closeBatchConsumeDelayed
    dsimp only
    cases acc.delayedTriggers.find? (fun dt => dt.controller == ctrl && dt.kind == k && dt.cause == c) with
    | none => rfl
    | some dt =>
      dsimp only
      unfold pushInBatch; dsimp only [GameEvent.delayedTriggerConsumed, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_batchMeta]
      dsimp only [applyRulesEvent, applyDelayedTriggerEvent]
      split <;> rfl
  have h5 : ∀ preWt st wt, batchMeta (closeBatchEnqueueStep batchId preWt st wt).1 = batchMeta st.1 := by
    intro preWt st wt
    unfold closeBatchEnqueueStep
    dsimp only
    split
    · split
      · rfl
      · unfold pushInBatch; dsimp only [GameEvent.change]
        rw [applyChange_engine_batchMeta]
        dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
        rfl
    · unfold recordTriggeredWithOrigin; dsimp only [GameEvent.triggered, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_batchMeta]
      dsimp only [applyRulesEvent, applyTriggerQueueEvent]
      rfl
  unfold closeBatch
  split
  · rfl
  · dsimp only
    have hg1 := hfold g.players g (closeBatchPlayerDesignations batchId) h1
    let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
    have hg2 := hfold g1.players g1 (closeBatchRingBearer batchId) h2
    let g2 := g1.players.foldl (closeBatchRingBearer batchId) g1
    have hg3 := hfold g2.battlefield g2 (closeBatchNonCreatureCombat pre batchId) h3
    let g3 := g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2
    have h13 : batchMeta g3 = batchMeta g := (hg3.trans hg2).trans hg1
    generalize hwts : ((matchTriggers pre g3 batchEvents).filter (fun wt => g3.stillInGame wt.controller)) = wts
    cases hwtsEmp : wts.isEmpty with
    | true => simp only [↓reduceIte]; exact h13
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let firedDelayed := wts.filterMap
        (fun wt => match wt.delayedTrigger with | some (k, c) => if k.isOneShot then some (wt.controller, k, c) else none | none => none)
      have hg4 := hfold firedDelayed g3 (closeBatchConsumeDelayed batchId) h4
      let g4 := firedDelayed.foldl (closeBatchConsumeDelayed batchId) g3
      have hg5 : ∀ (ls : List WaitingTrigger)
          (st : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
          batchMeta (ls.foldl (closeBatchEnqueueStep batchId g4.waitingTriggers) st).1 = batchMeta st.1 := by
        intro ls
        induction ls with
        | nil => intro st; rfl
        | cons wt rest ih =>
          intro st; simp only [List.foldl_cons]
          exact (ih _).trans (h5 g4.waitingTriggers st wt)
      have h5' : batchMeta (wts.foldl (closeBatchEnqueueStep batchId g4.waitingTriggers) (g4, #[], #[])).1 = batchMeta g4 := by
        rw [← Array.foldl_toList]; exact hg5 wts.toList (g4, #[], #[])
      have henq : ∀ st ts, batchMeta (st.enqueueWaitingTriggers ts) = batchMeta st := by
        intro st ts; unfold enqueueWaitingTriggers; dsimp only
        split
        · rfl
        · dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
          split <;> rfl
      split
      · exact h5'.trans (hg4.trans h13)
      · exact ((henq _ _).trans h5').trans (hg4.trans h13)

private theorem flushPendingPfeCheck_batchMeta (g : Game) (keepStillPlayable : Bool) :
    batchMeta (g.flushPendingPfeCheck keepStillPlayable) = batchMeta g := by
  have hstep : ∀ st oid, batchMeta (flushPfeStep keepStillPlayable st oid).1 = batchMeta st.1 := by
    intro st oid
    unfold flushPfeStep; dsimp only
    cases st.1.findObject? oid with
    | none => rfl
    | some o =>
      dsimp only; split
      · split
        · unfold recordEngineInline; dsimp only [GameEvent.change]
          rw [applyChange_engine_batchMeta]
          dsimp only [applyEngineChange, applyQueueLogPfeChange, applyPfeChange]
          rfl
        · split <;> rfl
      · rfl
  have hfold : ∀ (ls : List ObjectId) (st : Game × Array ObjectId),
      batchMeta (ls.foldl (flushPfeStep keepStillPlayable) st).1 = batchMeta st.1 := by
    intro ls
    induction ls with
    | nil => intro st; rfl
    | cons oid rest ih =>
      intro st; simp only [List.foldl_cons]
      exact (ih _).trans (hstep st oid)
  unfold flushPendingPfeCheck
  split
  · rfl
  · dsimp only
    have hf : batchMeta (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).1 = batchMeta g := by
      rw [← Array.foldl_toList]; exact hfold g.pendingPfeCheck.toList (g, #[])
    split
    · exact hf
    · unfold recordEngineInline; dsimp only [GameEvent.change]
      rw [applyChange_engine_batchMeta]
      dsimp only [applyEngineChange, applyQueueLogPfeChange, applyPfeChange]
      split <;> exact hf

private theorem finishOpenBatchSync_batchMeta (g : Game) (batchId : BatchId)
    (startIdx : Nat) (suppressInteractive : Bool := false) :
    batchMeta (g.finishOpenBatchSync batchId startIdx suppressInteractive) = batchMeta g := by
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
  have hg3 : batchMeta g3 = batchMeta g := by
    by_cases hcond : (suppressInteractive || g2.over || g2.suppressInteractiveReplay || batchEvents.isEmpty) = true
    · simp only [g3, hcond, ↓reduceIte]; rfl
    · simp only [g3, hcond, Bool.false_eq_true, ↓reduceIte]
      exact closeBatch_batchMeta g2 _ batchId batchEvents
  change batchMeta
    (if suppressInteractive || g3.suppressInteractiveReplay then g3
     else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)) = batchMeta g
  by_cases hsup : (suppressInteractive || g3.suppressInteractiveReplay) = true
  · simp only [hsup, ↓reduceIte]; exact hg3
  · simp only [hsup, Bool.false_eq_true, ↓reduceIte]
    exact (flushPendingPfeCheck_batchMeta g3 g3.hasPendingPfeWork).trans hg3

private theorem change_clean_engine_preserves (g : Game) (ec : EngineChange)
    (hnonMat : (match ec with | .materializeObject .. => false | _ => true) = true)
    (hstep : (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)).step = g.step)
    (hturn : (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)).turnNumber = g.turnNumber)
    (hres : (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)).result = g.result)
    (hextra : (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)).pendingExtraSteps = g.pendingExtraSteps)
    (hevs : (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)).events = g.events.push (GameEvent.engine g.turnNumber ec))
    (hidx : objIndexSig (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)).stateIndex = objIndexSig g.stateIndex)
    (hsig : (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)).objects.map objCombatSig = g.objects.map objCombatSig)
    (hbm : batchMeta (g.pushEvent (GameEvent.engine g.turnNumber ec) |>.applyEngineChange ec (some g.events.size)) = batchMeta g) :
    CombatSlicePreserved g (g.change ec) ∧ batchMeta (g.change ec) = batchMeta g := by
  let ev := GameEvent.engine g.turnNumber ec
  have hchgEq : g.change ec = (g.pushEvent ev).applyChange (.engine ec) (some g.events.size) := by
    unfold change applyEngineEvent
    cases ec <;> first | rfl | cases hnonMat
  rw [hchgEq]
  have hcore := applyChange_engine_combatCoreFields (g.pushEvent ev) ec (some g.events.size)
  have hbf := battlefield_sig_eq_of_same_idx_and_sig
    ((congrArg CombatCoreFields.idxSig hcore).trans hidx)
    ((congrArg CombatCoreFields.combatSig hcore).trans hsig)
  refine ⟨?_, ?_⟩
  · exact combatSlicePreserved_of_pushEvent_and_sameCore ev
      ((congrArg CombatCoreFields.step hcore).trans hstep)
      ((congrArg CombatCoreFields.turnNumber hcore).trans hturn)
      ((congrArg CombatCoreFields.result hcore).trans hres)
      ((congrArg CombatCoreFields.pendingExtraSteps hcore).trans hextra)
      ((congrArg CombatCoreFields.events hcore).trans hevs)
      ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine .., rfl⟩
      (fun hall o hmem => by
        cases hatk : o.status.attacking with
        | false => rfl
        | true =>
          rcases (hasLiveAttacker_iff_of_bfSig_eq hbf).mp ⟨o, hmem, hatk⟩ with ⟨o1, hmem1, hatk1⟩
          rw [hall o1 hmem1] at hatk1; cases hatk1)
  · exact (applyChange_engine_batchMeta (g.pushEvent ev) ec (some g.events.size)).trans hbm

private theorem change_pending_preserves (g : Game) (pend : Pending) :
    CombatSlicePreserved g (g.change (.pending pend)) ∧ batchMeta (g.change (.pending pend)) = batchMeta g :=
  change_clean_engine_preserves g (.pending pend) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl

private theorem change_insertTask_preserves (g : Game) (idx : Nat) (fr : TaskFrame) :
    CombatSlicePreserved g (g.change (.insertTask idx fr)) ∧ batchMeta (g.change (.insertTask idx fr)) = batchMeta g :=
  change_clean_engine_preserves g (.insertTask idx fr) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl

private theorem change_pushTask_preserves (g : Game) (fr : TaskFrame) :
    CombatSlicePreserved g (g.change (.pushTask fr)) ∧ batchMeta (g.change (.pushTask fr)) = batchMeta g :=
  change_clean_engine_preserves g (.pushTask fr) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl

private theorem change_pauseBatch_preserves (g : Game) (bid : BatchId) (c : Option EventCause)
    (sIdx? : Option Nat) (snap? : Option OpenBatchSnapshot) :
    CombatSlicePreserved g (g.change (.pauseBatch bid c sIdx? snap?)) ∧
    batchMeta (g.change (.pauseBatch bid c sIdx? snap?)) = batchMeta g :=
  change_clean_engine_preserves g (.pauseBatch bid c sIdx? snap?) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl

private theorem change_setPausedBatchCause_preserves (g : Game) (c : Option EventCause) :
    CombatSlicePreserved g (g.change (.setPausedBatchCause c)) ∧
    batchMeta (g.change (.setPausedBatchCause c)) = batchMeta g := by
  apply change_clean_engine_preserves g (.setPausedBatchCause c) rfl
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange, pushEvent]; cases g.currentBatch <;> rfl
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange, pushEvent]; cases g.currentBatch <;> rfl
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange, pushEvent]; cases g.currentBatch <;> rfl
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange, pushEvent]; cases g.currentBatch <;> rfl
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange, pushEvent]; cases g.currentBatch <;> rfl
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange]
    have hcb : (g.pushEvent (GameEvent.engine g.turnNumber (.setPausedBatchCause c))).currentBatch = g.currentBatch := rfl
    rw [hcb]; cases g.currentBatch <;> exact pushEvent_objIndexSig g _
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange, pushEvent]; cases g.currentBatch <;> rfl
  · dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange, pushEvent]; cases g.currentBatch <;> rfl

private theorem logMsg_preserves_all (g : Game) (msg : String) :
    CombatSlicePreserved g (g.logMsg msg) ∧ batchMeta (g.logMsg msg) = batchMeta g :=
  change_clean_engine_preserves g (.logMsg msg) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl

private theorem chainTask_preserves_all (g : Game) (fr : TaskFrame) :
    CombatSlicePreserved g (g.chainTask fr) ∧ batchMeta (g.chainTask fr) = batchMeta g := by
  unfold chainTask
  dsimp only
  have hif : ∀ (base : Nat),
      CombatSlicePreserved g (if base < g.tasks.size then g.change (.insertTask base fr) else g.change (.pushTask fr)) ∧
      batchMeta (if base < g.tasks.size then g.change (.insertTask base fr) else g.change (.pushTask fr)) = batchMeta g := by
    intro base
    split
    · exact change_insertTask_preserves g base fr
    · exact change_pushTask_preserves g fr
  exact hif _

private theorem pauseBatchWithSnapshot_preserves_all (g : Game) (bid : BatchId)
    (c : Option EventCause) (snap : OpenBatchSnapshot) :
    CombatSlicePreserved g (g.pauseBatchWithSnapshot bid c snap) ∧
    batchMeta (g.pauseBatchWithSnapshot bid c snap) = batchMeta g := by
  unfold pauseBatchWithSnapshot
  cases snap.startIdx? with
  | none => exact change_pauseBatch_preserves g bid c none (some snap)
  | some sIdx =>
    have h := change_pauseBatch_preserves { g with openBatch := snap } bid c (some sIdx) none
    exact ⟨combatSlicePreserved_congr h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h.2⟩

private theorem ensureControlOwner_preserves_all (g : Game) (p : PlayerId) :
    CombatSlicePreserved g (g.ensureControlOwner p) ∧ batchMeta (g.ensureControlOwner p) = batchMeta g := by
  unfold ensureControlOwner
  split
  · exact ⟨CombatSlicePreserved.refl g, rfl⟩
  · unfold insertBottomDriver
    have h := change_insertTask_preserves g 0 (.driver (.receivePriority (g.priorityInstead p)))
    cases g.taskInsertBase with
    | none => exact h
    | some _ =>
      exact ⟨combatSlicePreserved_congr h.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, h.2⟩

private def withBatchOpenState (g : Game) (cause : Option EventCause)
    (suppressInteractive : Bool := false) : Game :=
  match g.currentBatch with
  | some (bid, pc) =>
    { g with
      currentBatch := some (bid, pc.orElse (fun _ => cause))
      openBatchSuppressInteractive := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
  | none =>
    { g with
      currentBatch := some (⟨g.nextBatchId⟩, cause)
      openBatch := g.captureOpenBatchSnapshot
      openBatchSuppressInteractive := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }

private theorem withBatchOpenState_preserves (g : Game) (cause : Option EventCause)
    (suppressInteractive : Bool := false) :
    CombatSlicePreserved g (withBatchOpenState g cause suppressInteractive) ∧
    batchMeta (withBatchOpenState g cause suppressInteractive) = batchMeta g := by
  unfold withBatchOpenState
  cases g.currentBatch with
  | some _ =>
    exact ⟨combatSlicePreserved_congr (CombatSlicePreserved.refl g)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | none =>
    exact ⟨combatSlicePreserved_congr (CombatSlicePreserved.refl g)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem withBatchCoreReturn_snd {α : Type} (g : Game) (cause : Option EventCause)
    (f : Game → Game × α) (suppressInteractive : Bool := false) :
    (g.withBatchCoreReturn cause f suppressInteractive).2 =
      (f (withBatchOpenState g cause suppressInteractive)).2 := by
  unfold withBatchCoreReturn withBatchOpenState
  cases g.currentBatch with
  | some _ => rfl
  | none =>
    dsimp only
    have hif : ∀ (keep : Bool) (gA gB : Game) (r : α), (if keep then (gA, r) else (gB, r)).2 = r := by
      intro keep gA gB r; cases keep <;> rfl
    exact hif _ _ _ _

private theorem withBatchCoreReturn_post_preserves {α : Type} (g : Game) (cause : Option EventCause)
    (f : Game → Game × α) (suppressInteractive : Bool := false) :
    let gB := (f (withBatchOpenState g cause suppressInteractive)).1
    let gOut := (g.withBatchCoreReturn cause f suppressInteractive).1
    CombatSlicePreserved gB gOut ∧ batchMeta gOut = batchMeta gB := by
  unfold withBatchCoreReturn withBatchOpenState
  cases g.currentBatch with
  | some pair =>
    dsimp only
    generalize hres : f { g with
        currentBatch := some (pair.1, pair.2.orElse (fun _ => cause))
        openBatchSuppressInteractive := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } = res
    cases res.1.currentBatch with
    | none =>
      exact ⟨combatSlicePreserved_congr (CombatSlicePreserved.refl res.1)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    | some _ =>
      dsimp only
      have hpost : ∀ (tc? : Option EventCause) (rep? : Option (BatchId × Option EventCause)),
          let g2Core := match rep? with
            | some (pBid, pCause?) =>
              if pBid == pair.1 && pCause? != tc? then res.1.change (.setPausedBatchCause tc?)
              else { res.1 with currentBatch := some (pair.1, tc?) }
            | none => { res.1 with currentBatch := some (pair.1, tc?) }
          CombatSlicePreserved res.1 { g2Core with openBatchSuppressInteractive := g.openBatchSuppressInteractive } ∧
          batchMeta { g2Core with openBatchSuppressInteractive := g.openBatchSuppressInteractive } = batchMeta res.1 := by
        intro tc? rep?
        cases rep? with
        | none =>
          exact ⟨combatSlicePreserved_congr (CombatSlicePreserved.refl res.1)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        | some rp =>
          dsimp only
          by_cases hbc : (rp.1 == pair.1 && rp.2 != tc?) = true
          · simp only [hbc, ↓reduceIte]
            have hc := change_setPausedBatchCause_preserves res.1 tc?
            exact ⟨combatSlicePreserved_congr hc.1
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hc.2⟩
          · simp only [hbc, Bool.false_eq_true, ↓reduceIte]
            exact ⟨combatSlicePreserved_congr (CombatSlicePreserved.refl res.1)
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
      exact hpost _ _
  | none =>
    dsimp only
    generalize hres : f { g with
        currentBatch := some (⟨g.nextBatchId⟩, cause)
        openBatch := g.captureOpenBatchSnapshot
        openBatchSuppressInteractive := suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } = res
    have hnone : ∀ (keep sup : Bool) (c? : Option EventCause) (r : α),
        let gOut := (if keep then
            ((res.1.pauseBatchWithSnapshot ⟨g.nextBatchId⟩ c? g.captureOpenBatchSnapshot).chainWork (.closeBatch ⟨g.nextBatchId⟩ g.events.size), r)
          else
            (res.1.finishOpenBatchSync ⟨g.nextBatchId⟩ g.events.size (suppressInteractive := sup), r)).1
        CombatSlicePreserved res.1 gOut ∧ batchMeta gOut = batchMeta res.1 := by
      intro keep sup c? r
      cases keep with
      | true =>
        dsimp only
        have hp := pauseBatchWithSnapshot_preserves_all res.1 ⟨g.nextBatchId⟩ c? g.captureOpenBatchSnapshot
        have hc := chainTask_preserves_all
          (res.1.pauseBatchWithSnapshot ⟨g.nextBatchId⟩ c? g.captureOpenBatchSnapshot)
          (.work (.closeBatch ⟨g.nextBatchId⟩ g.events.size))
        exact ⟨hp.1.trans hc.1, hc.2.trans hp.2⟩
      | false =>
        dsimp only
        exact ⟨finishOpenBatchSync_combatSlicePreserved res.1 ⟨g.nextBatchId⟩ g.events.size sup,
               finishOpenBatchSync_batchMeta res.1 ⟨g.nextBatchId⟩ g.events.size sup⟩
    exact hnone _ _ _ _

private theorem withBatchCoreReturn_preserves_all {α : Type} (g : Game) (cause : Option EventCause)
    (f : Game → Game × α) (suppressInteractive : Bool := false)
    (hf : ∀ g0, CombatSlicePreserved g0 (f g0).1 ∧ batchMeta (f g0).1 = batchMeta g0) :
    CombatSlicePreserved g (g.withBatchCoreReturn cause f suppressInteractive).1 ∧
    batchMeta (g.withBatchCoreReturn cause f suppressInteractive).1 = batchMeta g := by
  have hopen := withBatchOpenState_preserves g cause suppressInteractive
  have hf0 := hf (withBatchOpenState g cause suppressInteractive)
  have hpost := withBatchCoreReturn_post_preserves g cause f suppressInteractive
  exact ⟨(hopen.1.trans hf0.1).trans hpost.1, (hpost.2.trans hf0.2).trans hopen.2⟩

private theorem record_clean_rules_preserves (g : Game) (r : RulesEvent) (cause : EventCause)
    (hnonZone : match r with | .zone _ | .stackObject _ => false | _ => true)
    (happly : ∀ (st : Game) (evIdx? : Option Nat),
      combatCoreFields (st.applyRulesEvent r evIdx?) = combatCoreFields st ∧
      batchMeta (st.applyRulesEvent r evIdx?) = batchMeta st)
    (hclean : ∀ (t : Nat) (c : EventCause) (b : Option BatchId),
      isCombatPhaseBoundaryEvent t (.rules t r c b) = false ∧
      isDeclareAttackersStepBeganEvent t (.rules t r c b) = false ∧
      isAttackerEnteredCombatEvent (.rules t r c b) = false) :
    CombatSlicePreserved g (g.record (.rules g.turnNumber r cause none)) ∧
    batchMeta (g.record (.rules g.turnNumber r cause none)) = batchMeta g := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      CombatSlicePreserved st (st.applySingleRulesEventInBatch bid (.rules st.turnNumber r cause none)).1 ∧
      batchMeta (st.applySingleRulesEventInBatch bid (.rules st.turnNumber r cause none)).1 = batchMeta st := by
    intro st bid
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join cause
    let ev' : GameEvent := .rules st.turnNumber r resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hcore1 := (applyChange_rules_combatCoreFields st1 r (some st.events.size)).trans
      ((happly st1 (some st.events.size)).1.trans (pushEvent_combatCoreFields st ev'))
    have hbm1 : batchMeta (st1.applyChange (.rules r) (some st.events.size)) = batchMeta st :=
      (applyChange_rules_batchMeta st1 r (some st.events.size)).trans (happly st1 (some st.events.size)).2
    have hok := combatSlicePreserved_of_same_fields_and_sig ev' hcore1 (hclean st.turnNumber resCause.1 (some bid))
    have hbody : (st.applySingleRulesEventInBatch bid (.rules st.turnNumber r cause none)).1 =
        (match resCause.2.1 with
         | some actualId => { st1.applyChange (.rules r) (some st.events.size) with nextEffectId := max (st1.applyChange (.rules r) (some st.events.size)).nextEffectId (actualId.raw + 1) }
         | none => st1.applyChange (.rules r) (some st.events.size)) := by
      unfold applySingleRulesEventInBatch
      dsimp only [GameEvent.change]
      cases r <;> first | rfl | cases hnonZone
    rw [hbody]
    cases resCause.2.1 with
    | none => exact ⟨hok, hbm1⟩
    | some _ =>
      exact ⟨combatSlicePreserved_congr hok ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hbm1⟩
  unfold record applyEvent
  cases hcb : g.currentBatch with
  | some pair => exact hsingle g pair.1
  | none =>
    dsimp only
    have h1 := hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
    generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber r cause none) = res at h1 ⊢
    have h1' : CombatSlicePreserved g { res.1 with currentBatch := none } :=
      combatSlicePreserved_congr h1.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
    have h2 : CombatSlicePreserved g g3 :=
      h1'.trans (closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2])
    have h2bm : batchMeta g3 = batchMeta g :=
      (closeBatch_batchMeta { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]).trans h1.2
    split
    · exact ⟨h2, h2bm⟩
    · exact ⟨h2.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1,
             (flushPendingPfeCheck_batchMeta g3 g3.hasPendingPfeWork).trans h2bm⟩

private theorem record_tapped_preserves_all (g : Game) (eo : EventObject) (during : Bool) (cause : EventCause) :
    CombatSlicePreserved g (g.record (.rules g.turnNumber (.permanent (.tapped eo during)) cause none)) ∧
    batchMeta (g.record (.rules g.turnNumber (.permanent (.tapped eo during)) cause none)) = batchMeta g := by
  apply record_clean_rules_preserves g (.permanent (.tapped eo during)) cause rfl
  · intro st _
    dsimp only [applyRulesEvent, applyPermanentEvent, applyPermanentTapPhaseEvent]
    split
    · rename_i i hfi
      refine ⟨?_, rfl⟩
      dsimp only [combatCoreFields]
      congr 1
      apply setObjectAt_combatSig_eq <;> rfl
    · exact ⟨rfl, rfl⟩
  · intro t c b
    exact ⟨isCombatPhaseBoundaryEvent_of_permanent .., isDeclareAttackersStepBeganEvent_of_permanent .., rfl⟩

private theorem record_exerted_preserves_all (g : Game) (eo : EventObject) (actor : PlayerId) (cause : EventCause) :
    CombatSlicePreserved g (g.record (GameEvent.exerted g.turnNumber eo actor cause)) ∧
    batchMeta (g.record (GameEvent.exerted g.turnNumber eo actor cause)) = batchMeta g := by
  apply record_clean_rules_preserves g (.permanent (.exerted eo actor)) cause rfl
  · intro st _
    dsimp only [applyRulesEvent, applyPermanentEvent, applyPermanentFaceExertEvent, applyPermanentExertRegenEvent]
    split
    · rename_i i hfi
      refine ⟨?_, rfl⟩
      dsimp only [combatCoreFields]
      congr 1
      apply setObjectAt_combatSig_eq <;> rfl
    · exact ⟨rfl, rfl⟩
  · intro t c b
    exact ⟨isCombatPhaseBoundaryEvent_of_permanent .., isDeclareAttackersStepBeganEvent_of_permanent .., rfl⟩

private theorem record_manaSpent_preserves_all (g : Game) (p : PlayerId) (units : Array ManaUnit)
    (forObj : Option ObjectId) (cause : Option EventCause) :
    CombatSlicePreserved g (g.record (GameEvent.manaSpent g.turnNumber p units forObj cause)) ∧
    batchMeta (g.record (GameEvent.manaSpent g.turnNumber p units forObj cause)) = batchMeta g := by
  apply record_clean_rules_preserves g (.player (.manaSpent p units forObj)) (cause.getD (.costPayment .mana p forObj)) rfl
  · intro st _
    dsimp only [applyRulesEvent, applyPlayerEvent, applyPlayerManaEvent]
    split <;> exact ⟨rfl, rfl⟩
  · intro t c b
    exact ⟨isCombatPhaseBoundaryEvent_of_player .., isDeclareAttackersStepBeganEvent_of_player ..,
           isAttackerEnteredCombatEvent_player ..⟩

private theorem record_delayedTriggerExpired_preserves_all (g : Game) (dt : DelayedTrigger) (cause : EventCause) :
    CombatSlicePreserved g (g.record (GameEvent.delayedTriggerExpired g.turnNumber dt cause)) ∧
    batchMeta (g.record (GameEvent.delayedTriggerExpired g.turnNumber dt cause)) = batchMeta g := by
  apply record_clean_rules_preserves g (.delayedTrigger (.expired dt)) cause rfl
  · intro st _
    dsimp only [applyRulesEvent, applyDelayedTriggerEvent]
    split <;> exact ⟨rfl, rfl⟩
  · intro t c b
    exact ⟨isCombatPhaseBoundaryEvent_of_delayedTrigger .., isDeclareAttackersStepBeganEvent_of_delayedTrigger .., rfl⟩

private theorem record_effectCreated_preserves_all (g : Game) (eid : EffectId)
    (spec : ContinuousEffectSpec) (cause : EventCause) :
    CombatSlicePreserved g (g.record (GameEvent.effectCreated g.turnNumber eid spec cause)) ∧
    batchMeta (g.record (GameEvent.effectCreated g.turnNumber eid spec cause)) = batchMeta g := by
  apply record_clean_rules_preserves g (.continuousEffect (.created eid spec)) cause rfl
  · intro st _
    dsimp only [applyRulesEvent, applyContinuousEffectEvent]
    exact ⟨rfl, rfl⟩
  · intro t c b
    exact ⟨by unfold isCombatPhaseBoundaryEvent; exact Bool.and_false _,
           by unfold isDeclareAttackersStepBeganEvent; exact Bool.and_false _, rfl⟩

private theorem becomeTapped_preserves_all (g : Game) (o : GameObject) (cause : Option EventCause) :
    CombatSlicePreserved g (g.becomeTapped o cause) ∧ batchMeta (g.becomeTapped o cause) = batchMeta g := by
  unfold becomeTapped
  split
  · exact logMsg_preserves_all g _
  · dsimp only [GameEvent.tapped, ↓reduceIte]
    have ht := record_tapped_preserves_all g (g.snapshot o) ((g.controllerOf o).any g.isOnActiveTeam)
      (g.resolveOptionalCause cause (fallbackCtrl := g.controllerOf o))
    exact ⟨ht.1.trans (logMsg_preserves_all _ _).1, (logMsg_preserves_all _ _).2.trans ht.2⟩

private theorem applyDeclaredAttackerStep_preserves_all (gPreTap g : Game) (p : PlayerId)
    (id : ObjectId) (dest : PlayerId) (pw? : Option GameObject)
    (exertAttackers : Array ObjectId) (g' : Game)
    (hok : applyDeclaredAttackerStep gPreTap g p id dest pw? exertAttackers = Except.ok g') :
    CombatSlicePreserved g g' ∧ batchMeta g' = batchMeta g := by
  unfold applyDeclaredAttackerStep at hok
  cases hpre : gPreTap.findObject? id with
  | none => rw [hpre] at hok; cases hok
  | some oPre =>
    rw [hpre] at hok
    cases ho : g.findObject? id with
    | none => rw [ho] at hok; cases hok
    | some o =>
      rw [ho] at hok
      dsimp only at hok
      let g1 : Game := if gPreTap.attackerTapsOnDeclare oPre then
        g.becomeTapped o (cause := some (.turnBased .declareAttackers)) else g
      have h1 : CombatSlicePreserved g g1 ∧ batchMeta g1 = batchMeta g := by
        dsimp only [g1]; split
        · exact becomeTapped_preserves_all g o (some (.turnBased .declareAttackers))
        · exact ⟨CombatSlicePreserved.refl g, rfl⟩
      by_cases hex : exertAttackers.contains id = true
      · simp only [hex, ↓reduceIte] at hok
        cases hoNow : g1.findObject? id with
        | none => rw [hoNow] at hok; cases hok
        | some oNow =>
          rw [hoNow] at hok
          simp only [pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at hok
          subst hok
          have he := record_exerted_preserves_all g1 (g1.snapshot oNow) p (.turnBased .declareAttackers)
          exact ⟨((h1.1.trans he.1).trans (logMsg_preserves_all _ _).1).trans (logMsg_preserves_all _ _).1,
                 (((logMsg_preserves_all _ _).2.trans (logMsg_preserves_all _ _).2).trans he.2).trans h1.2⟩
      · simp only [hex, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at hok
        subst hok
        exact ⟨h1.1.trans (logMsg_preserves_all g1 _).1, (logMsg_preserves_all g1 _).2.trans h1.2⟩

private theorem applyDeclaredAttackerSteps_preserves_all (gPreTap g : Game) (p : PlayerId)
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (exertAttackers : Array ObjectId) (g' : Game)
    (hok : applyDeclaredAttackerSteps gPreTap g p steps exertAttackers = Except.ok g') :
    CombatSlicePreserved g g' ∧ batchMeta g' = batchMeta g := by
  unfold applyDeclaredAttackerSteps at hok
  rw [← Array.foldlM_toList] at hok
  generalize steps.toList = ls at hok
  induction ls generalizing g with
  | nil =>
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hok
    subst hok
    exact ⟨CombatSlicePreserved.refl g, rfl⟩
  | cons s rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at hok
    cases hstep : applyDeclaredAttackerStep gPreTap g p s.1 s.2.1 s.2.2 exertAttackers with
    | error e => rw [hstep] at hok; cases hok
    | ok g1 =>
      rw [hstep] at hok
      have h1 := applyDeclaredAttackerStep_preserves_all gPreTap g p s.1 s.2.1 s.2.2 exertAttackers g1 hstep
      have h2 := ih g1 hok
      exact ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

private theorem payCost_generic_preserves_all (g : Game) (p : PlayerId) (cost : ManaCost) (g' : Game)
    (hok : g.payCost p cost = Except.ok g') :
    CombatSlicePreserved g g' ∧ batchMeta g' = batchMeta g := by
  unfold payCost at hok
  dsimp only [Bool.false_and, ↓reduceIte] at hok
  cases hpl : g.findPlayer? p with
  | none => rw [hpl] at hok; cases hok
  | some pl =>
    rw [hpl] at hok
    dsimp only at hok
    cases hpay : pl.manaPool.payUnits? cost (g.withSpendAsAnyColor p {} (forSource? := none)) with
    | none => rw [hpay] at hok; cases hok
    | some pair =>
      rw [hpay] at hok
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hok
      subst hok
      exact record_manaSpent_preserves_all g p pair.2 none (some (.costPayment .mana p none))

private theorem recordReflexiveTrigger_preserves_all (g : Game) (wt : WaitingTrigger) :
    CombatSlicePreserved g (g.recordReflexiveTrigger wt) ∧ batchMeta (g.recordReflexiveTrigger wt) = batchMeta g := by
  unfold recordReflexiveTrigger
  split
  · exact ⟨CombatSlicePreserved.refl g, rfl⟩
  · dsimp only
    have htrBm : ∀ (src : EventObject) (orig : BatchId),
        batchMeta (g.recordTriggeredWithOrigin src wt.controller wt.ability orig) = batchMeta g := by
      intro src orig
      unfold recordTriggeredWithOrigin; dsimp only [GameEvent.triggered, GameEvent.withBatch, GameEvent.change]
      rw [applyChange_rules_batchMeta]; rfl
    have henqBm : ∀ st, batchMeta (st.enqueueWaitingTriggers #[wt]) = batchMeta st := by
      intro st; unfold enqueueWaitingTriggers; dsimp only
      split
      · rfl
      · dsimp only [applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange]
        split <;> rfl
    exact ⟨(recordTriggeredWithOrigin_combatSlicePreserved g _ wt.controller wt.ability _).trans
             (enqueueWaitingTriggers_combatSlicePreserved _ #[wt]),
           (henqBm _).trans (htrBm _ _)⟩

private theorem fireNoctisDeclareAttackersTriggers_preserves_all (g : Game)
    (hqle : g.queuedLinkedExile = #[]) :
    CombatSlicePreserved g g.fireNoctisDeclareAttackersTriggers ∧
    batchMeta g.fireNoctisDeclareAttackersTriggers = batchMeta g := by
  unfold fireNoctisDeclareAttackersTriggers
  dsimp only
  split
  · unfold withBatch withBatchReturn
    have hfold : ∀ (dts : Array DelayedTrigger) (st : Game),
        CombatSlicePreserved st (dts.foldl (fun g dt =>
          let g := g.record (GameEvent.delayedTriggerExpired g.turnNumber dt (.turnBased .declareAttackers))
          let srcObj : GameObject :=
            match dt.kind with
            | .atOwnersNextDeclareAttackers oid _ _ _ =>
              (g.findObject? oid).orElse (fun _ => dt.source) |>.getD
                { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                  owner := dt.controller, controller := some dt.controller, zone := .exile }
            | _ =>
              dt.source.getD
                { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                  owner := dt.controller, controller := some dt.controller, zone := .exile }
          let ab : TriggeredAbility := TriggeredAbility.ofPattern (.stepBegins .declareAttackers (.player .you)) .noop
          g.recordReflexiveTrigger {
            controller := dt.controller, source := srcObj, ability := ab, pattern := ab.pattern,
            checked := true, eventCause := some dt.cause, delayedTrigger := some (dt.kind, dt.cause),
            delayedStepEnv := dt.stepEnv }) st) ∧
        batchMeta (dts.foldl (fun g dt =>
          let g := g.record (GameEvent.delayedTriggerExpired g.turnNumber dt (.turnBased .declareAttackers))
          let srcObj : GameObject :=
            match dt.kind with
            | .atOwnersNextDeclareAttackers oid _ _ _ =>
              (g.findObject? oid).orElse (fun _ => dt.source) |>.getD
                { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                  owner := dt.controller, controller := some dt.controller, zone := .exile }
            | _ =>
              dt.source.getD
                { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                  owner := dt.controller, controller := some dt.controller, zone := .exile }
          let ab : TriggeredAbility := TriggeredAbility.ofPattern (.stepBegins .declareAttackers (.player .you)) .noop
          g.recordReflexiveTrigger {
            controller := dt.controller, source := srcObj, ability := ab, pattern := ab.pattern,
            checked := true, eventCause := some dt.cause, delayedTrigger := some (dt.kind, dt.cause),
            delayedStepEnv := dt.stepEnv }) st) = batchMeta st := by
      intro dts st
      rw [← Array.foldl_toList]
      generalize dts.toList = ls
      induction ls generalizing st with
      | nil => exact ⟨CombatSlicePreserved.refl st, rfl⟩
      | cons dt rest ih =>
        simp only [List.foldl_cons]
        let st1 := st.record (GameEvent.delayedTriggerExpired st.turnNumber dt (.turnBased .declareAttackers))
        let srcObj : GameObject :=
          match dt.kind with
          | .atOwnersNextDeclareAttackers oid _ _ _ =>
            (st1.findObject? oid).orElse (fun _ => dt.source) |>.getD
              { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                owner := dt.controller, controller := some dt.controller, zone := .exile }
          | _ =>
            dt.source.getD
              { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                owner := dt.controller, controller := some dt.controller, zone := .exile }
        let ab : TriggeredAbility := TriggeredAbility.ofPattern (.stepBegins .declareAttackers (.player .you)) .noop
        let wt1 : WaitingTrigger := {
          controller := dt.controller, source := srcObj, ability := ab, pattern := ab.pattern,
          checked := true, eventCause := some dt.cause, delayedTrigger := some (dt.kind, dt.cause),
          delayedStepEnv := dt.stepEnv }
        have h1 := record_delayedTriggerExpired_preserves_all st dt (.turnBased .declareAttackers)
        have h2 := recordReflexiveTrigger_preserves_all st1 wt1
        have h3 := ih (st1.recordReflexiveTrigger wt1)
        exact ⟨(h1.1.trans h2.1).trans h3.1, (h3.2.trans h2.2).trans h1.2⟩
    let noctisDts := g.delayedTriggers.filter fun dt =>
      match dt.kind with
      | .atOwnersNextDeclareAttackers oid _ _ _ =>
        g.stillInGame dt.controller && (g.findObject? oid).any (fun o => o.owner == g.activePlayer)
      | _ => false
    let stepFold : Game → Game := fun st =>
      noctisDts.foldl (fun g dt =>
        let g := g.record (GameEvent.delayedTriggerExpired g.turnNumber dt (.turnBased .declareAttackers))
        let srcObj : GameObject :=
          match dt.kind with
          | .atOwnersNextDeclareAttackers oid _ _ _ =>
            (g.findObject? oid).orElse (fun _ => dt.source) |>.getD
              { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                owner := dt.controller, controller := some dt.controller, zone := .exile }
          | _ =>
            dt.source.getD
              { id := noSourceSentinelId, printed := { name := "Delayed Trigger", types := #[] },
                owner := dt.controller, controller := some dt.controller, zone := .exile }
        let ab : TriggeredAbility := TriggeredAbility.ofPattern (.stepBegins .declareAttackers (.player .you)) .noop
        g.recordReflexiveTrigger {
          controller := dt.controller, source := srcObj, ability := ab, pattern := ab.pattern,
          checked := true, eventCause := some dt.cause, delayedTrigger := some (dt.kind, dt.cause),
          delayedStepEnv := dt.stepEnv }) st
    have hcore := withBatchCoreReturn_preserves_all g (some (.turnBased .declareAttackers))
      (fun st => (stepFold st, ())) false (fun st => hfold noctisDts st)
    let gRes := (g.withBatchCoreReturn (some (.turnBased .declareAttackers)) (fun st => (stepFold st, ()))).1
    have hqle' : gRes.queuedLinkedExile = #[] :=
      (congrArg Prod.fst hcore.2).trans hqle
    change CombatSlicePreserved g
        (if gRes.currentBatch.isSome || gRes.queuedLinkedExile.isEmpty then gRes else gRes.flushQueuedLinkedExile) ∧
      batchMeta (if gRes.currentBatch.isSome || gRes.queuedLinkedExile.isEmpty then gRes else gRes.flushQueuedLinkedExile) = batchMeta g
    simp only [hqle', Array.isEmpty_empty, Bool.or_true, ↓reduceIte]
    exact hcore
  · exact ⟨CombatSlicePreserved.refl g, rfl⟩

/-- Monotonic preservation of `currentCombatEventSlice.any isAttackerEnteredCombatEvent = true`:
any transition that keeps `turnNumber`, appends events, and appends no combat-phase
boundary or `stepBegan .declareAttackers` on `g1.turnNumber` preserves a recorded
attacker-entered-combat event (and therefore `hadAttackersThisCombat = true`). -/
structure CombatSliceTruePreserved (g1 g2 : Game) : Prop where
  turn_eq : g2.turnNumber = g1.turnNumber
  events_size_le : g1.events.size ≤ g2.events.size
  events_prefix : ∀ (i : Nat) (hi : i < g1.events.size),
    g2.events[i]'(Nat.lt_of_lt_of_le hi events_size_le) = g1.events[i]'hi
  events_suffix_no_boundary : ∀ (i : Nat) (hi : i < g2.events.size), g1.events.size ≤ i →
    isCombatPhaseBoundaryEvent g1.turnNumber (g2.events[i]'hi) = false ∧
    isDeclareAttackersStepBeganEvent g1.turnNumber (g2.events[i]'hi) = false

theorem CombatSliceTruePreserved.refl (g : Game) : CombatSliceTruePreserved g g where
  turn_eq := rfl
  events_size_le := Nat.le_refl _
  events_prefix := fun _ _ => rfl
  events_suffix_no_boundary := fun _ hi hge => absurd hi (Nat.not_lt.mpr hge)

theorem CombatSliceTruePreserved.trans {g1 g2 g3 : Game}
    (h12 : CombatSliceTruePreserved g1 g2) (h23 : CombatSliceTruePreserved g2 g3) :
    CombatSliceTruePreserved g1 g3 where
  turn_eq := h23.turn_eq.trans h12.turn_eq
  events_size_le := Nat.le_trans h12.events_size_le h23.events_size_le
  events_prefix := fun i hi => (h23.events_prefix i (Nat.lt_of_lt_of_le hi h12.events_size_le)).trans (h12.events_prefix i hi)
  events_suffix_no_boundary := fun i hi hge => by
    by_cases hlt : i < g2.events.size
    · rw [h23.events_prefix i hlt]; exact h12.events_suffix_no_boundary i hlt hge
    · have hc := h23.events_suffix_no_boundary i hi (Nat.le_of_not_lt hlt)
      rw [h12.turn_eq] at hc; exact hc

theorem CombatSlicePreserved.toSliceTruePreserved {g1 g2 : Game}
    (h : CombatSlicePreserved g1 g2) : CombatSliceTruePreserved g1 g2 where
  turn_eq := h.turn_eq
  events_size_le := h.events_size_le
  events_prefix := h.events_prefix
  events_suffix_no_boundary := fun i hi hge =>
    let hc := h.events_suffix_clean i hi hge
    ⟨hc.1, hc.2.1⟩

theorem CombatSliceTruePreserved.preserves_slice_any_true {g1 g2 : Game}
    (h : CombatSliceTruePreserved g1 g2)
    (hslice : g1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true) :
    g2.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true := by
  have hbFind :
      ((List.range g2.events.size).reverse.find? fun idx =>
        (g2.events[idx]?).any (isCombatPhaseBoundaryEvent g2.turnNumber)) =
      ((List.range g1.events.size).reverse.find? fun idx =>
        (g1.events[idx]?).any (isCombatPhaseBoundaryEvent g1.turnNumber)) := by
    rw [h.turn_eq]
    exact findLast_preserved_of_suffix_false g1.events g2.events
      (isCombatPhaseBoundaryEvent g1.turnNumber) h.events_size_le h.events_prefix
      (fun i hi hge => (h.events_suffix_no_boundary i hi hge).1)
  have hsFind :
      ((List.range g2.events.size).reverse.find? fun idx =>
        (g2.events[idx]?).any (isDeclareAttackersStepBeganEvent g2.turnNumber)) =
      ((List.range g1.events.size).reverse.find? fun idx =>
        (g1.events[idx]?).any (isDeclareAttackersStepBeganEvent g1.turnNumber)) := by
    rw [h.turn_eq]
    exact findLast_preserved_of_suffix_false g1.events g2.events
      (isDeclareAttackersStepBeganEvent g1.turnNumber) h.events_size_le h.events_prefix
      (fun i hi hge => (h.events_suffix_no_boundary i hi hge).2)
  have hExt : ∀ (start : Nat),
      (g1.events.extract start g1.events.size).any isAttackerEnteredCombatEvent = true →
      (g2.events.extract start g2.events.size).any isAttackerEnteredCombatEvent = true := by
    intro start h1
    rw [Array.any_eq_true] at h1 ⊢
    rcases h1 with ⟨j, hj, hpred⟩
    simp only [Array.size_extract, Nat.min_self] at hj
    have hj1 : start + j < g1.events.size := by omega
    have hj2 : start + j < g2.events.size := Nat.lt_of_lt_of_le hj1 h.events_size_le
    refine ⟨j, by simp only [Array.size_extract, Nat.min_self]; omega, ?_⟩
    simp only [Array.getElem_extract] at hpred ⊢
    rw [h.events_prefix (start + j) hj1]
    exact hpred
  unfold currentCombatEventSlice at hslice ⊢
  rw [hbFind]
  cases hb1 : ((List.range g1.events.size).reverse.find? fun idx =>
      (g1.events[idx]?).any (isCombatPhaseBoundaryEvent g1.turnNumber)) with
  | some boundIdx =>
    rw [hb1] at hslice
    exact hExt (boundIdx + 1) hslice
  | none =>
    rw [hb1] at hslice
    rw [hsFind]
    cases hs1 : ((List.range g1.events.size).reverse.find? fun idx =>
        (g1.events[idx]?).any (isDeclareAttackersStepBeganEvent g1.turnNumber)) with
    | some startIdx =>
      rw [hs1] at hslice
      exact hExt (startIdx + 1) hslice
    | none =>
      rw [hs1] at hslice
      rw [h.turn_eq]
      rw [Array.any_eq_true] at hslice ⊢
      rcases hslice with ⟨j, hj, hpred⟩
      have hmem1 : (g1.events.filter (·.turn == g1.turnNumber))[j]'hj ∈ g1.events.filter (·.turn == g1.turnNumber) :=
        Array.getElem_mem hj
      rw [Array.mem_filter] at hmem1
      rcases Array.mem_iff_getElem.mp hmem1.1 with ⟨k, hk, hkEq⟩
      have hk2 : k < g2.events.size := Nat.lt_of_lt_of_le hk h.events_size_le
      have hmem2 : g2.events[k]'hk2 ∈ g2.events.filter (·.turn == g1.turnNumber) := by
        rw [Array.mem_filter]
        refine ⟨Array.getElem_mem hk2, ?_⟩
        rw [h.events_prefix k hk, hkEq]
        exact hmem1.2
      rcases Array.mem_iff_getElem.mp hmem2 with ⟨j2, hj2, hj2Eq⟩
      refine ⟨j2, hj2, ?_⟩
      rw [hj2Eq, h.events_prefix k hk, hkEq]
      exact hpred

theorem CombatSliceTruePreserved.preserves_hadAttackersThisCombat_true {g1 g2 : Game}
    (h : CombatSliceTruePreserved g1 g2)
    (hslice : g1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true) :
    g2.hadAttackersThisCombat = true := by
  have h2 := h.preserves_slice_any_true hslice
  by_cases hstep : g2.step = .declareAttackers
  · unfold hadAttackersThisCombat; rw [hstep]; simp [h2]
  · exact hadAttackersThisCombat_of_ne_declareAttackers g2 hstep

private theorem withBatchCoreReturn_preserves_sliceTrue {α : Type} (g : Game) (cause : Option EventCause)
    (f : Game → Game × α) (suppressInteractive : Bool := false)
    (hstep : ∀ g0, (f g0).1.step = g0.step)
    (hextra : ∀ g0, (f g0).1.pendingExtraSteps = g0.pendingExtraSteps)
    (hbm : ∀ g0, batchMeta (f g0).1 = batchMeta g0)
    (hslice : ∀ g0, (f g0).1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true) :
    let gOut := (g.withBatchCoreReturn cause f suppressInteractive).1
    gOut.step = g.step ∧
    gOut.pendingExtraSteps = g.pendingExtraSteps ∧
    batchMeta gOut = batchMeta g ∧
    gOut.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    gOut.hadAttackersThisCombat = true := by
  have hopen := withBatchOpenState_preserves g cause suppressInteractive
  have hpost := withBatchCoreReturn_post_preserves g cause f suppressInteractive
  have hs1 := hstep (withBatchOpenState g cause suppressInteractive)
  have he1 := hextra (withBatchOpenState g cause suppressInteractive)
  have hb1 := hbm (withBatchOpenState g cause suppressInteractive)
  have hsl1 := hslice (withBatchOpenState g cause suppressInteractive)
  exact ⟨(hpost.1.step_eq.trans hs1).trans hopen.1.step_eq,
         (hpost.1.extraSteps_eq.trans he1).trans hopen.1.extraSteps_eq,
         (hpost.2.trans hb1).trans hopen.2,
         hpost.1.toSliceTruePreserved.preserves_slice_any_true hsl1,
         hpost.1.preserves_hadAttackersThisCombat_of_slice_any hsl1⟩

/-- CR 508.8 / 508.1: Collecting declared attackers for an empty array `ids = #[]`
succeeds immediately with empty declarations and empty steps. -/
theorem collectDeclaredAttackers_empty (g : Game) (p : PlayerId)
    (defender : Option PlayerId) (each : Array (Option PlayerId))
    (planeswalkers : Array (Option ObjectId)) :
    g.collectDeclaredAttackers p #[] defender each planeswalkers = Except.ok (#[], #[]) := rfl

/-- CR 508.8 / 508.1: Whenever `collectDeclaredAttackers` succeeds on `ids`,
the resulting `decls` and `steps` arrays have the exact same size as `ids`
(so non-empty `ids` always produces non-empty `decls`). -/
theorem collectDeclaredAttackers_decls_size (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId) (each : Array (Option PlayerId))
    (planeswalkers : Array (Option ObjectId))
    (decls : Array (EventObject × AttackTarget))
    (steps : Array (ObjectId × PlayerId × Option GameObject))
    (hok : g.collectDeclaredAttackers p ids defender each planeswalkers = Except.ok (decls, steps)) :
    decls.size = ids.size ∧ steps.size = ids.size := by
  unfold collectDeclaredAttackers at hok
  rw [← Array.foldlM_toList] at hok
  have hgen : ∀ (ls : List (Fin ids.size))
      (accD : Array (EventObject × AttackTarget))
      (accS : Array (ObjectId × PlayerId × Option GameObject)),
      ls.foldlM (fun (ds : Array (EventObject × AttackTarget) × Array (ObjectId × PlayerId × Option GameObject))
          (i : Fin ids.size) => do
        let (d, s) ← g.collectDeclaredAttackerOne p ids defender each planeswalkers i.val
        return (ds.1.push d, ds.2.push s)) (accD, accS) = Except.ok (decls, steps) →
      decls.size = accD.size + ls.length ∧ steps.size = accS.size + ls.length := by
    intro ls
    induction ls with
    | nil =>
      intro accD accS h
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, by simp⟩
    | cons idx rest ih =>
      intro accD accS h
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at h
      cases hone : g.collectDeclaredAttackerOne p ids defender each planeswalkers idx.val with
      | error e => rw [hone] at h; cases h
      | ok res =>
        rw [hone] at h
        dsimp only [pure, Except.pure] at h
        have hrec := ih (accD.push res.1) (accS.push res.2) h
        simp only [Array.size_push, List.length_cons] at hrec ⊢
        omega
  have h := hgen (Array.finRange ids.size).toList #[] #[] hok
  simp only [Array.length_toList, Array.size_finRange, Array.size_empty, Nat.zero_add] at h
  exact h

private theorem withBatchM_ok_elim (g : Game) (cause : Option EventCause)
    (body : Game → Except String Game) (g1 : Game)
    (hwb : g.withBatchM cause body = Except.ok g1) :
    ∃ gB : Game,
      body (withBatchOpenState g cause false) = Except.ok gB ∧
      (gB.queuedLinkedExile = #[] → CombatSlicePreserved gB g1 ∧ batchMeta g1 = batchMeta gB) := by
  unfold withBatchM withBatchExcept withBatchReturn at hwb
  dsimp only at hwb
  have hmain : ∀ (fn : Game → Game × Except String Unit),
      Except.map Prod.fst
        (Except.map
          (fun a =>
            (if ((g.withBatchCoreReturn cause fn false).1.currentBatch.isSome ||
                (g.withBatchCoreReturn cause fn false).1.queuedLinkedExile.isEmpty) = true then
              (g.withBatchCoreReturn cause fn false).1
            else (g.withBatchCoreReturn cause fn false).1.flushQueuedLinkedExile, a))
          (g.withBatchCoreReturn cause fn false).2) = Except.ok g1 →
      (∀ g0, fn g0 = match body g0 with
        | .ok g' => (g', Except.ok ())
        | .error err => (({} : Game), Except.error err)) →
      ∃ gB : Game,
        body (withBatchOpenState g cause false) = Except.ok gB ∧
        (gB.queuedLinkedExile = #[] → CombatSlicePreserved gB g1 ∧ batchMeta g1 = batchMeta gB) := by
    intro fn hEq hfn
    let gOpen := withBatchOpenState g cause false
    have hfnSnd := withBatchCoreReturn_snd g cause fn false
    cases hbodyOpen : body gOpen with
    | error e =>
      have h2 : (g.withBatchCoreReturn cause fn false).2 = Except.error e := by
        rw [hfnSnd, hfn gOpen, hbodyOpen]
      rw [h2] at hEq; cases hEq
    | ok gB =>
      have h2 : (g.withBatchCoreReturn cause fn false).2 = Except.ok () := by
        rw [hfnSnd, hfn gOpen, hbodyOpen]
      have hpost := withBatchCoreReturn_post_preserves g cause fn false
      have hfnFst : (fn gOpen).1 = gB := by rw [hfn gOpen, hbodyOpen]
      rw [hfnFst] at hpost
      refine ⟨gB, rfl, fun hqleB => ?_⟩
      have hqleC : (g.withBatchCoreReturn cause fn false).1.queuedLinkedExile = #[] :=
        (congrArg Prod.fst hpost.2).trans hqleB
      rw [h2, hqleC] at hEq
      simp only [Array.isEmpty_empty, Bool.or_true, ↓reduceIte, Except.map, Except.ok.injEq] at hEq
      subst hEq
      exact hpost
  exact hmain _ hwb (fun g0 => by
    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
    cases body g0 <;> rfl)

private def CoreStepMetaEq (g1 g2 : Game) : Prop :=
  g2.step = g1.step ∧ g2.pendingExtraSteps = g1.pendingExtraSteps ∧ batchMeta g2 = batchMeta g1

private theorem record_attackersDeclared_core (g : Game) (p : PlayerId)
    (taggedDecls : Array (EventObject × AttackTarget)) (cause : Option EventCause) :
    CoreStepMetaEq g (g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls cause)) := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      CoreStepMetaEq st (st.applySingleRulesEventInBatch bid
        (GameEvent.attackersDeclared st.turnNumber p taggedDecls cause)).1 := by
    intro st bid
    unfold CoreStepMetaEq applySingleRulesEventInBatch GameEvent.attackersDeclared
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join (cause.getD (.turnBased .declareAttackers))
    let ev' : GameEvent := .rules st.turnNumber (.combat (.attackersDeclared p taggedDecls)) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hcore := applyChange_rules_combatCoreFields st1 (.combat (.attackersDeclared p taggedDecls)) (some st.events.size)
    dsimp only [applyRulesEvent] at hcore
    have hce := applyCombatEvent_step_turn_events st1 (.attackersDeclared p taggedDecls)
    have hextra : (st1.applyCombatEvent (.attackersDeclared p taggedDecls)).pendingExtraSteps = st.pendingExtraSteps := by
      unfold applyCombatEvent; dsimp only; rw [← Array.foldl_toList]
      have hf : ∀ (ls : List (EventObject × AttackTarget)) (acc : Game),
          (ls.foldl (fun acc pair =>
            match h : pair.1.id.bind acc.findObjectIdx? with
            | some i =>
              have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt pair.1.id i h
              acc.setObjectAt i { acc.objects[i] with status := { (acc.objects[i]).status with attackingTarget := some pair.2 } } hi rfl rfl
            | none => acc) acc).pendingExtraSteps = acc.pendingExtraSteps := by
        intro ls; induction ls with
        | nil => intro _; rfl
        | cons _ _ ih => intro acc; simp only [List.foldl_cons]; rw [ih]; split <;> rfl
      exact hf taggedDecls.toList st1
    have hbmC : batchMeta (st1.applyCombatEvent (.attackersDeclared p taggedDecls)) = batchMeta st := by
      unfold applyCombatEvent; dsimp only; rw [← Array.foldl_toList]
      have hf : ∀ (ls : List (EventObject × AttackTarget)) (acc : Game),
          batchMeta (ls.foldl (fun acc pair =>
            match h : pair.1.id.bind acc.findObjectIdx? with
            | some i =>
              have hi : i < acc.objects.size := acc.option_bind_findObjectIdx?_lt pair.1.id i h
              acc.setObjectAt i { acc.objects[i] with status := { (acc.objects[i]).status with attackingTarget := some pair.2 } } hi rfl rfl
            | none => acc) acc) = batchMeta acc := by
        intro ls; induction ls with
        | nil => intro _; rfl
        | cons _ _ ih => intro acc; simp only [List.foldl_cons]; rw [ih]; split <;> rfl
      exact hf taggedDecls.toList st1
    have hbm1 := (applyChange_rules_batchMeta st1 (.combat (.attackersDeclared p taggedDecls)) (some st.events.size)).trans hbmC
    have hs1 := (congrArg CombatCoreFields.step hcore).trans hce.1
    have he1 := (congrArg CombatCoreFields.pendingExtraSteps hcore).trans hextra
    cases resCause.2.1 with
    | none => exact ⟨hs1, he1, hbm1⟩
    | some _ => exact ⟨hs1, he1, hbm1⟩
  unfold record applyEvent
  dsimp only [GameEvent.attackersDeclared]
  cases hcb : g.currentBatch with
  | some pair => exact hsingle g pair.1
  | none =>
    dsimp only
    have htrans : ∀ (g0 gA gB : Game),
        CoreStepMetaEq g0 gA → CombatSlicePreserved gA gB → batchMeta gB = batchMeta gA →
        CoreStepMetaEq g0 gB :=
      fun _ _ _ h1 h2 h3 => ⟨h2.step_eq.trans h1.1, h2.extraSteps_eq.trans h1.2.1, h3.trans h1.2.2⟩
    have hstep : ∀ (res : Game × GameEvent),
        CoreStepMetaEq { g with currentBatch := some (⟨g.nextBatchId⟩, none) } res.1 →
        let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
        CoreStepMetaEq g (if g3.suppressInteractiveReplay then g3 else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)) := by
      intro res h1
      have h1' : CoreStepMetaEq g { res.1 with currentBatch := none } := h1
      let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
      have hcl := closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]
      have hclBm := closeBatch_batchMeta { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]
      have hg3 : CoreStepMetaEq g g3 := htrans g { res.1 with currentBatch := none } g3 h1' hcl hclBm
      have hfin : ∀ (st : Game), CoreStepMetaEq g st →
          CoreStepMetaEq g (if st.suppressInteractiveReplay then st else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) := by
        intro st hst; split
        · exact hst
        · exact htrans g st _ hst
            (flushPendingPfeCheck_preserves_hadAttackersThisCombat st st.hasPendingPfeWork).1
            (flushPendingPfeCheck_batchMeta st st.hasPendingPfeWork)
      exact hfin g3 hg3
    exact hstep _ (hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩)

private theorem change_object_enlistedThisCombat_preserves_all (g : Game) (id : ObjectId) (v : Bool) :
    CombatSlicePreserved g (g.change (.object id (.enlistedThisCombat v))) ∧
    batchMeta (g.change (.object id (.enlistedThisCombat v))) = batchMeta g := by
  have hobj : ∀ (st : Game),
      let r := st.applyEngineChange (.object id (.enlistedThisCombat v)) (some g.events.size)
      r.step = st.step ∧ r.turnNumber = st.turnNumber ∧ r.result = st.result ∧
      r.pendingExtraSteps = st.pendingExtraSteps ∧ r.events = st.events ∧
      objIndexSig r.stateIndex = objIndexSig st.stateIndex ∧
      r.objects.map objCombatSig = st.objects.map objCombatSig ∧
      batchMeta r = batchMeta st := by
    intro st
    dsimp only [applyEngineChange, applyObjectOrStackChange]
    split
    · rename_i i hfi
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
      apply setObjectAt_combatSig_eq <;> rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hp := hobj (g.pushEvent (GameEvent.engine g.turnNumber (.object id (.enlistedThisCombat v))))
  exact change_clean_engine_preserves g (.object id (.enlistedThisCombat v)) rfl
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1
    (hp.2.2.2.2.2.1.trans (pushEvent_objIndexSig g _))
    hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2

/-- CR 702.154a / 508.8: Applying any array of CR 702.154a `(attackerId, enlistedCreatureId)`
Enlist pairs (including non-empty arrays) taps the enlisted creatures, sets
`enlistedThisCombat`, logs each enlist message, and queues each reflexive enlist
trigger while satisfying `CombatSlicePreserved` and preserving `queuedLinkedExile`
and `stack`. -/
theorem applyDeclaredEnlistPairs_preserves_all (g : Game) (p : PlayerId)
    (enlistedPairs : Array (ObjectId × ObjectId)) :
    CombatSlicePreserved g (g.applyDeclaredEnlistPairs p enlistedPairs) ∧
    batchMeta (g.applyDeclaredEnlistPairs p enlistedPairs) = batchMeta g := by
  unfold applyDeclaredEnlistPairs
  rw [← Array.foldl_toList]
  generalize enlistedPairs.toList = ls
  induction ls generalizing g with
  | nil => exact ⟨CombatSlicePreserved.refl g, rfl⟩
  | cons pair rest ih =>
    simp only [List.foldl_cons]
    have hstep : CombatSlicePreserved g
        (match g.findObject? pair.1, g.findObject? pair.2 with
         | some atkObj, some enlObj =>
           if atkObj.isOnBattlefield && enlObj.isOnBattlefield && !enlObj.status.tapped then
             let g := g.record (GameEvent.tapped g.turnNumber (g.snapshot enlObj)
               (cause := .gameRule .enlist))
             let g := g.change (.object pair.1 (.enlistedThisCombat true))
             let g := g.logMsg s!"{g.name atkObj} enlists {g.name enlObj} (CR 702.154a)"
             let enlistEff : Effect := {
               body := .installEffect (.applyContinuous .untilEndOfTurn .this
                 (.modifyPT (.objectStat .power .triggerSubject) (.const 0)))
             }
             let enlistAb : TriggeredAbility :=
               TriggeredAbility.mkTrigger (.attacks (.sameAs .this) .any false) enlistEff
             g.recordReflexiveTrigger {
               controller := p
               source := (g.findObject? pair.1).getD atkObj
               ability := enlistAb
               pattern := enlistAb.pattern
               causeId := some pair.2
               cause := some enlObj
               causeController := g.controllerOf enlObj
               checked := true
               eventCause := some (.gameRule .enlist)
             }
           else g
         | _, _ => g) ∧
        batchMeta (match g.findObject? pair.1, g.findObject? pair.2 with
         | some atkObj, some enlObj =>
           if atkObj.isOnBattlefield && enlObj.isOnBattlefield && !enlObj.status.tapped then
             let g := g.record (GameEvent.tapped g.turnNumber (g.snapshot enlObj)
               (cause := .gameRule .enlist))
             let g := g.change (.object pair.1 (.enlistedThisCombat true))
             let g := g.logMsg s!"{g.name atkObj} enlists {g.name enlObj} (CR 702.154a)"
             let enlistEff : Effect := {
               body := .installEffect (.applyContinuous .untilEndOfTurn .this
                 (.modifyPT (.objectStat .power .triggerSubject) (.const 0)))
             }
             let enlistAb : TriggeredAbility :=
               TriggeredAbility.mkTrigger (.attacks (.sameAs .this) .any false) enlistEff
             g.recordReflexiveTrigger {
               controller := p
               source := (g.findObject? pair.1).getD atkObj
               ability := enlistAb
               pattern := enlistAb.pattern
               causeId := some pair.2
               cause := some enlObj
               causeController := g.controllerOf enlObj
               checked := true
               eventCause := some (.gameRule .enlist)
             }
           else g
         | _, _ => g) = batchMeta g := by
      cases g.findObject? pair.1 with
      | none => exact ⟨CombatSlicePreserved.refl g, rfl⟩
      | some atkObj =>
        cases g.findObject? pair.2 with
        | none => exact ⟨CombatSlicePreserved.refl g, rfl⟩
        | some enlObj =>
          dsimp only
          split
          · let g1 := g.record (GameEvent.tapped g.turnNumber (g.snapshot enlObj) (cause := .gameRule .enlist))
            let g2 := g1.change (.object pair.1 (.enlistedThisCombat true))
            let g3 := g2.logMsg s!"{g2.name atkObj} enlists {g2.name enlObj} (CR 702.154a)"
            let enlistEff : Effect := {
              body := .installEffect (.applyContinuous .untilEndOfTurn .this
                (.modifyPT (.objectStat .power .triggerSubject) (.const 0)))
            }
            let enlistAb : TriggeredAbility :=
              TriggeredAbility.mkTrigger (.attacks (.sameAs .this) .any false) enlistEff
            let wt : WaitingTrigger := {
              controller := p
              source := (g3.findObject? pair.1).getD atkObj
              ability := enlistAb
              pattern := enlistAb.pattern
              causeId := some pair.2
              cause := some enlObj
              causeController := g3.controllerOf enlObj
              checked := true
              eventCause := some (.gameRule .enlist)
            }
            have h1 : CombatSlicePreserved g g1 ∧ batchMeta g1 = batchMeta g :=
              record_tapped_preserves_all g (g.snapshot enlObj) false (.gameRule .enlist)
            have h2 := change_object_enlistedThisCombat_preserves_all g1 pair.1 true
            have h3 := logMsg_preserves_all g2 s!"{g2.name atkObj} enlists {g2.name enlObj} (CR 702.154a)"
            have h4 := recordReflexiveTrigger_preserves_all g3 wt
            exact ⟨((h1.1.trans h2.1).trans h3.1).trans h4.1,
                   ((h4.2.trans h3.2).trans h2.2).trans h1.2⟩
          · exact ⟨CombatSlicePreserved.refl g, rfl⟩
    exact (fun hrest => ⟨hstep.1.trans hrest.1, hrest.2.trans hstep.2⟩) (ih _)

/-- CR 508.8 / 508.1 (Real Empty Attacker Declaration Runtime Path):
When `commitDeclaredAttackersWith` succeeds with zero attackers (`ids = #[]`,
`exertAttackers = #[]`, arbitrary `enlistedPairs`) on a state with empty
`queuedLinkedExile` and empty `stack`, it emits no `attackersDeclared` event,
logs `"does not attack"`, clears `Pending.declareAttackers`, and reaches a
pre-drain state `gPreDrain` satisfying `CombatSlicePreserved g gPreDrain` —
preserving `hadAttackersThisCombat = false` whenever no creature entered
attacking earlier this combat. -/
theorem commitDeclaredAttackersWith_empty_ok_preserves_hadAttackersThisCombat
    (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (enlistedPairs : Array (ObjectId × ObjectId) := #[])
    (gOut : Game)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hok : g.commitDeclaredAttackersWith drain p #[] defender each planeswalkers #[] enlistedPairs = Except.ok gOut) :
    ∃ gPreDrain : Game,
      (gOut = gPreDrain ∨ gOut = drain gPreDrain 0) ∧
      CombatSlicePreserved g gPreDrain ∧
      (g.hadAttackersThisCombat = false → gPreDrain.hadAttackersThisCombat = false) := by
  unfold commitDeclaredAttackersWith at hok
  by_cases hguard : (g.pending != .declareAttackers || g.priorityInstead g.activePlayer != p) = true
  · simp only [hguard, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hok
    cases hok
  · have hok_bind : ∀ {α β : Type} (a : α) (f : α → Except String β),
        (Bind.bind (Except.ok a) f) = f a := fun _ _ => rfl
    have herr_bind : ∀ {α β : Type} (e : String) (f : α → Except String β),
        (Bind.bind (Except.error e) f) = Except.error e := fun _ _ => rfl
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hok
    have hvalIn : g.validateDeclaredAttackerInputs #[] #[] = Except.ok () := rfl
    rw [hvalIn, hok_bind] at hok
    let bodyEmpty : Game → Except String Game := fun g0 => do
      let (decls, steps) ← g0.collectDeclaredAttackers p #[] defender each planeswalkers
      let gPreTap := g0
      let mut g := g0.applyDeclaredEnlistPairs p enlistedPairs
      if !decls.isEmpty then
        let taggedDecls :=
          decls.map fun (eo, tgt) =>
            let otherDecl := decls.any (fun (eo', _) => eo'.id != eo.id)
            let otherLive := g.battlefield.any (fun x =>
              x.status.attacking && some x.id != eo.id)
            ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
        g := g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls
          (cause := some (.turnBased .declareAttackers)))
      applyDeclaredAttackerSteps gPreTap g p steps #[]
    have hbody : ∀ g0 : Game, bodyEmpty g0 = Except.ok (g0.applyDeclaredEnlistPairs p enlistedPairs) := by
      intro g0
      dsimp only [bodyEmpty]
      rw [collectDeclaredAttackers_empty]
      rfl
    have hbodyDef : (fun g : Game => do
        let (decls, steps) ← g.collectDeclaredAttackers p #[] defender each planeswalkers
        let gPreTap := g
        let mut g := g.applyDeclaredEnlistPairs p enlistedPairs
        if !decls.isEmpty then
          let taggedDecls :=
            decls.map fun (eo, tgt) =>
              let otherDecl := decls.any (fun (eo', _) => eo'.id != eo.id)
              let otherLive := g.battlefield.any (fun x =>
                x.status.attacking && some x.id != eo.id)
              ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
          g := g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls
            (cause := some (.turnBased .declareAttackers)))
        applyDeclaredAttackerSteps gPreTap g p steps #[]) = bodyEmpty := rfl
    rw [hbodyDef] at hok
    cases hwb : g.withBatchM (some (.turnBased .declareAttackers)) bodyEmpty with
    | error e => rw [hwb, herr_bind] at hok; cases hok
    | ok g1 =>
      rw [hwb, hok_bind] at hok
      rcases withBatchM_ok_elim g (some (.turnBased .declareAttackers)) bodyEmpty g1 hwb with ⟨gB, hB, hpostFn⟩
      rw [hbody (withBatchOpenState g (some (.turnBased .declareAttackers)) false)] at hB
      cases hB
      have hopen := withBatchOpenState_preserves g (some (.turnBased .declareAttackers)) false
      have henlist := applyDeclaredEnlistPairs_preserves_all (withBatchOpenState g (some (.turnBased .declareAttackers)) false) p enlistedPairs
      have hpost := hpostFn ((congrArg Prod.fst (henlist.2.trans hopen.2)).trans hqle)
      have h1 : CombatSlicePreserved g g1 ∧ batchMeta g1 = batchMeta g :=
        ⟨(hopen.1.trans henlist.1).trans hpost.1, (hpost.2.trans henlist.2).trans hopen.2⟩
      cases hpostVal : g1.validatePostDeclarationCombatRules p #[] with
      | error e => rw [hpostVal, herr_bind] at hok; cases hok
      | ok _ =>
        rw [hpostVal, hok_bind] at hok
        dsimp only [Bind.bind, Except.bind, pure, Except.pure, Array.foldl_empty, Array.isEmpty_empty, ↓reduceIte] at hok
        have htax : ¬((0 : Nat) > 0) := Nat.not_lt.mpr (Nat.le_refl 0)
        simp only [htax, ↓reduceIte] at hok
        let g2 := g1.logMsg s!"{g1.playerName p} does not attack"
        have h2 := logMsg_preserves_all g1 s!"{g1.playerName p} does not attack"
        have hqle2 : g2.queuedLinkedExile = #[] := (congrArg Prod.fst (h2.2.trans h1.2)).trans hqle
        let g3 := g2.fireNoctisDeclareAttackersTriggers
        have h3 := fireNoctisDeclareAttackersTriggers_preserves_all g2 hqle2
        let g4 := g3.change (.pending .none)
        have h4 := change_pending_preserves g3 .none
        have hstk4 : g4.stack = #[] :=
          (congrArg Prod.snd (h4.2.trans (h3.2.trans (h2.2.trans h1.2)))).trans hstk
        have hprompt : g4.promptTriggerTargetsIfNeeded = g4 :=
          promptTriggerTargetsIfNeeded_of_stack_empty g4 hstk4
        have h14 : CombatSlicePreserved g g4 := ((h1.1.trans h2.1).trans h3.1).trans h4.1
        have h5 := ensureControlOwner_preserves_all g4 p
        have h15 : CombatSlicePreserved g (g4.ensureControlOwner p) := h14.trans h5.1
        by_cases htasks : g4.tasks.isEmpty = true
        · simp only [g4, g3, g2, htasks, ↓reduceIte, hprompt] at hok
          by_cases hpne : (g4.pending != .none) = true
          · simp only [g4, g3, g2, hpne, ↓reduceIte, Except.ok.injEq] at hok
            exact ⟨g4.ensureControlOwner p, Or.inl hok.symm, h15, h15.preserves_hadAttackersThisCombat_false⟩
          · simp only [g4, g3, g2, hpne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
            exact ⟨g4.ensureControlOwner p, Or.inr hok.symm, h15, h15.preserves_hadAttackersThisCombat_false⟩
        · simp only [g4, g3, g2, htasks, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hok
          exact ⟨g4.ensureControlOwner p, Or.inr hok.symm, h15, h15.preserves_hadAttackersThisCombat_false⟩

/-- CR 508.8 / 508.1 (Real Empty Declaration Entry Point):
Whenever `declareAttackersWith` succeeds with `ids = #[]` (`exertAttackers = #[]`)
on a state with empty `queuedLinkedExile` and empty `stack`, it delegates directly
to `commitDeclaredAttackersWith`, satisfies `CombatSlicePreserved g gPreDrain`,
and leaves `hadAttackersThisCombat = false` when no creature entered attacking
earlier this combat. -/
theorem declareAttackersWith_empty_ok_preserves_hadAttackersThisCombat
    (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (gOut : Game)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hok : g.declareAttackersWith drain p #[] defender each planeswalkers #[] = Except.ok gOut) :
    ∃ gPreDrain : Game,
      (gOut = gPreDrain ∨ gOut = drain gPreDrain 0) ∧
      CombatSlicePreserved g gPreDrain ∧
      (g.hadAttackersThisCombat = false → gPreDrain.hadAttackersThisCombat = false) := by
  rw [declareAttackersWith_empty_eq_commit g drain p defender each planeswalkers #[]] at hok
  exact commitDeclaredAttackersWith_empty_ok_preserves_hadAttackersThisCombat g drain p defender each planeswalkers #[] gOut hqle hstk hok

/-- CR 508.8 / 508.1 / 702.154a (Real Non-Empty Attacker Declaration Runtime Path):
Whenever `commitDeclaredAttackersWith` succeeds with a non-empty `ids` array
(`ids.isEmpty = false`) and **arbitrary** (possibly non-empty) CR 702.154a
`enlistedPairs` on a state with empty `queuedLinkedExile` and empty `stack`, it
applies all Enlist pairs, records a non-empty `CombatEvent.attackersDeclared`
event, and reaches a pre-drain state `gPreDrain` preserving `step` and
`pendingExtraSteps` with
`gPreDrain.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`gPreDrain.hadAttackersThisCombat = true`. -/
theorem commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat
    (g : Game) (drain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[])
    (enlistedPairs : Array (ObjectId × ObjectId) := #[])
    (gOut : Game)
    (hne : ids.isEmpty = false)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hok : g.commitDeclaredAttackersWith drain p ids defender each planeswalkers exertAttackers enlistedPairs = Except.ok gOut) :
    ∃ gPreDrain : Game,
      (gOut = gPreDrain ∨ gOut = drain gPreDrain 0) ∧
      gPreDrain.step = g.step ∧
      gPreDrain.pendingExtraSteps = g.pendingExtraSteps ∧
      gPreDrain.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
      gPreDrain.hadAttackersThisCombat = true := by
  unfold commitDeclaredAttackersWith at hok
  by_cases hguard : (g.pending != .declareAttackers || g.priorityInstead g.activePlayer != p) = true
  · simp only [hguard, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hok
    cases hok
  · have hok_bind : ∀ {α β : Type} (a : α) (f : α → Except String β),
        (Bind.bind (Except.ok a) f) = f a := fun _ _ => rfl
    have herr_bind : ∀ {α β : Type} (e : String) (f : α → Except String β),
        (Bind.bind (Except.error e) f) = Except.error e := fun _ _ => rfl
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hok
    cases hvalIn : g.validateDeclaredAttackerInputs ids exertAttackers with
    | error e => rw [hvalIn, herr_bind] at hok; cases hok
    | ok _ =>
      rw [hvalIn, hok_bind] at hok
      let body : Game → Except String Game := fun g0 => do
        let (decls, steps) ← g0.collectDeclaredAttackers p ids defender each planeswalkers
        let gPreTap := g0
        let mut g := g0.applyDeclaredEnlistPairs p enlistedPairs
        if !decls.isEmpty then
          let taggedDecls :=
            decls.map fun (eo, tgt) =>
              let otherDecl := decls.any (fun (eo', _) => eo'.id != eo.id)
              let otherLive := g.battlefield.any (fun x =>
                x.status.attacking && some x.id != eo.id)
              ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
          g := g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls
            (cause := some (.turnBased .declareAttackers)))
        applyDeclaredAttackerSteps gPreTap g p steps exertAttackers
      have hbody_props : ∀ (g0 gB : Game), body g0 = Except.ok gB →
          gB.step = g0.step ∧ gB.pendingExtraSteps = g0.pendingExtraSteps ∧
          batchMeta gB = batchMeta g0 ∧
          gB.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true := by
        intro g0 gB hB
        dsimp only [body, Bind.bind, Except.bind] at hB
        cases hcol : g0.collectDeclaredAttackers p ids defender each planeswalkers with
        | error e => rw [hcol] at hB; cases hB
        | ok ds =>
          rw [hcol] at hB
          dsimp only at hB
          have hsz := (collectDeclaredAttackers_decls_size g0 p ids defender each planeswalkers ds.1 ds.2 hcol).1
          have hdNe : ds.1.isEmpty = false := by
            cases hde : ds.1.isEmpty with
            | false => rfl
            | true =>
              have h0 : ds.1.size = 0 := Array.isEmpty_iff_size_eq_zero.mp hde
              have hids0 : ids.size = 0 := by omega
              have hidsE : ids.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr hids0
              rw [hidsE] at hne; cases hne
          simp only [hdNe, Bool.not_false, ↓reduceIte] at hB
          let gEnl := g0.applyDeclaredEnlistPairs p enlistedPairs
          have henlist := applyDeclaredEnlistPairs_preserves_all g0 p enlistedPairs
          let taggedDecls :=
            ds.1.map fun (eo, tgt) =>
              let otherDecl := ds.1.any (fun (eo', _) => eo'.id != eo.id)
              let otherLive := gEnl.battlefield.any (fun x =>
                x.status.attacking && some x.id != eo.id)
              ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
          have htagNe : taggedDecls.isEmpty = false := by
            cases ht : taggedDecls.isEmpty with
            | false => rfl
            | true =>
              have h0 : taggedDecls.size = 0 := Array.isEmpty_iff_size_eq_zero.mp ht
              simp only [taggedDecls, Array.size_map] at h0
              have hde : ds.1.isEmpty = true := Array.isEmpty_iff_size_eq_zero.mpr h0
              rw [hde] at hdNe; cases hdNe
          let gDecl := gEnl.record (GameEvent.attackersDeclared gEnl.turnNumber p taggedDecls (cause := some (.turnBased .declareAttackers)))
          have hRecSlice : gDecl.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true :=
            (record_attackersDeclared_makes_hadAttackersThisCombat gEnl p taggedDecls (some (.turnBased .declareAttackers)) htagNe).1
          have hRecCore := record_attackersDeclared_core gEnl p taggedDecls (some (.turnBased .declareAttackers))
          have hSteps := applyDeclaredAttackerSteps_preserves_all g0 gDecl p ds.2 exertAttackers gB hB
          exact ⟨(hSteps.1.step_eq.trans hRecCore.1).trans henlist.1.step_eq,
                 (hSteps.1.extraSteps_eq.trans hRecCore.2.1).trans henlist.1.extraSteps_eq,
                 (hSteps.2.trans hRecCore.2.2).trans henlist.2,
                 hSteps.1.toSliceTruePreserved.preserves_slice_any_true hRecSlice⟩
      have hbodyDef : (fun g : Game => do
          let (decls, steps) ← g.collectDeclaredAttackers p ids defender each planeswalkers
          let gPreTap := g
          let mut g := g.applyDeclaredEnlistPairs p enlistedPairs
          if !decls.isEmpty then
            let taggedDecls :=
              decls.map fun (eo, tgt) =>
                let otherDecl := decls.any (fun (eo', _) => eo'.id != eo.id)
                let otherLive := g.battlefield.any (fun x =>
                  x.status.attacking && some x.id != eo.id)
                ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
            g := g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls
              (cause := some (.turnBased .declareAttackers)))
          applyDeclaredAttackerSteps gPreTap g p steps exertAttackers) = body := rfl
      rw [hbodyDef] at hok
      cases hwb : g.withBatchM (some (.turnBased .declareAttackers)) body with
      | error e => rw [hwb, herr_bind] at hok; cases hok
      | ok g1 =>
        rw [hwb, hok_bind] at hok
        rcases withBatchM_ok_elim g (some (.turnBased .declareAttackers)) body g1 hwb with ⟨gB, hB, hpostFn⟩
        have hopen := withBatchOpenState_preserves g (some (.turnBased .declareAttackers)) false
        have hBp := hbody_props (withBatchOpenState g (some (.turnBased .declareAttackers)) false) gB hB
        have hpost := hpostFn ((congrArg Prod.fst (hBp.2.2.1.trans hopen.2)).trans hqle)
        have hg1Props : g1.step = g.step ∧ g1.pendingExtraSteps = g.pendingExtraSteps ∧
            batchMeta g1 = batchMeta g ∧
            g1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true :=
          ⟨(hpost.1.step_eq.trans hBp.1).trans hopen.1.step_eq,
           (hpost.1.extraSteps_eq.trans hBp.2.1).trans hopen.1.extraSteps_eq,
           (hpost.2.trans hBp.2.2.1).trans hopen.2,
           hpost.1.toSliceTruePreserved.preserves_slice_any_true hBp.2.2.2⟩
        cases hpostVal : g1.validatePostDeclarationCombatRules p ids with
        | error e => rw [hpostVal, herr_bind] at hok; cases hok
        | ok _ =>
          rw [hpostVal, hok_bind] at hok
          dsimp only [Bind.bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hok
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hok
          -- Handle both `tax > 0` and `tax = 0` uniformly
          have hAfterTax : ∀ (g2 : Game),
              CombatSlicePreserved g1 g2 → batchMeta g2 = batchMeta g1 →
              (let g3 := g2.fireNoctisDeclareAttackersTriggers.change (.pending .none)
               (if g3.tasks.isEmpty then
                 let g3 := g3.promptTriggerTargetsIfNeeded
                 if g3.pending != .none then (Except.ok (g3.ensureControlOwner p) : Except String Game)
                 else Except.ok (drain (g3.ensureControlOwner p) 0)
                else Except.ok (drain (g3.ensureControlOwner p) 0)) = Except.ok gOut) →
              ∃ gPreDrain : Game,
                (gOut = gPreDrain ∨ gOut = drain gPreDrain 0) ∧
                gPreDrain.step = g.step ∧
                gPreDrain.pendingExtraSteps = g.pendingExtraSteps ∧
                gPreDrain.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
                gPreDrain.hadAttackersThisCombat = true := by
            intro g2 h12 h12bm hRest
            have hqle2 : g2.queuedLinkedExile = #[] := (congrArg Prod.fst (h12bm.trans hg1Props.2.2.1)).trans hqle
            let g3a := g2.fireNoctisDeclareAttackersTriggers
            have h3a := fireNoctisDeclareAttackersTriggers_preserves_all g2 hqle2
            let g3 := g3a.change (.pending .none)
            have h3b := change_pending_preserves g3a .none
            have h13 : CombatSlicePreserved g1 g3 := (h12.trans h3a.1).trans h3b.1
            have hstk3 : g3.stack = #[] :=
              (congrArg Prod.snd (h3b.2.trans (h3a.2.trans (h12bm.trans hg1Props.2.2.1)))).trans hstk
            have hprompt : g3.promptTriggerTargetsIfNeeded = g3 :=
              promptTriggerTargetsIfNeeded_of_stack_empty g3 hstk3
            have h4 := ensureControlOwner_preserves_all g3 p
            have h14 : CombatSlicePreserved g1 (g3.ensureControlOwner p) := h13.trans h4.1
            have hPreStep : (g3.ensureControlOwner p).step = g.step := h14.step_eq.trans hg1Props.1
            have hPreExtra : (g3.ensureControlOwner p).pendingExtraSteps = g.pendingExtraSteps := h14.extraSteps_eq.trans hg1Props.2.1
            have hPreSlice : (g3.ensureControlOwner p).currentCombatEventSlice.any isAttackerEnteredCombatEvent = true :=
              h14.toSliceTruePreserved.preserves_slice_any_true hg1Props.2.2.2
            have hPreHad : (g3.ensureControlOwner p).hadAttackersThisCombat = true :=
              h14.preserves_hadAttackersThisCombat_of_slice_any hg1Props.2.2.2
            by_cases htasks : g3.tasks.isEmpty = true
            · simp only [g3, g3a, htasks, ↓reduceIte, hprompt] at hRest
              by_cases hpne : (g3.pending != .none) = true
              · simp only [g3, g3a, hpne, ↓reduceIte, Except.ok.injEq] at hRest
                exact ⟨g3.ensureControlOwner p, Or.inl hRest.symm, hPreStep, hPreExtra, hPreSlice, hPreHad⟩
              · simp only [g3, g3a, hpne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hRest
                exact ⟨g3.ensureControlOwner p, Or.inr hRest.symm, hPreStep, hPreExtra, hPreSlice, hPreHad⟩
            · simp only [g3, g3a, htasks, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hRest
              exact ⟨g3.ensureControlOwner p, Or.inr hRest.symm, hPreStep, hPreExtra, hPreSlice, hPreHad⟩
          split at hok
          · split at hok
            · cases hok
            · split at hok
              · cases hok
              · rename_i gPaid hpay
                have hp := payCost_generic_preserves_all g1 p _ gPaid hpay
                have hlogStep : ∀ (msg : String),
                    (let g2 := gPaid.logMsg msg
                     let g3 := g2.fireNoctisDeclareAttackersTriggers.change (.pending .none)
                     if g3.tasks.isEmpty then
                       let g3 := g3.promptTriggerTargetsIfNeeded
                       if g3.pending != .none then (Except.ok (g3.ensureControlOwner p) : Except String Game)
                       else Except.ok (drain (g3.ensureControlOwner p) 0)
                     else Except.ok (drain (g3.ensureControlOwner p) 0)) = Except.ok gOut →
                    ∃ gPreDrain : Game,
                      (gOut = gPreDrain ∨ gOut = drain gPreDrain 0) ∧
                      gPreDrain.step = g.step ∧
                      gPreDrain.pendingExtraSteps = g.pendingExtraSteps ∧
                      gPreDrain.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
                      gPreDrain.hadAttackersThisCombat = true := by
                  intro msg hmsg
                  have hl := logMsg_preserves_all gPaid msg
                  exact hAfterTax (gPaid.logMsg msg) (hp.1.trans hl.1) (hl.2.trans hp.2) hmsg
                exact hlogStep _ hok
          · exact hAfterTax g1 (CombatSlicePreserved.refl g1) rfl hok

/-- CR 508.8 / 508.1 (Real Non-Empty Declaration Entry Point):
When `declareAttackersWith` succeeds with a non-empty `ids` array and does not
open a CR 702.154a Enlist choice (no enlist slots or no legal enlist candidates),
it delegates to `commitDeclaredAttackersWith` and reaches a pre-drain state with
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`hadAttackersThisCombat = true`. -/
theorem declareAttackersWith_nonempty_ok_noEnlist_makes_hadAttackersThisCombat
    (g : Game) (drain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[])
    (gOut : Game)
    (hne : ids.isEmpty = false)
    (hnoEnlist :
      (ids.foldl (fun acc id =>
        match g.findObject? id with
        | some o =>
          let cnt := ((g.currentKeywords o).filter (· == .simple (.mechanic .enlist))).size
          acc ++ Array.replicate cnt id
        | none => acc) #[]).isEmpty = true ∨
      (g.legalEnlistCandidates p ids #[]).isEmpty = true)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hok : g.declareAttackersWith drain p ids defender each planeswalkers exertAttackers = Except.ok gOut) :
    ∃ gPreDrain : Game,
      (gOut = gPreDrain ∨ gOut = drain gPreDrain 0) ∧
      gPreDrain.step = g.step ∧
      gPreDrain.pendingExtraSteps = g.pendingExtraSteps ∧
      gPreDrain.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
      gPreDrain.hadAttackersThisCombat = true := by
  unfold declareAttackersWith at hok
  let slots : Array ObjectId := ids.foldl (fun acc id =>
    match g.findObject? id with
    | some o =>
      let cnt := ((g.currentKeywords o).filter (· == .simple (.mechanic .enlist))).size
      acc ++ Array.replicate cnt id
    | none => acc) #[]
  rcases hnoEnlist with hslot | hcand
  · have hslot' : slots.isEmpty = true := hslot
    change (do
      if !slots.isEmpty then
        let cands := g.legalEnlistCandidates p ids #[]
        if !cands.isEmpty then
          let _ ← g.commitDeclaredAttackersWith (fun g _ => g) p ids defender each planeswalkers exertAttackers #[]
          match slots[0]? with
          | some firstAtk =>
            let restSlots := slots.extract 1 slots.size
            let atkName := (g.findObject? firstAtk).map g.name |>.getD "attacking creature"
            return g.beginResolutionChoice p
              (.chooseObjects {
                candidates := cands
                prompt := s!"may tap a creature to enlist with {atkName} (choose <id>), or decline"
                policy := .range 0 1 true
                defaultPick := .decline
                action := .enlistCreature firstAtk restSlots #[] p ids defender each planeswalkers exertAttackers
                liveZone? := some .battlefield
                requireUntapped := true
              })
              s!"{g.playerName p} may enlist a creature with {atkName} (CR 702.154a)"
          | none => pure ()
      g.commitDeclaredAttackersWith drain p ids defender each planeswalkers exertAttackers #[]) = Except.ok gOut at hok
    simp only [hslot', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
    exact commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat g drain p ids defender each planeswalkers exertAttackers #[] gOut hne hqle hstk hok
  · change (do
      if !slots.isEmpty then
        let cands := g.legalEnlistCandidates p ids #[]
        if !cands.isEmpty then
          let _ ← g.commitDeclaredAttackersWith (fun g _ => g) p ids defender each planeswalkers exertAttackers #[]
          match slots[0]? with
          | some firstAtk =>
            let restSlots := slots.extract 1 slots.size
            let atkName := (g.findObject? firstAtk).map g.name |>.getD "attacking creature"
            return g.beginResolutionChoice p
              (.chooseObjects {
                candidates := cands
                prompt := s!"may tap a creature to enlist with {atkName} (choose <id>), or decline"
                policy := .range 0 1 true
                defaultPick := .decline
                action := .enlistCreature firstAtk restSlots #[] p ids defender each planeswalkers exertAttackers
                liveZone? := some .battlefield
                requireUntapped := true
              })
              s!"{g.playerName p} may enlist a creature with {atkName} (CR 702.154a)"
          | none => pure ()
      g.commitDeclaredAttackersWith drain p ids defender each planeswalkers exertAttackers #[]) = Except.ok gOut at hok
    cases hs : slots.isEmpty with
    | true =>
      simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
      exact commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat g drain p ids defender each planeswalkers exertAttackers #[] gOut hne hqle hstk hok
    | false =>
      simp only [hs, Bool.not_false, ↓reduceIte, hcand, Bool.not_true, Bool.false_eq_true] at hok
      exact commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat g drain p ids defender each planeswalkers exertAttackers #[] gOut hne hqle hstk hok

/-- CR 508.8 / 702.154a (Post-Enlist Runtime Completion Path — `BoolAndObjects.lean`):
Completing the final CR 702.154a Enlist choice via `answerChooseObjects` — either by
declining (carrying arbitrary `enlistedPairs`, possibly non-empty from earlier Enlist
slots) or by picking a legal untapped battlefield creature `enlId` (producing the
guaranteed non-empty `enlistedPairs.push (attackerId, enlId)`) — restores
`Pending.declareAttackers`, delegates directly to
`commitDeclaredAttackersWith trampolineDrain`, and reaches a pre-drain state
`gPreDrain` preserving `step` and `pendingExtraSteps` with
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`hadAttackersThisCombat = true`. -/
theorem answerChooseObjects_enlistCreature_final_ok_makes_hadAttackersThisCombat
    (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (attackerId : ObjectId) (remainingAttackers : Array ObjectId)
    (enlistedPairs : Array (ObjectId × ObjectId)) (declarer : PlayerId)
    (allIds : Array ObjectId) (defender : Option PlayerId)
    (each : Array (Option PlayerId)) (planeswalkers : Array (Option ObjectId))
    (exertAttackers : Array ObjectId) (answer : ChoiceAnswer) (gOut : Game)
    (hact : spec.action = .enlistCreature attackerId remainingAttackers enlistedPairs
      declarer allIds defender each planeswalkers exertAttackers)
    (hpol : spec.policy = .range 0 1 true)
    (hne : allIds.isEmpty = false)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hanswer :
      (answer = .decline ∧
        (remainingAttackers[0]? = none ∨
          (g.legalEnlistCandidates declarer allIds (enlistedPairs.map Prod.snd)).isEmpty = true)) ∨
      (∃ (enlId : ObjectId) (enlObj : GameObject),
        answer = .objects #[enlId] ∧
        spec.liveZone? = some .battlefield ∧
        spec.requireUntapped = true ∧
        spec.distinctPowers = false ∧
        spec.distinctManaValues = false ∧
        spec.minCardTypes? = none ∧
        spec.shareLandType = false ∧
        spec.candidates.contains enlId = true ∧
        g.findObject? enlId = some enlObj ∧
        enlObj.isOnBattlefield = true ∧
        enlObj.status.tapped = false ∧
        (remainingAttackers[0]? = none ∨
          (g.legalEnlistCandidates declarer allIds
            ((enlistedPairs.push (attackerId, enlId)).map Prod.snd)).isEmpty = true)))
    (hok : g.answerChooseObjects p resolvingForObj spec answer = Except.ok gOut) :
    ∃ gPreDrain : Game,
      (gOut = gPreDrain ∨ gOut = trampolineDrain gPreDrain 0) ∧
      gPreDrain.step = g.step ∧
      gPreDrain.pendingExtraSteps = g.pendingExtraSteps ∧
      gPreDrain.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
      gPreDrain.hadAttackersThisCombat = true := by
  have hpend := change_pending_preserves g .declareAttackers
  have hqle1 : (g.change (.pending .declareAttackers)).queuedLinkedExile = #[] :=
    (congrArg Prod.fst hpend.2).trans hqle
  have hstk1 : (g.change (.pending .declareAttackers)).stack = #[] :=
    (congrArg Prod.snd hpend.2).trans hstk
  rcases hanswer with ⟨rfl, hfin⟩ | ⟨enlId, enlObj, rfl, hlive, huntap, hdp, hdmv, hmct, hslt, hcand, hfind, hbf, htap, hfin⟩
  · rw [answerChooseObjects_enlistCreature_final_decline g p resolvingForObj spec attackerId
      remainingAttackers enlistedPairs declarer allIds defender each planeswalkers exertAttackers
      hact hpol hfin] at hok
    rcases commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat
        (g.change (.pending .declareAttackers)) trampolineDrain declarer allIds defender each
        planeswalkers exertAttackers enlistedPairs gOut hne hqle1 hstk1 hok with
      ⟨gPre, hEq, hStep, hExtra, hSlice, hHad⟩
    exact ⟨gPre, hEq, hStep.trans hpend.1.step_eq, hExtra.trans hpend.1.extraSteps_eq, hSlice, hHad⟩
  · rw [answerChooseObjects_enlistCreature_final_pick g p resolvingForObj spec attackerId
      remainingAttackers enlistedPairs declarer allIds defender each planeswalkers exertAttackers
      enlId enlObj hact hpol hlive huntap hdp hdmv hmct hslt hcand hfind hbf htap hfin] at hok
    rcases commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat
        (g.change (.pending .declareAttackers)) trampolineDrain declarer allIds defender each
        planeswalkers exertAttackers (enlistedPairs.push (attackerId, enlId)) gOut hne hqle1 hstk1 hok with
      ⟨gPre, hEq, hStep, hExtra, hSlice, hHad⟩
    exact ⟨gPre, hEq, hStep.trans hpend.1.step_eq, hExtra.trans hpend.1.extraSteps_eq, hSlice, hHad⟩

/-- CR 508.8 / 508.4 (Runtime Put-Onto-Battlefield-Attacking Path 1 — `TriggerMatch/Batch.lean`):
Calling `Game.markAttacking g id target cause` on a live object `id` whenever a
legal attack target resolves (`tgt? = some tgt`) records `GameEvent.becameAttacking`
and guarantees `currentCombatEventSlice.any isAttackerEnteredCombatEvent = true`
and `hadAttackersThisCombat = true`. -/
theorem markAttacking_makes_hadAttackersThisCombat (g : Game) (id : ObjectId)
    (target : Option AttackTarget) (cause : Option EventCause)
    (o : GameObject) (tgt : AttackTarget)
    (hfind : g.findObject? id = some o)
    (htgt :
      let ctrl := (g.controllerOf o).getD g.activePlayer
      (match target with
       | some (.player p) =>
         if g.stillInGame p then some (.player p)
         else (g.defaultAttackOpponent? ctrl).map .player
       | some (.planeswalker pwId) =>
         if (g.findObject? pwId).any (fun pw => pw.isOnBattlefield && g.isPlaneswalker pw) then
           some (.planeswalker pwId)
         else (g.defaultAttackOpponent? ctrl).map .player
       | some (.battle bId) =>
         if (g.findObject? bId).any (·.isOnBattlefield) then some (.battle bId)
         else (g.defaultAttackOpponent? ctrl).map .player
       | none => (g.defaultAttackOpponent? ctrl).map .player) = some tgt) :
    let g' := g.markAttacking id target cause
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  dsimp only at htgt ⊢
  unfold markAttacking
  rw [hfind]
  dsimp only
  have hstep : ∀ (tgt? : Option AttackTarget), tgt? = some tgt →
      let g' := match tgt? with
        | none => g
        | some t =>
          let effCause :=
            g.resolveOptionalCause cause (fallbackSrc := some id)
              (defaultCause := .turnBased .declareAttackers)
          let othersAttacking :=
            g.battlefield.any fun x => x.id != o.id && x.status.attacking
          let snap :=
            { g.snapshot o with
              attacking := true
              attackingTarget := some t
              attackingAlone := !othersAttacking }
          g.record (GameEvent.becameAttacking g.turnNumber snap t (cause := effCause))
      g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
      g'.hadAttackersThisCombat = true := by
    intro tgt? h; rw [h]
    exact record_becameAttacking_makes_hadAttackersThisCombat g _ tgt _
  exact hstep _ htgt

/-- CR 508.8 / 508.4 (Shared Entering-Attacking Helper — `TriggerMatch/Batch.lean`):
Calling `Game.recordEnteredAttackingIfNeeded g (some tgt) newId cause` when `newId`
is currently on the battlefield records `GameEvent.becameAttacking` and guarantees
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`hadAttackersThisCombat = true`. -/
theorem recordEnteredAttackingIfNeeded_makes_hadAttackersThisCombat (g : Game)
    (tgt : AttackTarget) (newId : ObjectId) (cause : EventCause)
    (curObj : GameObject)
    (hfind : g.findObject? newId = some curObj)
    (hbf : curObj.isOnBattlefield = true) :
    let g' := g.recordEnteredAttackingIfNeeded (some tgt) newId cause
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  dsimp only
  unfold recordEnteredAttackingIfNeeded
  rw [hfind]
  simp only [hbf, ↓reduceIte]
  exact record_becameAttacking_makes_hadAttackersThisCombat g _ tgt cause

/-- CR 508.8 / 508.4 (Runtime Put-Onto-Battlefield-Attacking Path 2 — `Movement.lean`):
In `finishMovePostRecord`, when a creature moves onto `.battlefield` with
`fresh.status.attackingTarget = some tgt` and arrives on the battlefield
(`g.findObject? fresh.id = some curObj`, `curObj.isOnBattlefield = true`),
`finishMoveArrivalBecameAttacking` preserves the arriving object across any
stack-spell characteristic-effect retargeting, records `GameEvent.becameAttacking`,
and guarantees `currentCombatEventSlice.any isAttackerEnteredCombatEvent = true`
and `hadAttackersThisCombat = true`. -/
theorem finishMoveArrivalBecameAttacking_makes_hadAttackersThisCombat
    (preMove g : Game) (old fresh : GameObject) (baseHappenedCause : EventCause)
    (verb : Option ZoneVerb := none)
    (tgt : AttackTarget) (curObj : GameObject)
    (hatkTgt : fresh.status.attackingTarget = some tgt)
    (hfind : g.findObject? fresh.id = some curObj)
    (hbf : curObj.isOnBattlefield = true) :
    let g' := finishMoveArrivalBecameAttacking preMove g old fresh .battlefield baseHappenedCause verb
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  have hretargetBf : ∀ (st : Game) (eid : EffectId) (spec : ContinuousEffectSpec),
      (∃ o, st.findObject? fresh.id = some o ∧ o.isOnBattlefield = true) →
      (∃ o, (st.change (.retargetEffect eid spec)).findObject? fresh.id = some o ∧ o.isOnBattlefield = true) := by
    intro st eid spec ⟨o, hfo, hbo⟩
    let ev := GameEvent.engine st.turnNumber (.retargetEffect eid spec)
    have hchg : st.change (.retargetEffect eid spec) = (st.pushEvent ev).applyChange (.engine (.retargetEffect eid spec)) (some st.events.size) := rfl
    have hcore := applyChange_engine_combatCoreFields (st.pushEvent ev) (.retargetEffect eid spec) (some st.events.size)
    have hpe := pushEvent_combatCoreFields st ev
    have hidx : objIndexSig (st.change (.retargetEffect eid spec)).stateIndex = objIndexSig st.stateIndex := by
      rw [hchg]
      have h1 := congrArg CombatCoreFields.idxSig hcore
      dsimp only [combatCoreFields, applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange] at h1
      exact h1.trans (congrArg CombatCoreFields.idxSig hpe)
    have hsig : (st.change (.retargetEffect eid spec)).objects.map objCombatSig = st.objects.map objCombatSig := by
      rw [hchg]
      have h1 := congrArg CombatCoreFields.combatSig hcore
      dsimp only [combatCoreFields, applyEngineChange, applyQueueLogPfeChange, applyQueueLogChange] at h1
      exact h1.trans (congrArg CombatCoreFields.combatSig hpe)
    have hsz : (st.change (.retargetEffect eid spec)).objects.size = st.objects.size := by
      have h := congrArg Array.size hsig
      simp only [Array.size_map] at h
      exact h
    have hsigAt : ∀ (k : Nat) (hk : k < (st.change (.retargetEffect eid spec)).objects.size),
        objCombatSig ((st.change (.retargetEffect eid spec)).objects[k]'hk) =
        objCombatSig (st.objects[k]'(hsz ▸ hk)) := by
      intro k hk
      have h1 : ((st.change (.retargetEffect eid spec)).objects.map objCombatSig)[k]'(by simp [hk]) =
          (st.objects.map objCombatSig)[k]'(by simp [hsz ▸ hk]) := by
        simp only [hsig]
      simpa only [Array.getElem_map] using h1
    have hfidx : (st.change (.retargetEffect eid spec)).findObjectIdx? fresh.id = st.findObjectIdx? fresh.id :=
      findObjectIdx?_eq_of_same_objIdx_and_ids
        (congrArg Prod.fst hidx) (congrArg (fun x => x.2.1) hidx) (congrArg (fun x => x.2.2.1) hidx)
        hsz (fun k hk => congrArg Prod.fst (hsigAt k hk)) fresh.id
    unfold findObject? at hfo ⊢
    rw [hfidx]
    cases hfi : st.findObjectIdx? fresh.id with
    | none => rw [hfi] at hfo; cases hfo
    | some idx =>
      rw [hfi] at hfo
      dsimp only [Option.bind] at hfo ⊢
      have hlt : idx < st.objects.size := st.findObjectIdx?_lt fresh.id idx hfi
      have hlt' : idx < (st.change (.retargetEffect eid spec)).objects.size := hsz.symm ▸ hlt
      simp only [Array.getElem?_eq_getElem hlt] at hfo
      simp only [Array.getElem?_eq_getElem hlt']
      cases hfo
      have hsk := hsigAt idx hlt'
      have hzone : ((st.change (.retargetEffect eid spec)).objects[idx]'hlt').zone = (st.objects[idx]'hlt).zone :=
        congrArg (fun x => x.2.1) hsk
      have hph : ((st.change (.retargetEffect eid spec)).objects[idx]'hlt').status.phasedOut = (st.objects[idx]'hlt).status.phasedOut :=
        congrArg (fun x => x.2.2.1) hsk
      refine ⟨(st.change (.retargetEffect eid spec)).objects[idx]'hlt', rfl, ?_⟩
      unfold GameObject.isOnBattlefield at hbo ⊢
      rw [hzone, hph]; exact hbo
  have hfoldBf : ∀ (effs : Array (EffectId × ContinuousEffectSpec)) (st : Game),
      (∃ o, st.findObject? fresh.id = some o ∧ o.isOnBattlefield = true) →
      (∃ o, (effs.foldl (fun acc (oldEid, eff) =>
        match eff with
        | .layered (.objects ids) le dur =>
          if isStackTransferableCharEffect le && ids.contains old.id && preMove.durationActive dur then
            let nextDur :=
              match dur with
              | .whileInZone sid .stack => if sid == old.id then .indefinite else dur
              | other => other
            let nextIds := ids.map (fun id => if id == old.id then fresh.id else id)
            acc.change (.retargetEffect oldEid (.layered (.objects nextIds) le nextDur))
          else acc
        | _ => acc) st).findObject? fresh.id = some o ∧ o.isOnBattlefield = true) := by
    intro effs st h0
    rw [← Array.foldl_toList]
    generalize effs.toList = ls
    induction ls generalizing st with
    | nil => exact h0
    | cons pair rest ih =>
      simp only [List.foldl_cons]
      apply ih
      cases pair.2 with
      | layered sc le dur =>
        cases sc with
        | objects ids =>
          dsimp only; split
          · exact hretargetBf st pair.1 _ h0
          · exact h0
        | _ => exact h0
      | _ => exact h0
  dsimp only
  unfold finishMoveArrivalBecameAttacking
  have hdest : (Zone.battlefield == Zone.battlefield) = true := rfl
  simp only [hdest, Bool.true_and, ↓reduceIte, hatkTgt]
  have hbf1 :
      ∃ o, (if old.zone == .stack && verb != some .counter && (g.findObject? fresh.id).any (·.isOnBattlefield) then
         g.activeEffects.foldl (fun acc (oldEid, eff) =>
           match eff with
           | .layered (.objects ids) le dur =>
             if isStackTransferableCharEffect le && ids.contains old.id && preMove.durationActive dur then
               let nextDur :=
                 match dur with
                 | .whileInZone sid .stack => if sid == old.id then .indefinite else dur
                 | other => other
               let nextIds := ids.map (fun id => if id == old.id then fresh.id else id)
               acc.change (.retargetEffect oldEid (.layered (.objects nextIds) le nextDur))
             else acc
           | _ => acc) g
       else g).findObject? fresh.id = some o ∧ o.isOnBattlefield = true := by
    split
    · exact hfoldBf g.activeEffects g ⟨curObj, hfind, hbf⟩
    · exact ⟨curObj, hfind, hbf⟩
  rcases hbf1 with ⟨curObj', hfind1, hbf1'⟩
  exact recordEnteredAttackingIfNeeded_makes_hadAttackersThisCombat _ tgt fresh.id baseHappenedCause curObj' hfind1 hbf1'

private theorem record_zoneCreated_sliceTruePreserved (g : Game) (p : PlayerId)
    (eo : EventObject) (cause : EventCause) :
    CombatSliceTruePreserved g (g.record (GameEvent.created g.turnNumber p eo cause)) ∧
    batchMeta (g.record (GameEvent.created g.turnNumber p eo cause)) = batchMeta g := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      CombatSliceTruePreserved st (st.applySingleRulesEventInBatch bid (GameEvent.created st.turnNumber p eo cause)).1 ∧
      batchMeta (st.applySingleRulesEventInBatch bid (GameEvent.created st.turnNumber p eo cause)).1 = batchMeta st := by
    intro st bid
    unfold applySingleRulesEventInBatch GameEvent.created
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join cause
    let obj' : EventObject := if eo.id.isNone then { eo with id := some ⟨st.nextObjectId⟩ } else eo
    let ev' : GameEvent := .rules st.turnNumber (.zone (.created obj' p)) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hzc : ∀ (s : Game) (evIdx? : Option Nat),
        (s.applyZoneCreatedEvent obj' p evIdx?).turnNumber = s.turnNumber ∧
        (s.applyZoneCreatedEvent obj' p evIdx?).events = s.events ∧
        batchMeta (s.applyZoneCreatedEvent obj' p evIdx?) = batchMeta s := by
      intro s evIdx?
      unfold applyZoneCreatedEvent
      dsimp only
      have hput : ∀ (s0 : Game) (o : GameObject),
          (s0.putObject o).turnNumber = s0.turnNumber ∧
          (s0.putObject o).events = s0.events ∧
          batchMeta (s0.putObject o) = batchMeta s0 := by
        intro s0 o; unfold putObject
        have hm : ∀ (s1 : Game) (hcnt : s1.stateIndex.objCount = s1.objects.size),
            let r := match h : s1.findObjectIdx? o.id with
              | some i =>
                have hi : i < s1.objects.size := s1.findObjectIdx?_lt o.id i h
                let oldObj := s1.objects[i]
                { s1 with objects := s1.objects.set i o hi, stateIndex := s1.stateIndex.recordReplace oldObj o i }
              | none =>
                let idx := s1.objects.size
                { s1 with objects := s1.objects.push o, stateIndex := s1.stateIndex.recordInsert o idx hcnt.symm }
            r.turnNumber = s1.turnNumber ∧ r.events = s1.events ∧ batchMeta r = batchMeta s1 := by
          intro s1 hcnt
          dsimp only
          split <;> exact ⟨rfl, rfl, rfl⟩
        have hs1 := hm (if s0.stateIndex.objCount == s0.objects.size then s0 else { s0 with stateIndex := s0.stateIndex.rebuildObjects s0.objects }) (by
          split
          · rename_i h; exact beq_iff_eq.mp h
          · exact StateIndex.rebuildObjects_objCount _ _)
        have hs0 : (if s0.stateIndex.objCount == s0.objects.size then s0 else { s0 with stateIndex := s0.stateIndex.rebuildObjects s0.objects }).turnNumber = s0.turnNumber ∧
            (if s0.stateIndex.objCount == s0.objects.size then s0 else { s0 with stateIndex := s0.stateIndex.rebuildObjects s0.objects }).events = s0.events ∧
            batchMeta (if s0.stateIndex.objCount == s0.objects.size then s0 else { s0 with stateIndex := s0.stateIndex.rebuildObjects s0.objects }) = batchMeta s0 := by
          split <;> exact ⟨rfl, rfl, rfl⟩
        exact ⟨hs1.1.trans hs0.1, hs1.2.1.trans hs0.2.1, hs1.2.2.trans hs0.2.2⟩
      have hmodP : ∀ (s0 : Game) (pl : PlayerId) (f : Player → Player),
          (s0.modifyPlayer pl f).turnNumber = s0.turnNumber ∧
          (s0.modifyPlayer pl f).events = s0.events ∧
          batchMeta (s0.modifyPlayer pl f) = batchMeta s0 := by
        intro s0 pl f; unfold modifyPlayer; split <;> exact ⟨rfl, rfl, rfl⟩
      have hins : ∀ (s0 : Game) (oid : ObjectId) (z : Zone),
          (s0.insertIntoZoneList oid z).turnNumber = s0.turnNumber ∧
          (s0.insertIntoZoneList oid z).events = s0.events ∧
          batchMeta (s0.insertIntoZoneList oid z) = batchMeta s0 := by
        intro s0 oid z
        unfold insertIntoZoneList
        cases z with
        | hand pl => exact hmodP s0 pl _
        | graveyard pl => exact hmodP s0 pl _
        | library pl => exact hmodP s0 pl _
        | _ => exact ⟨rfl, rfl, rfl⟩
      have hboth : ∀ (o : GameObject) (nid ts' : Nat) (oid : ObjectId) (z : Zone),
          let s1 := s.putObject o
          let s2 := { s1 with nextObjectId := max s1.nextObjectId nid, timestamp := max s1.timestamp ts' }
          (s2.insertIntoZoneList oid z).turnNumber = s.turnNumber ∧
          (s2.insertIntoZoneList oid z).events = s.events ∧
          batchMeta (s2.insertIntoZoneList oid z) = batchMeta s := by
        intro o nid ts' oid z
        have hp := hput s o
        have hi := hins { s.putObject o with nextObjectId := max (s.putObject o).nextObjectId nid, timestamp := max (s.putObject o).timestamp ts' } oid z
        exact ⟨hi.1.trans hp.1, hi.2.1.trans hp.2.1, hi.2.2.trans hp.2.2⟩
      exact hboth _ _ _ _ _
    have hturn : (st1.applyChange (.rules (.zone (.created obj' p))) (some st.events.size)).turnNumber = st.turnNumber := by
      have h1 := applyChange_proj_nas (·.turnNumber) (fun _ _ _ _ _ _ _ _ _ => rfl) st1 (.rules (.zone (.created obj' p))) (some st.events.size)
      rw [h1]; exact (hzc st1 (some st.events.size)).1
    have hevs : (st1.applyChange (.rules (.zone (.created obj' p))) (some st.events.size)).events = st.events.push ev' := by
      have h1 := applyChange_proj_nas (·.events) (fun _ _ _ _ _ _ _ _ _ => rfl) st1 (.rules (.zone (.created obj' p))) (some st.events.size)
      rw [h1]; exact (hzc st1 (some st.events.size)).2.1
    have hbm : batchMeta (st1.applyChange (.rules (.zone (.created obj' p))) (some st.events.size)) = batchMeta st := by
      rw [applyChange_rules_batchMeta]; exact (hzc st1 (some st.events.size)).2.2
    have htp : CombatSliceTruePreserved st (st1.applyChange (.rules (.zone (.created obj' p))) (some st.events.size)) :=
      { turn_eq := hturn
        events_size_le := by rw [hevs, Array.size_push]; omega
        events_prefix := fun i hi => by simp only [hevs, Array.getElem_push_lt hi]
        events_suffix_no_boundary := fun i hi hge => by
          have hieq : i = st.events.size := by rw [hevs, Array.size_push] at hi; omega
          subst hieq
          simp only [hevs, Array.getElem_push_eq]
          exact ⟨by unfold isCombatPhaseBoundaryEvent; exact Bool.and_false _,
                 by unfold isDeclareAttackersStepBeganEvent; exact Bool.and_false _⟩ }
    have hrEq : (if eo.id.isNone then
          let newId : ObjectId := ⟨st.nextObjectId⟩
          RulesEvent.zone (.created { eo with id := some newId } p)
        else RulesEvent.zone (.created eo p)) = RulesEvent.zone (.created obj' p) := by
      dsimp only [obj']; split <;> rfl
    simp only [hrEq]
    cases resCause.2.1 with
    | none => exact ⟨htp, hbm⟩
    | some _ =>
      exact ⟨htp.trans ⟨rfl, Nat.le_refl _, fun _ _ => rfl, fun _ hi hge => absurd hi (Nat.not_lt.mpr hge)⟩, hbm⟩
  unfold record applyEvent
  dsimp only [GameEvent.created]
  cases hcb : g.currentBatch with
  | some pair => exact hsingle g pair.1
  | none =>
    dsimp only
    have h1 := hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
    dsimp only [GameEvent.created] at h1
    generalize hres : ({ g with currentBatch := some (⟨g.nextBatchId⟩, none) } : Game).applySingleRulesEventInBatch
      ⟨g.nextBatchId⟩ (.rules g.turnNumber (.zone (.created eo p)) cause none) = res at h1 ⊢
    have h1tp : CombatSliceTruePreserved g { res.1 with currentBatch := none } :=
      ⟨h1.1.turn_eq, h1.1.events_size_le, h1.1.events_prefix, h1.1.events_suffix_no_boundary⟩
    let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
    have h2 : CombatSliceTruePreserved g g3 :=
      h1tp.trans (closeBatch_combatSlicePreserved { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]).toSliceTruePreserved
    have h2bm : batchMeta g3 = batchMeta g :=
      (closeBatch_batchMeta { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]).trans h1.2
    by_cases hsup : g3.suppressInteractiveReplay = true
    · simp only [g3, hsup, ↓reduceIte]; exact ⟨h2, h2bm⟩
    · simp only [g3, hsup, Bool.false_eq_true, ↓reduceIte]
      exact ⟨h2.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat g3 g3.hasPendingPfeWork).1.toSliceTruePreserved,
             (flushPendingPfeCheck_batchMeta g3 g3.hasPendingPfeWork).trans h2bm⟩

private theorem createEffectNoReconcile_sliceTruePreserved (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause) :
    CombatSliceTruePreserved g (g.createEffectNoReconcile eff cause) ∧
    batchMeta (g.createEffectNoReconcile eff cause) = batchMeta g := by
  have hnext : ∀ (st : Game) (n : Nat),
      CombatSliceTruePreserved st (st.change (.nextEffectId n)) ∧ batchMeta (st.change (.nextEffectId n)) = batchMeta st := by
    intro st n
    have hc := change_clean_engine_preserves st (.nextEffectId n) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig st _) rfl rfl
    exact ⟨hc.1.toSliceTruePreserved, hc.2⟩
  unfold createEffectNoReconcile createEffectWith
  dsimp only
  have hpair : ∀ (st : Game),
      let res :=
        match cause with
        | some c =>
          match c with
          | .oneShotEffect (some cid) _ _ =>
            if st.nextEffectId ≤ cid.raw then (st.change (.nextEffectId (cid.raw + 1)), c) else (st, c)
          | .oneShotEffect none _ _ =>
            let (c', bumpId?, _) := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c
            match bumpId? with
            | some cid => (st.change (.nextEffectId (max st.nextEffectId (cid.raw + 1))), c')
            | none => (st, c')
          | _ => (st, c)
        | none =>
          match (st.currentBatch.map Prod.snd).join with
          | some (.oneShotEffect (some bid) bsrc bctrl) => (st, .oneShotEffect (some bid) bsrc bctrl)
          | some (.oneShotEffect none bsrc bctrl) =>
            let (c', bumpId?, _) := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join (.oneShotEffect none bsrc bctrl)
            match bumpId? with
            | some cid => (st.change (.nextEffectId (max st.nextEffectId (cid.raw + 1))), c')
            | none => (st, c')
          | some bc => (st, bc)
          | none =>
            match st.currentResolvingContext? with
            | some (src, ctrl) => st.allocDelayedCause ctrl src
            | none => (st, .gameRule .continuousEffect)
      CombatSliceTruePreserved st res.1 ∧ batchMeta res.1 = batchMeta st := by
    intro st
    cases cause with
    | some c =>
      cases c with
      | oneShotEffect cid? _ _ =>
        cases cid? with
        | some cid =>
          dsimp only; split
          · exact hnext st _
          · exact ⟨CombatSliceTruePreserved.refl st, rfl⟩
        | none =>
          dsimp only
          cases (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join _).2.1 with
          | some _ => exact hnext st _
          | none => exact ⟨CombatSliceTruePreserved.refl st, rfl⟩
      | _ => exact ⟨CombatSliceTruePreserved.refl st, rfl⟩
    | none =>
      cases (st.currentBatch.map Prod.snd).join with
      | some bc =>
        cases bc with
        | oneShotEffect cid? _ _ =>
          cases cid? with
          | some _ => exact ⟨CombatSliceTruePreserved.refl st, rfl⟩
          | none =>
            dsimp only
            cases (st.resolveCauseInBatch _ _).2.1 with
            | some _ => exact hnext st _
            | none => exact ⟨CombatSliceTruePreserved.refl st, rfl⟩
        | _ => exact ⟨CombatSliceTruePreserved.refl st, rfl⟩
      | none =>
        cases st.currentResolvingContext? with
        | some pair =>
          unfold allocDelayedCause
          exact hnext st _
        | none => exact ⟨CombatSliceTruePreserved.refl st, rfl⟩
  have hp := hpair g
  have hfinish : ∀ (hooks : MovementHooks) (p : Game × EventCause),
      CombatSliceTruePreserved g p.1 ∧ batchMeta p.1 = batchMeta g →
      let gRec := p.1.record (GameEvent.effectCreated p.1.turnNumber ⟨p.1.nextEffectId⟩ eff (cause := p.2))
      let gOut := match eff with
        | .layered _ (.control _) _ | .layered _ (.copy _) _ =>
          if false then reconcileControlAfterTransitionWith p.1 gRec hooks (cause := some p.2)
          else gRec
        | _ => gRec
      CombatSliceTruePreserved g gOut ∧ batchMeta gOut = batchMeta g := by
    intro hooks p hpp
    have hrec := record_effectCreated_preserves_all p.1 ⟨p.1.nextEffectId⟩ eff p.2
    cases eff with
    | layered _ le _ =>
      cases le <;> exact ⟨hpp.1.trans hrec.1.toSliceTruePreserved, hrec.2.trans hpp.2⟩
    | _ => exact ⟨hpp.1.trans hrec.1.toSliceTruePreserved, hrec.2.trans hpp.2⟩
  exact hfinish _ _ hp

private theorem ensurePreparedCopy_sliceTruePreserved (g : Game) (o : GameObject) :
    CombatSliceTruePreserved g (g.ensurePreparedCopy o) ∧ batchMeta (g.ensurePreparedCopy o) = batchMeta g := by
  unfold ensurePreparedCopy
  split
  · exact ⟨CombatSliceTruePreserved.refl g, rfl⟩
  · cases (g.baseCard o).prepareFace with
    | none => exact ⟨CombatSliceTruePreserved.refl g, rfl⟩
    | some face =>
      dsimp only
      unfold createPreparedCopy
      dsimp only
      exact ⟨((record_zoneCreated_sliceTruePreserved g _ _ _).1.trans
                (createEffectNoReconcile_sliceTruePreserved _ _ _).1).trans
                (logMsg_preserves_all _ _).1.toSliceTruePreserved,
             ((logMsg_preserves_all _ _).2.trans
                (createEffectNoReconcile_sliceTruePreserved _ _ _).2).trans
                (record_zoneCreated_sliceTruePreserved g _ _ _).2⟩

private theorem change_recentTokenIds_sliceTruePreserved (g : Game) (ids : Array ObjectId) :
    CombatSliceTruePreserved g (g.change (.continuation (.recentTokenIds ids))) ∧
    batchMeta (g.change (.continuation (.recentTokenIds ids))) = batchMeta g := by
  have hmod : ∀ (st : Game) (f : ContinuationFrame → ContinuationFrame),
      (st.modifyTopFrame f).turnNumber = st.turnNumber ∧
      (st.modifyTopFrame f).events = st.events ∧
      batchMeta (st.modifyTopFrame f) = batchMeta st := by
    intro st f; unfold modifyTopFrame; cases st.continuations.back? <;> exact ⟨rfl, rfl, rfl⟩
  let ev := GameEvent.engine g.turnNumber (.continuation (.recentTokenIds ids))
  have hchg : g.change (.continuation (.recentTokenIds ids)) =
      (g.pushEvent ev).applyChange (.engine (.continuation (.recentTokenIds ids))) (some g.events.size) := rfl
  have hbm : batchMeta (g.change (.continuation (.recentTokenIds ids))) = batchMeta g := by
    rw [hchg, applyChange_engine_batchMeta]
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange]
    exact (hmod _ _).2.2
  have hturn : (g.change (.continuation (.recentTokenIds ids))).turnNumber = g.turnNumber := by
    rw [hchg, applyChange_proj_nas (·.turnNumber) (fun _ _ _ _ _ _ _ _ _ => rfl)]
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange]
    exact (hmod _ _).1
  have hevs : (g.change (.continuation (.recentTokenIds ids))).events = g.events.push ev := by
    rw [hchg, applyChange_proj_nas (·.events) (fun _ _ _ _ _ _ _ _ _ => rfl)]
    dsimp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange]
    exact (hmod _ _).2.1
  refine ⟨?_, hbm⟩
  exact {
    turn_eq := hturn
    events_size_le := by rw [hevs, Array.size_push]; omega
    events_prefix := fun i hi => by simp only [hevs, Array.getElem_push_lt hi]
    events_suffix_no_boundary := fun i hi hge => by
      have hieq : i = g.events.size := by rw [hevs, Array.size_push] at hi; omega
      subst hieq; simp only [hevs, Array.getElem_push_eq]
      exact ⟨isCombatPhaseBoundaryEvent_of_engine .., isDeclareAttackersStepBeganEvent_of_engine ..⟩ }

/-- CR 508.8 / 508.4 (Runtime Put-Onto-Battlefield-Attacking Path 3 — `Tokens.lean` Commit):
Whenever `createOneTokenCommit` creates a token that is not blocked by aura/DFC
entry rules, resolves `effectiveAttackTarget = some tgt`, and arrives on the
battlefield before `recordEnteredAttackingIfNeeded`, it records
`GameEvent.becameAttacking` and preserves
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`hadAttackersThisCombat = true` all the way to the returned state. -/
theorem createOneTokenCommit_attacking_makes_hadAttackersThisCombat
    (g : Game) (controller : PlayerId) (printed : CardDef) (newId : ObjectId)
    (etb : EtbReplacementResult) (recordRecent : Bool)
    (tgt : AttackTarget) (curObj : GameObject)
    (hnoAura : etb.stayInOriginNoAuraHost = false)
    (hnoDfc : etb.stayInOriginInstantOrSorceryDfc = false)
    (heffTgt : (createOneTokenProbeAndSnap g controller newId etb.candidate etb).2.1 = some tgt)
    (hfindAfterEffects :
      let snapObj := (createOneTokenProbeAndSnap g controller newId etb.candidate etb).2.2
      let resolvedEtbCause := g.resolveOptionalCause etb.cause (fallbackCtrl := some controller)
      let g1 := g.record (GameEvent.created g.turnNumber controller snapObj (cause := resolvedEtbCause))
      let happenedCause := (g1.events.findSomeRev? (·.cause?)).getD resolvedEtbCause
      let baseHappenedCause := happenedCause.unreplaced
      let g2 := match etb.tempCopyUntilEot with
        | some (_, copyCard) =>
          let copyTok : CardDef := { copyCard with isToken := true, otherFace := copyCard.otherFace.map (fun (f : CardDef) => { f with isToken := true }) }
          g1.createEffect (.copy newId copyTok (untilEot := true)) (cause := some baseHappenedCause)
        | none => g1
      let g3 := if etb.riotHaste then
          g2.createEffect (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
            (cause := some baseHappenedCause)
        else g2
      g3.findObject? newId = some curObj ∧ curObj.isOnBattlefield = true) :
    let g' := (createOneTokenCommit g controller printed newId etb recordRecent).1
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  dsimp only
  unfold createOneTokenCommit
  simp only [hnoAura, hnoDfc, Bool.false_eq_true, ↓reduceIte]
  dsimp only at heffTgt hfindAfterEffects
  rw [heffTgt]
  have hl1 : ∀ st msg, CombatSliceTruePreserved st (st.logMsg msg) := fun st msg => (logMsg_preserves_all st msg).1.toSliceTruePreserved
  have hl2 : ∀ st msg, CombatSliceTruePreserved st
      (if etb.weaverBonus > 0 then st.logMsg msg else st) := by
    intro st msg; split
    · exact (logMsg_preserves_all st msg).1.toSliceTruePreserved
    · exact CombatSliceTruePreserved.refl st
  have hprep : ∀ st, CombatSliceTruePreserved st
      (match st.findObject? newId with
       | some curObj => if curObj.isOnBattlefield then st.ensurePreparedCopy curObj else st
       | none => st) := by
    intro st
    cases st.findObject? newId with
    | none => exact CombatSliceTruePreserved.refl st
    | some co =>
      dsimp only; split
      · exact (ensurePreparedCopy_sliceTruePreserved st co).1
      · exact CombatSliceTruePreserved.refl st
  have hrec : ∀ st, CombatSliceTruePreserved st
      (if recordRecent && !st.continuations.isEmpty then st.change (.continuation (.recentTokenIds (st.recentTokenIds.push newId))) else st) := by
    intro st; split
    · exact (change_recentTokenIds_sliceTruePreserved st _).1
    · exact CombatSliceTruePreserved.refl st
  have htail : ∀ st m1 m2, CombatSliceTruePreserved st
      (let g1 := st.logMsg m1
       let g2 := if etb.weaverBonus > 0 then g1.logMsg m2 else g1
       let g3 := match g2.findObject? newId with
         | some curObj => if curObj.isOnBattlefield then g2.ensurePreparedCopy curObj else g2
         | none => g2
       if recordRecent && !g3.continuations.isEmpty then g3.change (.continuation (.recentTokenIds (g3.recentTokenIds.push newId))) else g3) :=
    fun st m1 m2 => (((hl1 st m1).trans (hl2 _ m2)).trans (hprep _)).trans (hrec _)
  exact ⟨(htail _ _ _).preserves_slice_any_true
           (recordEnteredAttackingIfNeeded_makes_hadAttackersThisCombat _ tgt newId _ curObj hfindAfterEffects.1 hfindAfterEffects.2).1,
         (htail _ _ _).preserves_hadAttackersThisCombat_true
           (recordEnteredAttackingIfNeeded_makes_hadAttackersThisCombat _ tgt newId _ curObj hfindAfterEffects.1 hfindAfterEffects.2).1⟩

private theorem consumeReplacementOrder_batchMeta (g : Game) (applied : Array ReplacementId) :
    batchMeta (g.consumeReplacementOrder applied) = batchMeta g := by
  unfold consumeReplacementOrder
  dsimp only
  split
  · rfl
  · split
    · rfl
    · exact (change_clean_engine_preserves g (.replacementOrder _) rfl rfl rfl rfl rfl rfl
        (pushEvent_objIndexSig g _) rfl rfl).2

private theorem record_becameAttacking_batchMeta (g : Game) (eo : EventObject)
    (tgt : AttackTarget) (cause : EventCause) :
    batchMeta (g.record (GameEvent.becameAttacking g.turnNumber eo tgt cause)) = batchMeta g := by
  have hsingle : ∀ (st : Game) (bid : BatchId),
      batchMeta (st.applySingleRulesEventInBatch bid
        (GameEvent.becameAttacking st.turnNumber eo tgt cause)).1 = batchMeta st := by
    intro st bid
    unfold applySingleRulesEventInBatch GameEvent.becameAttacking
    dsimp only [GameEvent.change]
    let resCause := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join cause
    let ev' : GameEvent := .rules st.turnNumber (.combat (.becameAttacking eo tgt)) resCause.1 (some bid)
    let st1 : Game := { st.pushEvent ev' with
      nextBatchId := max st.nextBatchId (bid.raw + 1)
      currentBatch := st.currentBatch.map (fun (bid, _) => (bid, resCause.2.2)) }
    have hbmC : batchMeta (st1.applyCombatEvent (.becameAttacking eo tgt)) = batchMeta st := by
      unfold applyCombatEvent; dsimp only; split <;> rfl
    have hbm1 := (applyChange_rules_batchMeta st1 (.combat (.becameAttacking eo tgt)) (some st.events.size)).trans hbmC
    cases resCause.2.1 with
    | none => exact hbm1
    | some _ => exact hbm1
  unfold record applyEvent
  dsimp only [GameEvent.becameAttacking]
  cases hcb : g.currentBatch with
  | some pair => exact hsingle g pair.1
  | none =>
    dsimp only
    have hstep : ∀ (res : Game × GameEvent),
        batchMeta res.1 = batchMeta { g with currentBatch := some (⟨g.nextBatchId⟩, none) } →
        let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
        batchMeta (if g3.suppressInteractiveReplay then g3 else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)) = batchMeta g := by
      intro res h1
      let g3 := { res.1 with currentBatch := none }.closeBatch g ⟨g.nextBatchId⟩ #[res.2]
      have hg3 : batchMeta g3 = batchMeta g :=
        (closeBatch_batchMeta { res.1 with currentBatch := none } g ⟨g.nextBatchId⟩ #[res.2]).trans h1
      have hfin : ∀ (st : Game), batchMeta st = batchMeta g →
          batchMeta (if st.suppressInteractiveReplay then st else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) = batchMeta g := by
        intro st hst; split
        · exact hst
        · exact (flushPendingPfeCheck_batchMeta st st.hasPendingPfeWork).trans hst
      exact hfin g3 hg3
    exact hstep _ (hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩)

private theorem recordEnteredAttackingIfNeeded_batchMeta (g : Game) (tgt? : Option AttackTarget)
    (newId : ObjectId) (cause : EventCause) :
    batchMeta (g.recordEnteredAttackingIfNeeded tgt? newId cause) = batchMeta g := by
  unfold recordEnteredAttackingIfNeeded
  cases tgt? with
  | none => rfl
  | some tgt =>
    cases g.findObject? newId with
    | none => rfl
    | some o =>
      dsimp only; split
      · exact record_becameAttacking_batchMeta g _ tgt cause
      · rfl

private theorem createEffect_nonControlCopy_batchMeta (g : Game) (eff : ContinuousEffect)
    (cause : Option EventCause)
    (hnonCC : (match eff with | .layered _ (.control _) _ | .layered _ (.copy _) _ => false | _ => true) = true) :
    batchMeta (g.createEffect eff cause) = batchMeta g := by
  have hnext : ∀ (st : Game) (n : Nat), batchMeta (st.change (.nextEffectId n)) = batchMeta st := fun st n =>
    (change_clean_engine_preserves st (.nextEffectId n) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig st _) rfl rfl).2
  unfold createEffect createEffectWith
  dsimp only
  have hpair : ∀ (st : Game),
      let res :=
        match cause with
        | some c =>
          match c with
          | .oneShotEffect (some cid) _ _ =>
            if st.nextEffectId ≤ cid.raw then (st.change (.nextEffectId (cid.raw + 1)), c) else (st, c)
          | .oneShotEffect none _ _ =>
            let (c', bumpId?, _) := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join c
            match bumpId? with
            | some cid => (st.change (.nextEffectId (max st.nextEffectId (cid.raw + 1))), c')
            | none => (st, c')
          | _ => (st, c)
        | none =>
          match (st.currentBatch.map Prod.snd).join with
          | some (.oneShotEffect (some bid) bsrc bctrl) => (st, .oneShotEffect (some bid) bsrc bctrl)
          | some (.oneShotEffect none bsrc bctrl) =>
            let (c', bumpId?, _) := st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join (.oneShotEffect none bsrc bctrl)
            match bumpId? with
            | some cid => (st.change (.nextEffectId (max st.nextEffectId (cid.raw + 1))), c')
            | none => (st, c')
          | some bc => (st, bc)
          | none =>
            match st.currentResolvingContext? with
            | some (src, ctrl) => st.allocDelayedCause ctrl src
            | none => (st, .gameRule .continuousEffect)
      batchMeta res.1 = batchMeta st := by
    intro st
    cases cause with
    | some c =>
      cases c with
      | oneShotEffect cid? _ _ =>
        cases cid? with
        | some cid => dsimp only; split; exact hnext st _; rfl
        | none =>
          dsimp only
          cases (st.resolveCauseInBatch (st.currentBatch.map Prod.snd).join _).2.1 with
          | some _ => exact hnext st _
          | none => rfl
      | _ => rfl
    | none =>
      cases (st.currentBatch.map Prod.snd).join with
      | some bc =>
        cases bc with
        | oneShotEffect cid? _ _ =>
          cases cid? with
          | some _ => rfl
          | none =>
            dsimp only
            cases (st.resolveCauseInBatch _ _).2.1 with
            | some _ => exact hnext st _
            | none => rfl
        | _ => rfl
      | none =>
        cases st.currentResolvingContext? with
        | some _ => unfold allocDelayedCause; exact hnext st _
        | none => rfl
  have hrec : ∀ (hooks : MovementHooks) (p : Game × EventCause), batchMeta p.1 = batchMeta g →
      batchMeta (match p with
        | (st, effCause) =>
          let pre := st
          let eid : EffectId := ⟨st.nextEffectId⟩
          let gRec := st.record (GameEvent.effectCreated st.turnNumber eid eff (cause := effCause))
          match (generalizing := false) eff with
          | .layered _ (.control _) _ | .layered _ (.copy _) _ =>
            if true then reconcileControlAfterTransitionWith pre gRec hooks (cause := some effCause) else gRec
          | _ => gRec) = batchMeta g := by
    intro hooks ⟨st, effCause⟩ hp
    dsimp only at hp ⊢
    have hr := (record_effectCreated_preserves_all st ⟨st.nextEffectId⟩ eff effCause).2.trans hp
    cases eff with
    | layered _ le _ =>
      cases le <;> dsimp only at hnonCC ⊢ <;> first | exact Bool.noConfusion hnonCC | exact hr
    | _ => exact hr
  exact hrec movementHooks _ (hpair g)

private theorem createOneTokenCommit_batchMeta (g : Game) (controller : PlayerId)
    (printed : CardDef) (newId : ObjectId) (etb : EtbReplacementResult) (recordRecent : Bool)
    (hnoAura : etb.stayInOriginNoAuraHost = false)
    (hnoDfc : etb.stayInOriginInstantOrSorceryDfc = false)
    (hnoTempCopy : etb.tempCopyUntilEot = none) :
    batchMeta (createOneTokenCommit g controller printed newId etb recordRecent).1 = batchMeta g := by
  unfold createOneTokenCommit
  simp only [hnoAura, hnoDfc, hnoTempCopy, Bool.false_eq_true, ↓reduceIte]
  have hchain : ∀ (snapObj : EventObject) (effTgt? : Option AttackTarget) (m1 m2 : String),
      let resolvedEtbCause := g.resolveOptionalCause etb.cause (fallbackCtrl := some controller)
      let g1 := g.record (GameEvent.created g.turnNumber controller snapObj (cause := resolvedEtbCause))
      let happenedCause := (g1.events.findSomeRev? (·.cause?)).getD resolvedEtbCause
      let baseHappenedCause := happenedCause.unreplaced
      let g3 := if etb.riotHaste then
          g1.createEffect (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
            (cause := some baseHappenedCause)
        else g1
      let g4 := g3.recordEnteredAttackingIfNeeded effTgt? newId resolvedEtbCause
      let g5 := g4.logMsg m1
      let g6 := if etb.weaverBonus > 0 then g5.logMsg m2 else g5
      let g7 := match g6.findObject? newId with
        | some curObj => if curObj.isOnBattlefield then g6.ensurePreparedCopy curObj else g6
        | none => g6
      let g8 := if recordRecent && !g7.continuations.isEmpty then
          g7.change (.continuation (.recentTokenIds (g7.recentTokenIds.push newId)))
        else g7
      batchMeta g8 = batchMeta g := by
    intro snapObj effTgt? m1 m2
    have h1 : batchMeta (g.record (GameEvent.created g.turnNumber controller snapObj
        (cause := g.resolveOptionalCause etb.cause (fallbackCtrl := some controller)))) = batchMeta g :=
      (record_zoneCreated_sliceTruePreserved g controller snapObj _).2
    have h2 : ∀ (st : Game) (c : EventCause),
        batchMeta (if etb.riotHaste then
            st.createEffect (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
              (cause := some c)
          else st) = batchMeta st := by
      intro st c; split
      · exact createEffect_nonControlCopy_batchMeta st _ (some c) rfl
      · rfl
    have h3 : ∀ (st : Game) (c : EventCause),
        batchMeta (st.recordEnteredAttackingIfNeeded effTgt? newId c) = batchMeta st :=
      fun st c => recordEnteredAttackingIfNeeded_batchMeta st effTgt? newId c
    have h4 : ∀ (st : Game), batchMeta (st.logMsg m1) = batchMeta st :=
      fun st => (logMsg_preserves_all st m1).2
    have h5 : ∀ (st : Game), batchMeta (if etb.weaverBonus > 0 then st.logMsg m2 else st) = batchMeta st := by
      intro st; split
      · exact (logMsg_preserves_all st m2).2
      · rfl
    have h6 : ∀ (st : Game), batchMeta (match st.findObject? newId with
        | some curObj => if curObj.isOnBattlefield then st.ensurePreparedCopy curObj else st
        | none => st) = batchMeta st := by
      intro st
      cases st.findObject? newId with
      | none => rfl
      | some co =>
        dsimp only; split
        · exact (ensurePreparedCopy_sliceTruePreserved st co).2
        · rfl
    have h7 : ∀ (st : Game), batchMeta (if recordRecent && !st.continuations.isEmpty then
        st.change (.continuation (.recentTokenIds (st.recentTokenIds.push newId))) else st) = batchMeta st := by
      intro st; split
      · exact (change_recentTokenIds_sliceTruePreserved st _).2
      · rfl
    exact ((((((h7 _).trans (h6 _)).trans (h5 _)).trans (h4 _)).trans (h3 _ _)).trans (h2 _ _)).trans h1
  exact hchain _ _ _ _

private theorem createOneTokenCommit_attacking_noTempCopy_and_qle
    (gOpen gOrig : Game) (controller : PlayerId) (printed : CardDef) (newId : ObjectId)
    (etb : EtbReplacementResult) (recordRecent : Bool)
    (tgt : AttackTarget) (curObj : GameObject)
    (hbmOpen : batchMeta gOpen = batchMeta gOrig)
    (hqle : gOrig.queuedLinkedExile = #[])
    (hnoAura : etb.stayInOriginNoAuraHost = false)
    (hnoDfc : etb.stayInOriginInstantOrSorceryDfc = false)
    (hnoTempCopy : etb.tempCopyUntilEot = none)
    (heffTgt : (createOneTokenProbeAndSnap (gOpen.consumeReplacementOrder etb.applied) controller newId etb.candidate etb).2.1 = some tgt)
    (hfind :
      let gCons := gOpen.consumeReplacementOrder etb.applied
      let snapObj := (createOneTokenProbeAndSnap gCons controller newId etb.candidate etb).2.2
      let resolvedEtbCause := gCons.resolveOptionalCause etb.cause (fallbackCtrl := some controller)
      let g1 := gCons.record (GameEvent.created gCons.turnNumber controller snapObj (cause := resolvedEtbCause))
      let happenedCause := (g1.events.findSomeRev? (·.cause?)).getD resolvedEtbCause
      let baseHappenedCause := happenedCause.unreplaced
      let g3 := if etb.riotHaste then
          g1.createEffect (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
            (cause := some baseHappenedCause)
        else g1
      g3.findObject? newId = some curObj ∧ curObj.isOnBattlefield = true) :
    (createOneTokenCommit (gOpen.consumeReplacementOrder etb.applied) controller printed newId etb recordRecent).1.currentCombatEventSlice.any
      isAttackerEnteredCombatEvent = true ∧
    (createOneTokenCommit (gOpen.consumeReplacementOrder etb.applied) controller printed newId etb recordRecent).1.queuedLinkedExile = #[] := by
  have hcom := createOneTokenCommit_attacking_makes_hadAttackersThisCombat
    (gOpen.consumeReplacementOrder etb.applied) controller printed newId etb recordRecent tgt curObj
    hnoAura hnoDfc heffTgt
    (by
      dsimp only
      rw [hnoTempCopy]
      exact hfind)
  have hbmCom := createOneTokenCommit_batchMeta
    (gOpen.consumeReplacementOrder etb.applied) controller printed newId etb recordRecent
    hnoAura hnoDfc hnoTempCopy
  have hbmCons := consumeReplacementOrder_batchMeta gOpen etb.applied
  exact ⟨hcom.1, (congrArg Prod.fst ((hbmCom.trans hbmCons).trans hbmOpen)).trans hqle⟩

/-- CR 508.8 / 508.4 (Runtime Put-Onto-Battlefield-Attacking Path 3 — `Tokens.lean` Entry Point):
When `Game.createOneToken` runs without SBA pause on a living controller with
`g.queuedLinkedExile = #[]`, no pending ETB replacement choice, no aura-host or
DFC restriction, `etb.tempCopyUntilEot = none`, an attacking `effectiveAttackTarget = some tgt`,
and the created token still on the battlefield before `recordEnteredAttackingIfNeeded`,
it genuinely composes `createOneTokenCommit_attacking_makes_hadAttackersThisCombat`
and guarantees `(g.createOneToken ...).1` satisfies
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`hadAttackersThisCombat = true`. -/
theorem createOneToken_attacking_makes_hadAttackersThisCombat
    (g : Game) (controller : PlayerId) (printed : CardDef)
    (tapped : Bool := false) (attacking : Bool := false)
    (attackingTarget : Option AttackTarget := none)
    (extraCounters : CounterBag := #[]) (recordRecent : Bool := false)
    (cause : Option EventCause := none) (attachToPlayer : Option PlayerId := none)
    (isEmbalmed : Bool := false)
    (tgt : AttackTarget) (curObj : GameObject)
    (hsba : g.sbaPaused = false)
    (halive : g.stillInGame controller = true)
    (hqle : g.queuedLinkedExile = #[])
    (hetb :
      let gOpen : Game := match g.currentBatch with
        | some (bid, pc) =>
          { g with
            currentBatch := some (bid, pc.orElse (fun _ => cause))
            openBatchSuppressInteractive := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
        | none =>
          { g with
            currentBatch := some (⟨g.nextBatchId⟩, cause)
            openBatch := g.captureOpenBatchSnapshot
            openBatchSuppressInteractive := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
      let printed' : CardDef := { printed with isToken := true, otherFace := printed.otherFace.map (fun (f : CardDef) => { f with isToken := true }) }
      let newId : ObjectId := ⟨gOpen.nextObjectId⟩
      let resolvedAttackTarget := gOpen.resolveEnteringAttackTarget? controller attacking attackingTarget
      let baseObj : GameObject := {
        id := newId, printed := printed', owner := controller,
        controller := some controller, defaultController := some controller,
        zone := .battlefield, attachedTo := none, attachedToPlayer := attachToPlayer,
        status := {
          tapped := tapped
          summoningSick := true
          attackingTarget := resolvedAttackTarget
          prepared := printed'.entersPrepared
          isEmbalmed := isEmbalmed },
        timestamp := gOpen.timestamp + 1 }
      let etb := gOpen.applyEtbReplacements baseObj (asOf := gOpen.timestamp) (extraCounters := extraCounters)
        (cause := cause) (nonCastBattlefield := true)
      let gCons := gOpen.consumeReplacementOrder etb.applied
      let snapObj := (createOneTokenProbeAndSnap gCons controller newId etb.candidate etb).2.2
      let resolvedEtbCause := gCons.resolveOptionalCause etb.cause (fallbackCtrl := some controller)
      let g1 := gCons.record (GameEvent.created gCons.turnNumber controller snapObj (cause := resolvedEtbCause))
      let happenedCause := (g1.events.findSomeRev? (·.cause?)).getD resolvedEtbCause
      let baseHappenedCause := happenedCause.unreplaced
      let g3 := if etb.riotHaste then
          g1.createEffect (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
            (cause := some baseHappenedCause)
        else g1
      etb.choice? = none ∧
      etb.stayInOriginNoAuraHost = false ∧
      etb.stayInOriginInstantOrSorceryDfc = false ∧
      etb.tempCopyUntilEot = none ∧
      (createOneTokenProbeAndSnap gCons controller newId etb.candidate etb).2.1 = some tgt ∧
      g3.findObject? newId = some curObj ∧ curObj.isOnBattlefield = true) :
    let g' := (g.createOneToken controller printed tapped attacking attackingTarget
      extraCounters recordRecent cause attachToPlayer none isEmbalmed).1
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  dsimp only
  unfold createOneToken
  simp only [hsba, halive, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  dsimp only at hetb
  have hwrap : ∀ (body : Game → Game × GameObject),
      ((body (withBatchOpenState g cause false)).1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
       (body (withBatchOpenState g cause false)).1.queuedLinkedExile = #[]) →
      let pair := g.withBatchCoreReturn cause body false
      let gFinal := (if !g.currentBatch.isSome && pair.1.currentBatch.isNone && !pair.1.queuedLinkedExile.isEmpty then
          (pair.1.flushQueuedLinkedExile, pair.2)
        else (pair.1, pair.2)).1
      gFinal.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
      gFinal.hadAttackersThisCombat = true := by
    intro body hB
    have hpost := withBatchCoreReturn_post_preserves g cause body false
    have hqleOut : (g.withBatchCoreReturn cause body false).1.queuedLinkedExile = #[] :=
      (congrArg Prod.fst hpost.2).trans hB.2
    dsimp only
    simp only [hqleOut, Array.isEmpty_empty, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hpost.1.toSliceTruePreserved.preserves_slice_any_true hB.1,
           hpost.1.preserves_hadAttackersThisCombat_of_slice_any hB.1⟩
  apply hwrap
  have hopenMeta : batchMeta (withBatchOpenState g cause false) = batchMeta g :=
    (withBatchOpenState_preserves g cause false).2
  cases hcb : g.currentBatch with
  | some pair =>
    have hopenEq : withBatchOpenState g cause false =
        { g with
          currentBatch := some (pair.1, pair.2.orElse (fun _ => cause))
          openBatchSuppressInteractive := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } := by
      unfold withBatchOpenState; rw [hcb]; rfl
    rw [hopenEq] at hopenMeta ⊢
    rw [hcb] at hetb
    dsimp only at hetb ⊢
    rw [hetb.1]
    exact createOneTokenCommit_attacking_noTempCopy_and_qle
      _ g controller _ _ _ recordRecent tgt curObj hopenMeta hqle
      hetb.2.1 hetb.2.2.1 hetb.2.2.2.1 hetb.2.2.2.2.1 hetb.2.2.2.2.2
  | none =>
    have hopenEq : withBatchOpenState g cause false =
        { g with
          currentBatch := some (⟨g.nextBatchId⟩, cause)
          openBatch := g.captureOpenBatchSnapshot
          openBatchSuppressInteractive := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } := by
      unfold withBatchOpenState; rw [hcb]; rfl
    rw [hopenEq] at hopenMeta ⊢
    rw [hcb] at hetb
    dsimp only at hetb ⊢
    rw [hetb.1]
    exact createOneTokenCommit_attacking_noTempCopy_and_qle
      _ g controller _ _ _ recordRecent tgt curObj hopenMeta hqle
      hetb.2.1 hetb.2.2.1 hetb.2.2.2.1 hetb.2.2.2.2.1 hetb.2.2.2.2.2

/-- CR 508.8 / 508.4 (Runtime Put-Onto-Battlefield-Attacking Path 3 — `Tokens.lean` Open-Batch Variant):
When `Game.createOneToken` runs inside an already-open event batch
(`g.currentBatch = some (bid, pc)`), it composes
`createOneTokenCommit_attacking_makes_hadAttackersThisCombat` directly for **all**
`etb.tempCopyUntilEot` (including temporary copy tokens) and arbitrary
`queuedLinkedExile`, guaranteeing `hadAttackersThisCombat = true`. -/
theorem createOneToken_attacking_inBatch_makes_hadAttackersThisCombat
    (g : Game) (controller : PlayerId) (printed : CardDef)
    (tapped : Bool := false) (attacking : Bool := false)
    (attackingTarget : Option AttackTarget := none)
    (extraCounters : CounterBag := #[]) (recordRecent : Bool := false)
    (cause : Option EventCause := none) (attachToPlayer : Option PlayerId := none)
    (isEmbalmed : Bool := false)
    (bid : BatchId) (pc : Option EventCause)
    (tgt : AttackTarget) (curObj : GameObject)
    (hsba : g.sbaPaused = false)
    (halive : g.stillInGame controller = true)
    (hbatch : g.currentBatch = some (bid, pc))
    (hetb :
      let gOpen : Game :=
        { g with
          currentBatch := some (bid, pc.orElse (fun _ => cause))
          openBatchSuppressInteractive := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
      let printed' : CardDef := { printed with isToken := true, otherFace := printed.otherFace.map (fun (f : CardDef) => { f with isToken := true }) }
      let newId : ObjectId := ⟨gOpen.nextObjectId⟩
      let resolvedAttackTarget := gOpen.resolveEnteringAttackTarget? controller attacking attackingTarget
      let baseObj : GameObject := {
        id := newId, printed := printed', owner := controller,
        controller := some controller, defaultController := some controller,
        zone := .battlefield, attachedTo := none, attachedToPlayer := attachToPlayer,
        status := {
          tapped := tapped
          summoningSick := true
          attackingTarget := resolvedAttackTarget
          prepared := printed'.entersPrepared
          isEmbalmed := isEmbalmed },
        timestamp := gOpen.timestamp + 1 }
      let etb := gOpen.applyEtbReplacements baseObj (asOf := gOpen.timestamp) (extraCounters := extraCounters)
        (cause := cause) (nonCastBattlefield := true)
      let gCons := gOpen.consumeReplacementOrder etb.applied
      let snapObj := (createOneTokenProbeAndSnap gCons controller newId etb.candidate etb).2.2
      let resolvedEtbCause := gCons.resolveOptionalCause etb.cause (fallbackCtrl := some controller)
      let g1 := gCons.record (GameEvent.created gCons.turnNumber controller snapObj (cause := resolvedEtbCause))
      let happenedCause := (g1.events.findSomeRev? (·.cause?)).getD resolvedEtbCause
      let baseHappenedCause := happenedCause.unreplaced
      let g2 := match etb.tempCopyUntilEot with
        | some (_, copyCard) =>
          let copyTok : CardDef := { copyCard with isToken := true, otherFace := copyCard.otherFace.map (fun (f : CardDef) => { f with isToken := true }) }
          g1.createEffect (.copy newId copyTok (untilEot := true)) (cause := some baseHappenedCause)
        | none => g1
      let g3 := if etb.riotHaste then
          g2.createEffect (.layered (.objects #[newId]) (.abilities { keywords := #[Keyword.haste] } .none) .indefinite)
            (cause := some baseHappenedCause)
        else g2
      etb.choice? = none ∧
      etb.stayInOriginNoAuraHost = false ∧
      etb.stayInOriginInstantOrSorceryDfc = false ∧
      (createOneTokenProbeAndSnap gCons controller newId etb.candidate etb).2.1 = some tgt ∧
      g3.findObject? newId = some curObj ∧ curObj.isOnBattlefield = true) :
    let g' := (g.createOneToken controller printed tapped attacking attackingTarget
      extraCounters recordRecent cause attachToPlayer none isEmbalmed).1
    g'.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
    g'.hadAttackersThisCombat = true := by
  dsimp only
  unfold createOneToken
  simp only [hsba, halive, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  dsimp only at hetb
  have hwrap : ∀ (body : Game → Game × GameObject),
      (body (withBatchOpenState g cause false)).1.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true →
      let pair := g.withBatchCoreReturn cause body false
      let gFinal := (if !g.currentBatch.isSome && pair.1.currentBatch.isNone && !pair.1.queuedLinkedExile.isEmpty then
          (pair.1.flushQueuedLinkedExile, pair.2)
        else (pair.1, pair.2)).1
      gFinal.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
      gFinal.hadAttackersThisCombat = true := by
    intro body hB
    have hpost := withBatchCoreReturn_post_preserves g cause body false
    dsimp only
    simp only [hbatch, Option.isSome_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hpost.1.toSliceTruePreserved.preserves_slice_any_true hB,
           hpost.1.preserves_hadAttackersThisCombat_of_slice_any hB⟩
  apply hwrap
  have hopenEq : withBatchOpenState g cause false =
      { g with
        currentBatch := some (bid, pc.orElse (fun _ => cause))
        openBatchSuppressInteractive := g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } := by
    unfold withBatchOpenState; rw [hbatch]; rfl
  rw [hopenEq]
  dsimp only
  rw [hetb.1]
  exact (createOneTokenCommit_attacking_makes_hadAttackersThisCombat
    _ controller _ _ _ recordRecent tgt curObj hetb.2.1 hetb.2.2.1 hetb.2.2.2.1 hetb.2.2.2.2).1

/-- CR 508.8 / 508.4 (Runtime Put-Onto-Battlefield-Attacking Path 4 — `ResolutionChoices/Option.lean`):
When `Game.answerChooseOption` handles `.attackTarget remaining optional cause`
on a live attacking creature `oid` and the player selects a legal target `tgt`
(via `.mode idx` or `.objects #[tid]`), it records `GameEvent.becameAttacking`,
producing a state `gMid` with
`gMid.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true` and
`gMid.hadAttackersThisCombat = true`, and returns either another `.attackTarget`
prompt preserving those properties or `gMid.finishResolutionChoice`. -/
theorem answerChooseOption_attackTarget_makes_hadAttackersThisCombat
    (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId)
    (remaining : Array ObjectId) (optional : Bool) (cause : Option EventCause)
    (answer : ChoiceAnswer) (oid : ObjectId) (o : GameObject) (tgt : AttackTarget)
    (hrem : remaining[0]? = some oid)
    (hfind : g.findObject? oid = some o)
    (hbf : o.isOnBattlefield = true)
    (hatk : o.status.attacking = true)
    (hchosen :
      (∃ idx, answer = .mode idx ∧ (g.legalReselectAttackTargets o)[idx]? = some tgt) ∨
      (∃ tid, answer = .objects #[tid] ∧
        ((g.legalReselectAttackTargets o).find? fun
          | .planeswalker pid | .battle pid => pid == tid
          | .player _ => false) = some tgt)) :
    ∃ gMid : Game,
      gMid.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
      gMid.hadAttackersThisCombat = true ∧
      ((∃ gOut : Game,
          g.answerChooseOption p resolvingForObj (.attackTarget remaining optional cause) answer = Except.ok gOut ∧
          gOut.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true ∧
          gOut.hadAttackersThisCombat = true) ∨
       g.answerChooseOption p resolvingForObj (.attackTarget remaining optional cause) answer =
         Except.ok gMid.finishResolutionChoice) := by
  let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
  let who := match tgt with
    | .player pid => g.playerName pid
    | .planeswalker pid | .battle pid => ((g.findObject? pid).map g.name).getD "that permanent"
  let snap := { g.snapshot o with attacking := true, attackingTarget := some tgt }
  let gRec := g.record (GameEvent.becameAttacking g.turnNumber snap tgt (cause := effCause))
  let gMid := gRec.logMsg s!"{g.name o} is now attacking {who}"
  have hrec := record_becameAttacking_makes_hadAttackersThisCombat g snap tgt effCause
  have hl := (logMsg_preserves_all gRec s!"{g.name o} is now attacking {who}").1
  have hMidSlice : gMid.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true :=
    hl.toSliceTruePreserved.preserves_slice_any_true hrec.1
  have hMidHad : gMid.hadAttackersThisCombat = true :=
    hl.preserves_hadAttackersThisCombat_of_slice_any hrec.1
  let rest := remaining.extract 1 remaining.size
  let liveRest := rest.filter fun id =>
    (gMid.findObject? id).any (fun o => o.isOnBattlefield && o.status.attacking && !(gMid.legalReselectAttackTargets o).isEmpty)
  have hfinish :
      g.answerChooseOption p resolvingForObj (.attackTarget remaining optional cause) answer =
        Except.ok (match liveRest[0]? with
          | some nextId =>
            let nm := ((gMid.findObject? nextId).map gMid.name).getD "the attacking creature"
            (gMid.change (.pending (.resolutionChoice p (.chooseOption (.attackTarget liveRest optional cause))))).logMsg
              s!"{gMid.playerName p} may reselect what {nm} is attacking"
          | none => gMid.finishResolutionChoice) := by
    have hcond : (!o.isOnBattlefield || !o.status.attacking) = false := by rw [hbf, hatk]; rfl
    have hite : ∀ {α : Type} (t e : α), (if (false = true) then t else e) = e := fun _ _ => by simp
    rcases hchosen with ⟨idx, rfl, hidx⟩ | ⟨tid, rfl, htid⟩
    · unfold answerChooseOption answerChooseOptionCombatAssist
      dsimp only
      rw [hrem]; dsimp only; rw [hfind]; dsimp only
      rw [hcond, hite]
      rw [hidx]; rfl
    · have hmatch3 : ∀ (f1 : Nat → Option AttackTarget) (f2 : ObjectId → Option AttackTarget) (f3 : ChoiceAnswer → Option AttackTarget),
          answerChooseOptionCombatAssist.match_3 (fun _ => Option AttackTarget) (ChoiceAnswer.objects #[tid]) f1 f2 f3 = f2 tid := by
        intro f1 f2 f3
        unfold answerChooseOptionCombatAssist.match_3
        dsimp only [answerChooseOptionCombatAssist._sparseCasesOn_3]
        rfl
      have hfindEq : ∀ (f : AttackTarget → Bool),
          (∀ x, f x = match x with | .planeswalker pid | .battle pid => pid == tid | .player _ => false) →
          (g.legalReselectAttackTargets o).find? f = some tgt := by
        intro f hf
        have hfeq : f = (fun | .planeswalker pid | .battle pid => pid == tid | .player _ => false) := funext hf
        rw [hfeq]; exact htid
      unfold answerChooseOption answerChooseOptionCombatAssist
      dsimp only
      rw [hrem]; dsimp only; rw [hfind]; dsimp only
      rw [hcond, hite, hmatch3]
      rw [hfindEq]
      · rfl
      · intro x; cases x <;> rfl
  refine ⟨gMid, hMidSlice, hMidHad, ?_⟩
  cases hlive : liveRest[0]? with
  | none =>
    right
    rw [hfinish, hlive]
  | some nextId =>
    left
    let nm := ((gMid.findObject? nextId).map gMid.name).getD "the attacking creature"
    let pendNext : Pending := .resolutionChoice p (.chooseOption (.attackTarget liveRest optional cause))
    let msgNext : String := s!"{gMid.playerName p} may reselect what {nm} is attacking"
    let gOut := (gMid.change (.pending pendNext)).logMsg msgNext
    have hp := (change_pending_preserves gMid pendNext).1
    have hlog := (logMsg_preserves_all (gMid.change (.pending pendNext)) msgNext).1
    have hall := hp.trans hlog
    refine ⟨gOut, ?_, hall.toSliceTruePreserved.preserves_slice_any_true hMidSlice,
            hall.preserves_hadAttackersThisCombat_of_slice_any hMidSlice⟩
    rw [hfinish, hlive]

/-! ## Section 5: Turn-Machine Step Advancement, Full Skip Pipeline & Non-Skip Continuation -/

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
chains `.receivePriority` directly. (Whether `hadAttackersThisCombat` remains
`false` depends on whether any creature already entered attacking earlier in
this combat; see
`stepTurnMachineWith_beginStepBody_declareAttackers_departed_preserves_hadAttackersThisCombat`.) -/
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

/-- CR 508.8 / 800.4j: Entering `.beginStepBody .declareAttackers` when the
active player has already left the game satisfies `CombatSlicePreserved`, so
if no creature had already entered attacking earlier this combat
(`g.hadAttackersThisCombat = false`), `hadAttackersThisCombat` stays `false`. -/
theorem stepTurnMachineWith_beginStepBody_declareAttackers_departed_preserves_hadAttackersThisCombat
    (g : Game) (drain : TrampolineDrain) (hover : g.over = false)
    (hdead : g.stillInGame g.activePlayer = false) :
    CombatSlicePreserved g (g.stepTurnMachineWith drain (.beginStepBody .declareAttackers)) ∧
    (g.hadAttackersThisCombat = false →
      (g.stepTurnMachineWith drain (.beginStepBody .declareAttackers)).hadAttackersThisCombat = false) := by
  rw [stepTurnMachineWith_beginStepBody_declareAttackers_departed g drain hover hdead]
  let msg := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.declareAttackers} —"
  have hpres : CombatSlicePreserved g ((g.logMsg msg).chainTask (.driver (.receivePriority (g.logMsg msg).activePlayer))) :=
    (logMsg_preserves_all g msg).1.trans (chainTask_preserves_all _ _).1
  exact ⟨hpres, hpres.preserves_hadAttackersThisCombat_false⟩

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

/-- **End-to-End CR 508.8 Empty-Declaration Skip Composition (General Drain)**:
Starting from `.declareAttackers` with `hadAttackersThisCombat = false` (no
creature put onto the battlefield attacking earlier this combat), `queuedLinkedExile = #[]`,
and `stack = #[]`, if `declareAttackersWith drain p #[] ...` succeeds with `gOut`
for ANY `drain : TrampolineDrain` preserving `CombatSlicePreserved` on the
post-declaration pre-drain state (e.g., `trampolineDrain` via
`trampolineDrain_receivePriority_clean_combatSlicePreserved`, fueled trampoline
drains via `runUntilIdleOrPromptFuelWith_preserves_combatSlice`, or an idle/stopped
drain), and `!gOut.over` with empty mana pools, then
`gOut.stepTurnMachineWith stepDrain .advanceStep` skips `.declareBlockers` and
`.combatDamage` and chains `.driver (.turnStep (.beginStepCont .endOfCombat))`.
(For the unconditional concrete `Game.declareAttackers` / `trampolineDrain`
composition without a drain-preservation parameter, see
`declareAttackers_empty_ok_advanceStep_skips`.) -/
theorem declareAttackersWith_empty_ok_advanceStep_skips
    (g : Game) (drain stepDrain : TrampolineDrain) (p : PlayerId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (gOut : Game)
    (hstep : g.step = .declareAttackers)
    (hnoAtk : g.hadAttackersThisCombat = false)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hdrain : ∀ gPre : Game, CombatSlicePreserved g gPre →
      CombatSlicePreserved gPre (drain gPre 0))
    (hok : g.declareAttackersWith drain p #[] defender each planeswalkers #[] = Except.ok gOut)
    (hover : gOut.over = false)
    (hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := gOut.recordStepEnded .declareAttackers
    gOut.stepTurnMachineWith stepDrain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  rcases declareAttackersWith_empty_ok_preserves_hadAttackersThisCombat
      g drain p defender each planeswalkers gOut hqle hstk hok with
    ⟨gPre, hEq, hpres, _⟩
  have hTotal : CombatSlicePreserved g gOut := by
    rcases hEq with rfl | rfl
    · exact hpres
    · exact hpres.trans (hdrain gPre hpres)
  exact stepTurnMachineWith_advanceStep_declareAttackers_skip_emptyMana gOut stepDrain hover
    (hTotal.step_eq.trans hstep) (hTotal.preserves_hadAttackersThisCombat_false hnoAtk) hmana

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

/-- **End-to-End CR 508.8 Non-Empty-Declaration Non-Skip Composition (Arbitrary
`enlistedPairs` & General Drain)**:
Starting from `.declareAttackers` with `pendingExtraSteps = #[]`,
`queuedLinkedExile = #[]`, and `stack = #[]`, if `commitDeclaredAttackersWith drain`
succeeds with a non-empty `ids` array (`ids.isEmpty = false`) and **arbitrary**
(possibly non-empty) CR 702.154a `enlistedPairs` yielding `gOut` for ANY
`drain : TrampolineDrain` preserving `step`, `pendingExtraSteps`, and
`CombatSliceTruePreserved` across the post-declaration drain (with `!gOut.over`
and empty mana pools), then `gOut.stepTurnMachineWith stepDrain .advanceStep`
does NOT skip — it chains `.driver (.turnStep (.beginStepCont .declareBlockers))`.
(For concrete `trampolineDrain` / `Game.declareAttackers` / post-Enlist
`answerChooseObjects` compositions without a drain-preservation parameter, see
Section 7.) -/
theorem commitDeclaredAttackersWith_nonempty_ok_advanceStep_noSkip
    (g : Game) (drain stepDrain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[])
    (enlistedPairs : Array (ObjectId × ObjectId) := #[])
    (gOut : Game)
    (hstep : g.step = .declareAttackers)
    (hnoExtra : g.pendingExtraSteps = #[])
    (hne : ids.isEmpty = false)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hdrain : ∀ gPre : Game,
      gPre.step = g.step → gPre.pendingExtraSteps = g.pendingExtraSteps →
      gPre.currentCombatEventSlice.any isAttackerEnteredCombatEvent = true →
      (drain gPre 0).step = gPre.step ∧
      (drain gPre 0).pendingExtraSteps = gPre.pendingExtraSteps ∧
      CombatSliceTruePreserved gPre (drain gPre 0))
    (hok : g.commitDeclaredAttackersWith drain p ids defender each planeswalkers exertAttackers enlistedPairs = Except.ok gOut)
    (hover : gOut.over = false)
    (hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := gOut.recordStepEnded .declareAttackers
    gOut.stepTurnMachineWith stepDrain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  rcases commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat
      g drain p ids defender each planeswalkers exertAttackers enlistedPairs gOut hne hqle hstk hok with
    ⟨gPre, hEq, hStepPre, hExtraPre, hSlicePre, hHadPre⟩
  rcases hEq with hEq1 | hEq2
  · rw [hEq1] at hover hmana ⊢
    exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana gPre stepDrain hover
      (hStepPre.trans hstep) hHadPre (by rw [hExtraPre, hnoExtra]; rfl) hmana
  · rcases hdrain gPre hStepPre hExtraPre hSlicePre with ⟨hStepD, hExtraD, hSliceD⟩
    rw [hEq2] at hover hmana ⊢
    exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana (drain gPre 0) stepDrain hover
      (hStepD.trans (hStepPre.trans hstep))
      (hSliceD.preserves_hadAttackersThisCombat_true hSlicePre)
      (by rw [hExtraD, hExtraPre, hnoExtra]; rfl) hmana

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

/-! ## Section 6: Priority Passing & Trampoline Step Integration -/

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
`hadAttackersThisCombat`, and `pendingExtraSteps` identically. (The subsequent
skip/non-skip step transition inside `advanceStep` is proved by
`stepTurnMachineWith_advanceStep_declareAttackers_skip` and
`stepTurnMachineWith_advanceStep_declareAttackers_noSkip`.) -/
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

/-! ## Section 7: Real `trampolineDrain`, Fueled Multi-Step Trampoline Invariants & Real `Game.declareAttackers` / Post-Enlist Compositions -/

/-- Fields invariant across the pure task/priority bookkeeping steps of a clean
CR 117.3 / 704.3 / 603.3b priority-granting cycle (`receivePriority .full` →
`sbaFixpoint` → `receivePriority .afterSba`). -/
structure PriorityCheckCore where
  players : Array Player
  activePlayer : PlayerId
  objects : Array GameObject
  activeEffects : Array (EffectId × ContinuousEffect)
  stack : Array StackEntry
  continuations : Array ContinuationFrame
  waitingTriggers : Array WaitingTrigger
  turnNumber : Nat
  step : Step
  result : Option GameResult
  pending : Pending
  afterRandom : AfterRandom
  currentBatch : Option (BatchId × Option EventCause)
  proposedSpell : Option ProposedSpell
  queuedLinkedExile : Array ObjectId
  idxSig : ObjIndexSig

/-- Extract the `PriorityCheckCore` projection from a `Game`. -/
def priorityCheckCore (g : Game) : PriorityCheckCore where
  players := g.players
  activePlayer := g.activePlayer
  objects := g.objects
  activeEffects := g.activeEffects
  stack := g.stack
  continuations := g.continuations
  waitingTriggers := g.waitingTriggers
  turnNumber := g.turnNumber
  step := g.step
  result := g.result
  pending := g.pending
  afterRandom := g.afterRandom
  currentBatch := g.currentBatch
  proposedSpell := g.proposedSpell
  queuedLinkedExile := g.queuedLinkedExile
  idxSig := objIndexSig g.stateIndex

private theorem pushEvent_priorityCheckCore (g : Game) (ev : GameEvent) :
    priorityCheckCore (g.pushEvent ev) = priorityCheckCore g := by
  unfold priorityCheckCore
  congr 1
  exact pushEvent_objIndexSig g ev

private theorem combatSlicePreserved_withTaskMeta (g : Game) (tb : Option Nat) (sd : Array Nat) :
    CombatSlicePreserved g { g with taskInsertBase := tb, taskStopDepths := sd } :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun _ hi hge => absurd hi (Nat.not_lt.mpr hge), fun h => h⟩

private theorem combatSlicePreserved_of_withTaskMeta (g : Game) (tb : Option Nat) (sd : Array Nat) :
    CombatSlicePreserved { g with taskInsertBase := tb, taskStopDepths := sd } g :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun _ hi hge => absurd hi (Nat.not_lt.mpr hge), fun h => h⟩

private theorem priorityInstead_eq_of_players {g1 g2 : Game} (hpl : g1.players = g2.players) (p : PlayerId) :
    g1.priorityInstead p = g2.priorityInstead p := by
  have hstill : g1.stillInGame p = g2.stillInGame p := by
    unfold stillInGame Game.HasPlayer Game.playerOf; simp only [hpl]; rfl
  have hgo : ∀ (n k : Nat), g1.players.size + 1 - k ≤ n → nextLivingGo g1 p k = nextLivingGo g2 p k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hgt : ¬(k ≤ g1.players.size) := by omega
      have hgt2 : ¬(k ≤ g2.players.size) := by rw [← hpl]; exact hgt
      unfold nextLivingGo
      simp only [hgt, hgt2, ↓reduceDIte]
    | succ m ih =>
      intro k hk
      unfold nextLivingGo
      by_cases hle : k ≤ g1.players.size
      · have hle2 : k ≤ g2.players.size := by rw [← hpl]; exact hle
        simp only [hle, hle2, ↓reduceDIte]
        by_cases hpos : 0 < k
        · simp only [hpos, ↓reduceDIte]
          have hcond : ∀ (h1 : (p.idx + k) % g1.players.size < g1.players.size)
              (h2 : (p.idx + k) % g2.players.size < g2.players.size),
              (!(g1.players[(p.idx + k) % g1.players.size]'h1).lost &&
                !(g1.players[(p.idx + k) % g1.players.size]'h1).leftTheGame) =
              (!(g2.players[(p.idx + k) % g2.players.size]'h2).lost &&
                !(g2.players[(p.idx + k) % g2.players.size]'h2).leftTheGame) := by
            intro h1 h2; simp only [hpl]
          dsimp only [Game.playerOf]
          have hite : ∀ (c1 c2 : Bool) (t1 t2 e1 e2 : PlayerId),
              c1 = c2 → t1 = t2 → e1 = e2 → (if c1 = true then t1 else e1) = (if c2 = true then t2 else e2) := by
            intro c1 c2 t1 t2 e1 e2 hc ht he; subst hc; subst ht; subst he; rfl
          exact hite _ _ _ _ _ _ (hcond _ _) (by simp only [hpl]) (ih (k + 1) (by omega))
        · simp only [hpos, ↓reduceDIte]
          exact ih (k + 1) (by omega)
      · have hle2 : ¬(k ≤ g2.players.size) := by rw [← hpl]; exact hle
        simp only [hle, hle2, ↓reduceDIte]
  unfold priorityInstead nextLiving
  rw [hstill, hgo (g1.players.size + 1) 1 (by omega)]

private theorem apnapPlayers_eq_of_players_active {g1 g2 : Game} (hpl : g1.players = g2.players)
    (hap : g1.activePlayer = g2.activePlayer) :
    g1.apnapPlayers = g2.apnapPlayers := by
  have hteam : ∀ q, g1.teamMembers q = g2.teamMembers q := by
    intro q; unfold teamMembers; simp only [hpl]
  have hadd : ∀ members seen out, apnapAddTeam g1 members seen out = apnapAddTeam g2 members seen out := by
    intro members seen out
    unfold apnapAddTeam Game.playerOf
    simp only [hpl]
  have hloop : ∀ (n start offset : Nat) (h1 : 0 < g1.players.size) (h2 : 0 < g2.players.size)
      (seen out : Array PlayerId), g1.players.size - offset ≤ n →
      apnapPlayersLoop g1 start h1 offset seen out = apnapPlayersLoop g2 start h2 offset seen out := by
    intro n
    induction n with
    | zero =>
      intro start offset h1 h2 seen out hle
      have hge1 : ¬(offset < g1.players.size) := by omega
      have hge2 : ¬(offset < g2.players.size) := by rw [← hpl]; exact hge1
      unfold apnapPlayersLoop
      simp only [hge1, hge2, ↓reduceIte]
    | succ m ih =>
      intro start offset h1 h2 seen out hle
      unfold apnapPlayersLoop
      by_cases hlt : offset < g1.players.size
      · have hlt2 : offset < g2.players.size := by rw [← hpl]; exact hlt
        simp only [hlt2, ↓reduceIte, hpl, hteam, hadd]
        exact ih start (offset + 1) h1 h2 _ _ (by omega)
      · have hlt2 : ¬(offset < g2.players.size) := by rw [← hpl]; exact hlt
        simp only [hlt, hlt2, ↓reduceIte]
  unfold apnapPlayers
  by_cases hpos : 0 < g1.players.size
  · have hpos2 : 0 < g2.players.size := by rw [← hpl]; exact hpos
    simp only [hpos2, ↓reduceDIte, hap, hteam, hpl]
    exact hloop g1.players.size _ 0 hpos hpos2 #[] #[] (by omega)
  · have hpos2 : ¬(0 < g2.players.size) := by rw [← hpl]; exact hpos
    simp only [hpos, hpos2, ↓reduceDIte]

private theorem change_popTask_preserves_all (g : Game) :
    CombatSlicePreserved g (g.change .popTask) ∧
    priorityCheckCore (g.change .popTask) = priorityCheckCore g ∧
    (g.change .popTask).tasks = g.tasks.pop ∧
    (g.change .popTask).taskStopDepths = g.taskStopDepths.map (min · g.tasks.pop.size) ∧
    (g.change .popTask).taskInsertBase = g.taskInsertBase.map (min · g.tasks.pop.size) :=
  ⟨(change_clean_engine_preserves g .popTask rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl).1,
   pushEvent_priorityCheckCore g _, rfl, rfl, rfl⟩

private theorem change_pushTask_meta (g : Game) (fr : TaskFrame) :
    CombatSlicePreserved g (g.change (.pushTask fr)) ∧
    priorityCheckCore (g.change (.pushTask fr)) = priorityCheckCore g ∧
    (g.change (.pushTask fr)).tasks = g.tasks.push fr ∧
    (g.change (.pushTask fr)).taskStopDepths = g.taskStopDepths ∧
    (g.change (.pushTask fr)).taskInsertBase = g.taskInsertBase :=
  ⟨(change_pushTask_preserves g fr).1, pushEvent_priorityCheckCore g _, rfl, rfl, rfl⟩

private theorem change_insertTask_meta (g : Game) (idx : Nat) (fr : TaskFrame) :
    CombatSlicePreserved g (g.change (.insertTask idx fr)) ∧
    priorityCheckCore (g.change (.insertTask idx fr)) = priorityCheckCore g ∧
    (g.change (.insertTask idx fr)).tasks =
      (let pos := min idx g.tasks.size; g.tasks.extract 0 pos ++ #[fr] ++ g.tasks.extract pos g.tasks.size) ∧
    (g.change (.insertTask idx fr)).taskStopDepths =
      g.taskStopDepths.map (fun s => if min idx g.tasks.size < s then s + 1 else s) ∧
    (g.change (.insertTask idx fr)).taskInsertBase =
      g.taskInsertBase.map (fun b => if min idx g.tasks.size < b then b + 1 else b) :=
  ⟨(change_insertTask_preserves g idx fr).1, pushEvent_priorityCheckCore g _, rfl, rfl, rfl⟩

private theorem change_setTasks_preserves_all (g : Game) (ts : Array TaskFrame) :
    CombatSlicePreserved g (g.change (.setTasks ts)) ∧ batchMeta (g.change (.setTasks ts)) = batchMeta g :=
  change_clean_engine_preserves g (.setTasks ts) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl

private theorem appendDepartedManyToTasks_preserves_all (g : Game) (dep : Array PlayerId) :
    CombatSlicePreserved g (g.appendDepartedManyToTasks dep) ∧
    batchMeta (g.appendDepartedManyToTasks dep) = batchMeta g := by
  unfold appendDepartedManyToTasks
  split
  · exact ⟨CombatSlicePreserved.refl g, rfl⟩
  · dsimp only; split
    · exact ⟨CombatSlicePreserved.refl g, rfl⟩
    · exact change_setTasks_preserves_all g _

private theorem change_priority_meta (g : Game) (p : PlayerId) :
    CombatSlicePreserved g (g.change (.priority p)) ∧
    priorityCheckCore (g.change (.priority p)) = priorityCheckCore g ∧
    (g.change (.priority p)).tasks = g.tasks ∧
    (g.change (.priority p)).taskStopDepths = g.taskStopDepths :=
  ⟨(change_clean_engine_preserves g (.priority p) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl).1,
   pushEvent_priorityCheckCore g _, rfl, rfl⟩

private theorem change_consecutivePasses_meta (g : Game) (n : Nat) :
    CombatSlicePreserved g (g.change (.consecutivePasses n)) ∧
    priorityCheckCore (g.change (.consecutivePasses n)) = priorityCheckCore g ∧
    (g.change (.consecutivePasses n)).tasks = g.tasks ∧
    (g.change (.consecutivePasses n)).taskStopDepths = g.taskStopDepths :=
  ⟨(change_clean_engine_preserves g (.consecutivePasses n) rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl).1,
   pushEvent_priorityCheckCore g _, rfl, rfl⟩

private theorem logMsg_meta (g : Game) (msg : String) :
    CombatSlicePreserved g (g.logMsg msg) ∧
    priorityCheckCore (g.logMsg msg) = priorityCheckCore g ∧
    (g.logMsg msg).tasks = g.tasks ∧
    (g.logMsg msg).taskStopDepths = g.taskStopDepths :=
  ⟨(logMsg_preserves_all g msg).1, pushEvent_priorityCheckCore g _, rfl, rfl⟩

private theorem change_pending_meta (g : Game) (pend : Pending) :
    CombatSlicePreserved g (g.change (.pending pend)) ∧
    priorityCheckCore (g.change (.pending pend)) = { priorityCheckCore g with pending := pend } ∧
    (g.change (.pending pend)).tasks = g.tasks ∧
    (g.change (.pending pend)).taskStopDepths = g.taskStopDepths :=
  ⟨(change_pending_preserves g pend).1,
   by
     have h : g.change (.pending pend) = { g.pushEvent (GameEvent.engine g.turnNumber (.pending pend)) with pending := pend } := rfl
     have hset : ∀ (st : Game), priorityCheckCore { st with pending := pend } =
         { priorityCheckCore st with pending := pend } := fun _ => rfl
     rw [h, hset, pushEvent_priorityCheckCore],
   rfl, rfl⟩

private theorem change_popContinuationFrame_preserves (g : Game) :
    CombatSlicePreserved g (g.change .popContinuationFrame) ∧
    (g.change .popContinuationFrame).result = g.result ∧
    (g.change .popContinuationFrame).pending = g.pending ∧
    (g.change .popContinuationFrame).proposedSpell = g.proposedSpell :=
  ⟨(change_clean_engine_preserves g .popContinuationFrame rfl rfl rfl rfl rfl rfl (pushEvent_objIndexSig g _) rfl rfl).1,
   rfl, rfl, rfl⟩

private theorem popEmptyContinuationFrames_preserves (g : Game) :
    CombatSlicePreserved g g.popEmptyContinuationFrames ∧
    g.popEmptyContinuationFrames.result = g.result ∧
    g.popEmptyContinuationFrames.pending = g.pending ∧
    g.popEmptyContinuationFrames.proposedSpell = g.proposedSpell := by
  unfold popEmptyContinuationFrames
  suffices ∀ (fuel : Nat) (st : Game),
      CombatSlicePreserved st (popEmptyContinuationFramesAux st fuel) ∧
      (popEmptyContinuationFramesAux st fuel).result = st.result ∧
      (popEmptyContinuationFramesAux st fuel).pending = st.pending ∧
      (popEmptyContinuationFramesAux st fuel).proposedSpell = st.proposedSpell from this g.continuations.size g
  intro fuel
  induction fuel with
  | zero => intro st; exact ⟨CombatSlicePreserved.refl st, rfl, rfl, rfl⟩
  | succ f ih =>
    intro st
    unfold popEmptyContinuationFramesAux
    split
    · cases st.continuations.back? with
      | none => exact ⟨CombatSlicePreserved.refl st, rfl, rfl, rfl⟩
      | some fr =>
        dsimp only; split
        · have h1 := change_popContinuationFrame_preserves st
          have h2 := ih (st.change .popContinuationFrame)
          exact ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
        · exact ⟨CombatSlicePreserved.refl st, rfl, rfl, rfl⟩
    · exact ⟨CombatSlicePreserved.refl st, rfl, rfl, rfl⟩

private theorem popEmptyTopContinuationFrames_preserves (g : Game) :
    CombatSlicePreserved g g.popEmptyTopContinuationFrames := by
  unfold popEmptyTopContinuationFrames
  suffices ∀ (k fuel : Nat) (st : Game), CombatSlicePreserved st (popEmptyTopContinuationFramesAux k st fuel) from
    this _ g.continuations.size g
  intro k fuel
  induction fuel with
  | zero => intro st; exact CombatSlicePreserved.refl st
  | succ f ih =>
    intro st
    unfold popEmptyTopContinuationFramesAux
    split
    · exact (change_popContinuationFrame_preserves st).1.trans (ih (st.change .popContinuationFrame))
    · exact CombatSlicePreserved.refl st

private theorem popEmptyTopContinuationFrames_of_empty (g : Game) (hemp : g.continuations = #[]) :
    g.popEmptyTopContinuationFrames = g := by
  unfold popEmptyTopContinuationFrames
  rw [hemp]
  rfl

private theorem flushPendingPfeCheck_priorityCheckCore (g : Game) (keepStillPlayable : Bool := false) :
    priorityCheckCore (g.flushPendingPfeCheck keepStillPlayable) = priorityCheckCore g ∧
    (g.flushPendingPfeCheck keepStillPlayable).tasks = g.tasks ∧
    (g.flushPendingPfeCheck keepStillPlayable).taskStopDepths = g.taskStopDepths ∧
    (g.flushPendingPfeCheck keepStillPlayable).delayedTriggers = g.delayedTriggers := by
  have hclear_eq : ∀ (st : Game) (xs : Array ObjectId),
      recordEngineInline st (.clearPfeCheck xs) =
        let s := st.pushEvent (GameEvent.engine st.turnNumber (.clearPfeCheck xs))
        if xs.isEmpty then s else { s with pendingPfeCheck := s.pendingPfeCheck.filter (fun id => !xs.contains id) } :=
    fun _ _ => rfl
  have hclear : ∀ (st : Game) (xs : Array ObjectId),
      priorityCheckCore (recordEngineInline st (.clearPfeCheck xs)) = priorityCheckCore st ∧
      (recordEngineInline st (.clearPfeCheck xs)).tasks = st.tasks ∧
      (recordEngineInline st (.clearPfeCheck xs)).taskStopDepths = st.taskStopDepths ∧
      (recordEngineInline st (.clearPfeCheck xs)).delayedTriggers = st.delayedTriggers := by
    intro st xs
    rw [hclear_eq]
    dsimp only
    split <;> exact ⟨pushEvent_priorityCheckCore st _, rfl, rfl, rfl⟩
  have hlog : ∀ (st : Game) (oid : ObjectId) (nm : String),
      priorityCheckCore (recordEngineInline st (.logPlayFromExileExpired oid nm)) = priorityCheckCore st ∧
      (recordEngineInline st (.logPlayFromExileExpired oid nm)).tasks = st.tasks ∧
      (recordEngineInline st (.logPlayFromExileExpired oid nm)).taskStopDepths = st.taskStopDepths ∧
      (recordEngineInline st (.logPlayFromExileExpired oid nm)).delayedTriggers = st.delayedTriggers :=
    fun st _ _ => ⟨pushEvent_priorityCheckCore st _, rfl, rfl, rfl⟩
  have hstep : ∀ (st : Game) (acc : Array ObjectId) (oid : ObjectId),
      let r := (flushPfeStep keepStillPlayable (st, acc) oid).1
      priorityCheckCore r = priorityCheckCore st ∧ r.tasks = st.tasks ∧
      r.taskStopDepths = st.taskStopDepths ∧ r.delayedTriggers = st.delayedTriggers := by
    intro st acc oid
    unfold flushPfeStep; dsimp only
    cases st.findObject? oid with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some o =>
      dsimp only; split
      · split
        · exact hlog st oid (st.name o)
        · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
  have hfold : ∀ (ls : List ObjectId) (p : Game × Array ObjectId),
      let r := (ls.foldl (flushPfeStep keepStillPlayable) p).1
      priorityCheckCore r = priorityCheckCore p.1 ∧ r.tasks = p.1.tasks ∧
      r.taskStopDepths = p.1.taskStopDepths ∧ r.delayedTriggers = p.1.delayedTriggers := by
    intro ls
    induction ls with
    | nil => intro _; exact ⟨rfl, rfl, rfl, rfl⟩
    | cons oid rest ih =>
      intro p
      simp only [List.foldl_cons]
      have h1 := hstep p.1 p.2 oid
      have h2 := ih (flushPfeStep keepStillPlayable p oid)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  unfold flushPendingPfeCheck
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only
    have hf : let r := (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).1
        priorityCheckCore r = priorityCheckCore g ∧ r.tasks = g.tasks ∧
        r.taskStopDepths = g.taskStopDepths ∧ r.delayedTriggers = g.delayedTriggers := by
      rw [← Array.foldl_toList]; exact hfold g.pendingPfeCheck.toList (g, #[])
    split
    · exact hf
    · have hcl := hclear (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).1
        (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).2
      exact ⟨hcl.1.trans hf.1, hcl.2.1.trans hf.2.1, hcl.2.2.1.trans hf.2.2.1, hcl.2.2.2.trans hf.2.2.2⟩

/-- CR 508.8 (Trampoline Exit Bookkeeping):
`finishRunUntilIdleOrPromptWith` — popping `taskStopDepths`, remapping
`taskInsertBase`, popping empty continuation frames, and flushing
`pendingPfeCheck` — satisfies `CombatSlicePreserved` whenever no orphaned
`proposedSpell` triggers proposal reversal (in particular, whenever
`g.proposedSpell = none`, `g.over = true`, `g.pending ≠ .none`, or
`g.afterRandom ≠ .none`). -/
theorem finishRunUntilIdleOrPromptWith_combatSlicePreserved (g : Game)
    (drain : TrampolineDrain) (prevBase : Option Nat) (preTasks : Array TaskFrame)
    (hnoOrphan : g.proposedSpell = none ∨ g.over = true ∨ g.pending ≠ .none ∨ g.afterRandom ≠ .none) :
    CombatSlicePreserved g (finishRunUntilIdleOrPromptWith g drain prevBase preTasks) := by
  unfold finishRunUntilIdleOrPromptWith
  dsimp only
  let g1 : Game := { g.popStopDepth with taskInsertBase := prevBase.map (Game.remapTaskInsertBase preTasks g.popStopDepth.tasks) }
  have h1 : CombatSlicePreserved g g1 := combatSlicePreserved_withTaskMeta g _ _
  have h1Res : g1.result = g.result := rfl
  have h1Pend : g1.pending = g.pending := rfl
  have h1Rand : g1.afterRandom = g.afterRandom := rfl
  have h1Prop : g1.proposedSpell = g.proposedSpell := rfl
  by_cases hskip : (g.activeStopDepth != 0 || g1.suppressInteractiveReplay) = true
  · simp only [g1, hskip, ↓reduceIte]
    exact h1
  · simp only [g1, hskip, Bool.false_eq_true, ↓reduceIte]
    have hfin : ∀ (st : Game) (c : Bool) (thenBranch : Game),
        CombatSlicePreserved g st → c = false →
        CombatSlicePreserved g (if c = true then thenBranch else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) := by
      intro st c tb hst hc
      rw [hc]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact hst.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat st st.hasPendingPfeWork).1
    by_cases hrand : g.afterRandom = .none
    · let g2 : Game :=
        if !g1.over && g1.pending == .none && g1.afterRandom == .none then
          g1.popEmptyContinuationFrames
        else g1
      have h2 : CombatSlicePreserved g1 g2 ∧ g2.result = g.result ∧
          g2.pending = g.pending ∧ g2.proposedSpell = g.proposedSpell := by
        dsimp only [g2]; split
        · have hp := popEmptyContinuationFrames_preserves g1
          exact ⟨hp.1, hp.2.1.trans h1Res, hp.2.2.1.trans h1Pend, hp.2.2.2.trans h1Prop⟩
        · exact ⟨CombatSlicePreserved.refl g1, h1Res, h1Pend, h1Prop⟩
      have h2Over : g2.over = g.over := by unfold Game.over; rw [h2.2.1]
      have hrevFalse : (!g2.over && g2.pending == .none && g2.afterRandom == .none &&
          g2.proposedSpell.any (fun prop => !g2.stillInGame prop.caster || (g2.findObject? prop.spellId).isNone)) = false := by
        rcases hnoOrphan with hprop | hover | hpend | hrandNe
        · rw [h2.2.2.2, hprop]; simp
        · rw [h2Over, hover]; simp
        · have hne : (g2.pending == .none) = false := by
            rw [h2.2.2.1]
            cases hp : g.pending with
            | none => exact absurd hp hpend
            | _ => rfl
          simp [hne]
        · exact absurd hrand hrandNe
      exact hfin g2 _ _ (h1.trans h2.1) hrevFalse
    · have hrandNe : (g1.afterRandom == .none) = false := by
        rw [h1Rand]
        cases hr : g.afterRandom with
        | none => exact absurd hr hrand
        | _ => rfl
      have hcondPop : (!g1.over && g1.pending == .none && g1.afterRandom == .none) = false := by
        simp [hrandNe]
      have hstepPop : ∀ (st : Game) (c : Bool) (tb : Game), c = false →
          (if c = true then tb else st) = st := fun _ _ _ hc => by rw [hc]; rfl
      have h2Eq : (if (!g1.over && g1.pending == .none && g1.afterRandom == .none) = true then
          g1.popEmptyContinuationFrames else g1) = g1 := hstepPop g1 _ _ hcondPop
      show CombatSlicePreserved g (let g2 := if !g1.over && g1.pending == .none && g1.afterRandom == .none then g1.popEmptyContinuationFrames else g1
          if (!g2.over && g2.pending == .none && g2.afterRandom == .none &&
              g2.proposedSpell.any (fun prop => !g2.stillInGame prop.caster || (g2.findObject? prop.spellId).isNone)) = true then
            _
          else g2.flushPendingPfeCheck (keepStillPlayable := g2.hasPendingPfeWork))
      dsimp only
      rw [h2Eq]
      exact hfin g1 _ _ h1 (by simp [hrandNe])

/-- CR 508.8 (General Single-Step Trampoline `CombatSlicePreserved` Induction Step):
One iteration of `stepTrampolineOnceWith` satisfies `CombatSlicePreserved`
whenever each runnable task frame (and over-game finalization / checkpoint replay)
satisfies `CombatSlicePreserved`. -/
theorem stepTrampolineOnceWith_preserves_combatSlice (g : Game) (drain : TrampolineDrain)
    (hstep : ∀ (st : Game) (fr : TaskFrame), CombatSlicePreserved st (st.stepTaskFrameWith drain fr))
    (hfin : ∀ (st : Game), CombatSlicePreserved st (st.finalizeOverTrampolineWith drain))
    (hckpt : ∀ (st : Game) (c : CheckpointReplayState),
      CombatSlicePreserved st (st.stepWorkStepWith drain (.continueCheckpointReplay c))) :
    CombatSlicePreserved g (g.stepTrampolineOnceWith drain).1 := by
  unfold stepTrampolineOnceWith
  dsimp only
  split
  · cases continueCheckpointReplayState? g.tasks.back? with
    | none => exact hfin g
    | some st =>
      dsimp only; split
      · have hpop := (change_popTask_preserves_all g).1
        have hwf : ∀ (s : Game), CombatSlicePreserved s
            (s.withFreshTaskScope fun s0 => (s0.stepWorkStepWith drain (.continueCheckpointReplay st), ())).1 := by
          intro s
          unfold withFreshTaskScope
          dsimp only
          exact ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).trans
            (hckpt { s with taskInsertBase := some s.tasks.size } st)).trans
            (combatSlicePreserved_withTaskMeta _ _ _)
        exact hpop.trans (hwf (g.change .popTask))
      · exact CombatSlicePreserved.refl g
  · split
    · exact CombatSlicePreserved.refl g
    · cases g.tasks.back? with
      | none => exact CombatSlicePreserved.refl g
      | some fr =>
        cases fr with
        | proposalScope a b c => exact CombatSlicePreserved.refl g
        | work w =>
          dsimp only
          have h1 := (popEmptyTopContinuationFrames_preserves g).trans (change_popTask_preserves_all _).1
          have h2 : ∀ (s : Game), CombatSlicePreserved s
              (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.work w), ())).1 := by
            intro s; unfold withFreshTaskScope; dsimp only
            exact ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).trans
              (hstep { s with taskInsertBase := some s.tasks.size } (.work w))).trans
              (combatSlicePreserved_withTaskMeta _ _ _)
          have h12 := h1.trans (h2 _)
          split
          · exact h12
          · exact h12.trans (appendDepartedManyToTasks_preserves_all _ _).1
        | interp st =>
          dsimp only
          have h1 := (popEmptyTopContinuationFrames_preserves g).trans (change_popTask_preserves_all _).1
          have h2 : ∀ (s : Game), CombatSlicePreserved s
              (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.interp st), ())).1 := by
            intro s; unfold withFreshTaskScope; dsimp only
            exact ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).trans
              (hstep { s with taskInsertBase := some s.tasks.size } (.interp st))).trans
              (combatSlicePreserved_withTaskMeta _ _ _)
          have h12 := h1.trans (h2 _)
          split
          · exact h12
          · exact h12.trans (appendDepartedManyToTasks_preserves_all _ _).1
        | sbaFixpoint st =>
          dsimp only
          have h1 := (popEmptyTopContinuationFrames_preserves g).trans (change_popTask_preserves_all _).1
          have h2 : ∀ (s : Game), CombatSlicePreserved s
              (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.sbaFixpoint st), ())).1 := by
            intro s; unfold withFreshTaskScope; dsimp only
            exact ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).trans
              (hstep { s with taskInsertBase := some s.tasks.size } (.sbaFixpoint st))).trans
              (combatSlicePreserved_withTaskMeta _ _ _)
          have h12 := h1.trans (h2 _)
          split
          · exact h12
          · exact h12.trans (appendDepartedManyToTasks_preserves_all _ _).1
        | driver d =>
          dsimp only
          have h1 := (popEmptyTopContinuationFrames_preserves g).trans (change_popTask_preserves_all _).1
          have h2 : ∀ (s : Game), CombatSlicePreserved s
              (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.driver d), ())).1 := by
            intro s; unfold withFreshTaskScope; dsimp only
            exact ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).trans
              (hstep { s with taskInsertBase := some s.tasks.size } (.driver d))).trans
              (combatSlicePreserved_withTaskMeta _ _ _)
          have h12 := h1.trans (h2 _)
          split
          · exact h12
          · exact h12.trans (appendDepartedManyToTasks_preserves_all _ _).1

/-- CR 508.8 (General Multi-Step Fueled Trampoline `CombatSlicePreserved`):
For any `fuel : Nat`, `runTrampolineLoopFuelWith g drain fuel` satisfies
`CombatSlicePreserved g (g.runTrampolineLoopFuelWith drain fuel).1` whenever each
trampoline step preserves `CombatSlicePreserved`. -/
theorem runTrampolineLoopFuelWith_preserves_combatSlice (drain : TrampolineDrain)
    (hstep : ∀ (st : Game) (fr : TaskFrame), CombatSlicePreserved st (st.stepTaskFrameWith drain fr))
    (hfin : ∀ (st : Game), CombatSlicePreserved st (st.finalizeOverTrampolineWith drain))
    (hckpt : ∀ (st : Game) (c : CheckpointReplayState),
      CombatSlicePreserved st (st.stepWorkStepWith drain (.continueCheckpointReplay c))) :
    ∀ (fuel : Nat) (g : Game), CombatSlicePreserved g (g.runTrampolineLoopFuelWith drain fuel).1
  | 0, g => CombatSlicePreserved.refl g
  | fuel + 1, g => by
    unfold runTrampolineLoopFuelWith
    have h1 := stepTrampolineOnceWith_preserves_combatSlice g drain hstep hfin hckpt
    cases hst : g.stepTrampolineOnceWith drain with
    | mk g1 stopped =>
      rw [hst] at h1
      dsimp only at h1 ⊢
      cases stopped with
      | true => exact h1
      | false => exact h1.trans (runTrampolineLoopFuelWith_preserves_combatSlice drain hstep hfin hckpt fuel g1)

/-- CR 508.8 (General Multi-Step Fueled `runUntilIdleOrPromptFuelWith` Preservation):
For any `fuel : Nat` and `stopDepth`, `runUntilIdleOrPromptFuelWith g drain stopDepth fuel`
— including `pushStopDepth`, bounded stepping, `popStopDepth`, `remapTaskInsertBase`,
`popEmptyContinuationFrames`, and `flushPendingPfeCheck` — satisfies
`CombatSlicePreserved` whenever each trampoline step preserves `CombatSlicePreserved`
and no orphaned `proposedSpell` exists at exit. -/
theorem runUntilIdleOrPromptFuelWith_preserves_combatSlice (g : Game) (drain : TrampolineDrain)
    (stopDepth fuel : Nat)
    (hstep : ∀ (st : Game) (fr : TaskFrame), CombatSlicePreserved st (st.stepTaskFrameWith drain fr))
    (hfin : ∀ (st : Game), CombatSlicePreserved st (st.finalizeOverTrampolineWith drain))
    (hckpt : ∀ (st : Game) (c : CheckpointReplayState),
      CombatSlicePreserved st (st.stepWorkStepWith drain (.continueCheckpointReplay c)))
    (hnoOrphan :
      let g1 := (({ g with taskInsertBase := none }).pushStopDepth stopDepth |>.runTrampolineLoopFuelWith drain fuel).1
      g1.proposedSpell = none ∨ g1.over = true ∨ g1.pending ≠ .none ∨ g1.afterRandom ≠ .none) :
    CombatSlicePreserved g (g.runUntilIdleOrPromptFuelWith drain stopDepth fuel).1 := by
  unfold runUntilIdleOrPromptFuelWith
  dsimp only at hnoOrphan ⊢
  let g0 := ({ g with taskInsertBase := none }).pushStopDepth stopDepth
  have h0 : CombatSlicePreserved g g0 := combatSlicePreserved_withTaskMeta g none _
  have hloop := runTrampolineLoopFuelWith_preserves_combatSlice drain hstep hfin hckpt fuel g0
  have hexit := finishRunUntilIdleOrPromptWith_combatSlicePreserved
    (g0.runTrampolineLoopFuelWith drain fuel).1 drain g.taskInsertBase g.tasks hnoOrphan
  exact (h0.trans hloop).trans hexit

/-- CR 508.8 (General Multi-Step Fueled `runUntilIdleOrPromptFuelWith` Monotonic
`CombatSliceTruePreserved`):
For any `fuel : Nat` and `stopDepth`, whenever each trampoline step preserves
`step`, `pendingExtraSteps`, and `CombatSliceTruePreserved`,
`runUntilIdleOrPromptFuelWith` preserves `step`, `pendingExtraSteps`,
`currentCombatEventSlice.any isAttackerEnteredCombatEvent = true`, and
`hadAttackersThisCombat = true` all the way past `finishRunUntilIdleOrPromptWith`. -/
theorem runUntilIdleOrPromptFuelWith_preserves_sliceTrue (g : Game) (drain : TrampolineDrain)
    (stopDepth fuel : Nat)
    (hstep : ∀ (st : Game) (fr : TaskFrame),
      (st.stepTaskFrameWith drain fr).step = st.step ∧
      (st.stepTaskFrameWith drain fr).pendingExtraSteps = st.pendingExtraSteps ∧
      CombatSliceTruePreserved st (st.stepTaskFrameWith drain fr))
    (hfin : ∀ (st : Game),
      (st.finalizeOverTrampolineWith drain).step = st.step ∧
      (st.finalizeOverTrampolineWith drain).pendingExtraSteps = st.pendingExtraSteps ∧
      CombatSliceTruePreserved st (st.finalizeOverTrampolineWith drain))
    (hckpt : ∀ (st : Game) (c : CheckpointReplayState),
      (st.stepWorkStepWith drain (.continueCheckpointReplay c)).step = st.step ∧
      (st.stepWorkStepWith drain (.continueCheckpointReplay c)).pendingExtraSteps = st.pendingExtraSteps ∧
      CombatSliceTruePreserved st (st.stepWorkStepWith drain (.continueCheckpointReplay c)))
    (hnoOrphan :
      let g1 := (({ g with taskInsertBase := none }).pushStopDepth stopDepth |>.runTrampolineLoopFuelWith drain fuel).1
      g1.proposedSpell = none ∨ g1.over = true ∨ g1.pending ≠ .none ∨ g1.afterRandom ≠ .none) :
    let gOut := (g.runUntilIdleOrPromptFuelWith drain stopDepth fuel).1
    gOut.step = g.step ∧
    gOut.pendingExtraSteps = g.pendingExtraSteps ∧
    CombatSliceTruePreserved g gOut := by
  have hstep1 : ∀ st : Game,
      (st.stepTrampolineOnceWith drain).1.step = st.step ∧
      (st.stepTrampolineOnceWith drain).1.pendingExtraSteps = st.pendingExtraSteps ∧
      CombatSliceTruePreserved st (st.stepTrampolineOnceWith drain).1 := by
    intro st
    unfold stepTrampolineOnceWith; dsimp only
    split
    · cases continueCheckpointReplayState? st.tasks.back? with
      | none => exact hfin st
      | some c =>
        dsimp only; split
        · have hpop := (change_popTask_preserves_all st).1
          let s := st.change .popTask
          have hc := hckpt { s with taskInsertBase := some s.tasks.size } c
          exact ⟨hc.1.trans hpop.step_eq, hc.2.1.trans hpop.extraSteps_eq,
                 ((hpop.toSliceTruePreserved.trans (combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).toSliceTruePreserved).trans
                   hc.2.2).trans (combatSlicePreserved_withTaskMeta _ _ _).toSliceTruePreserved⟩
        · exact ⟨rfl, rfl, CombatSliceTruePreserved.refl st⟩
    · split
      · exact ⟨rfl, rfl, CombatSliceTruePreserved.refl st⟩
      · cases st.tasks.back? with
        | none => exact ⟨rfl, rfl, CombatSliceTruePreserved.refl st⟩
        | some fr =>
          cases fr with
          | proposalScope a b c => exact ⟨rfl, rfl, CombatSliceTruePreserved.refl st⟩
          | work w =>
            dsimp only
            have h1 := (popEmptyTopContinuationFrames_preserves st).trans (change_popTask_preserves_all _).1
            have h2 : ∀ (s : Game),
                let r := (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.work w), ())).1
                r.step = s.step ∧ r.pendingExtraSteps = s.pendingExtraSteps ∧ CombatSliceTruePreserved s r := by
              intro s; unfold withFreshTaskScope; dsimp only
              have hs := hstep { s with taskInsertBase := some s.tasks.size } (.work w)
              exact ⟨hs.1, hs.2.1,
                ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).toSliceTruePreserved.trans hs.2.2).trans
                  (combatSlicePreserved_withTaskMeta _ _ _).toSliceTruePreserved⟩
            have h12 := h2 (st.popEmptyTopContinuationFrames.change .popTask)
            have hA : (let r := ((st.popEmptyTopContinuationFrames.change .popTask).withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.work w), ())).1
                r.step = st.step ∧ r.pendingExtraSteps = st.pendingExtraSteps ∧ CombatSliceTruePreserved st r) :=
              ⟨h12.1.trans h1.step_eq, h12.2.1.trans h1.extraSteps_eq, h1.toSliceTruePreserved.trans h12.2.2⟩
            split
            · exact hA
            · exact (fun hd => ⟨hd.step_eq.trans hA.1, hd.extraSteps_eq.trans hA.2.1, hA.2.2.trans hd.toSliceTruePreserved⟩)
                (appendDepartedManyToTasks_preserves_all _ _).1
          | interp ist =>
            dsimp only
            have h1 := (popEmptyTopContinuationFrames_preserves st).trans (change_popTask_preserves_all _).1
            have h2 : ∀ (s : Game),
                let r := (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.interp ist), ())).1
                r.step = s.step ∧ r.pendingExtraSteps = s.pendingExtraSteps ∧ CombatSliceTruePreserved s r := by
              intro s; unfold withFreshTaskScope; dsimp only
              have hs := hstep { s with taskInsertBase := some s.tasks.size } (.interp ist)
              exact ⟨hs.1, hs.2.1,
                ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).toSliceTruePreserved.trans hs.2.2).trans
                  (combatSlicePreserved_withTaskMeta _ _ _).toSliceTruePreserved⟩
            have h12 := h2 (st.popEmptyTopContinuationFrames.change .popTask)
            have hA : (let r := ((st.popEmptyTopContinuationFrames.change .popTask).withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.interp ist), ())).1
                r.step = st.step ∧ r.pendingExtraSteps = st.pendingExtraSteps ∧ CombatSliceTruePreserved st r) :=
              ⟨h12.1.trans h1.step_eq, h12.2.1.trans h1.extraSteps_eq, h1.toSliceTruePreserved.trans h12.2.2⟩
            split
            · exact hA
            · exact (fun hd => ⟨hd.step_eq.trans hA.1, hd.extraSteps_eq.trans hA.2.1, hA.2.2.trans hd.toSliceTruePreserved⟩)
                (appendDepartedManyToTasks_preserves_all _ _).1
          | sbaFixpoint sst =>
            dsimp only
            have h1 := (popEmptyTopContinuationFrames_preserves st).trans (change_popTask_preserves_all _).1
            have h2 : ∀ (s : Game),
                let r := (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.sbaFixpoint sst), ())).1
                r.step = s.step ∧ r.pendingExtraSteps = s.pendingExtraSteps ∧ CombatSliceTruePreserved s r := by
              intro s; unfold withFreshTaskScope; dsimp only
              have hs := hstep { s with taskInsertBase := some s.tasks.size } (.sbaFixpoint sst)
              exact ⟨hs.1, hs.2.1,
                ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).toSliceTruePreserved.trans hs.2.2).trans
                  (combatSlicePreserved_withTaskMeta _ _ _).toSliceTruePreserved⟩
            have h12 := h2 (st.popEmptyTopContinuationFrames.change .popTask)
            have hA : (let r := ((st.popEmptyTopContinuationFrames.change .popTask).withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.sbaFixpoint sst), ())).1
                r.step = st.step ∧ r.pendingExtraSteps = st.pendingExtraSteps ∧ CombatSliceTruePreserved st r) :=
              ⟨h12.1.trans h1.step_eq, h12.2.1.trans h1.extraSteps_eq, h1.toSliceTruePreserved.trans h12.2.2⟩
            split
            · exact hA
            · exact (fun hd => ⟨hd.step_eq.trans hA.1, hd.extraSteps_eq.trans hA.2.1, hA.2.2.trans hd.toSliceTruePreserved⟩)
                (appendDepartedManyToTasks_preserves_all _ _).1
          | driver d =>
            dsimp only
            have h1 := (popEmptyTopContinuationFrames_preserves st).trans (change_popTask_preserves_all _).1
            have h2 : ∀ (s : Game),
                let r := (s.withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.driver d), ())).1
                r.step = s.step ∧ r.pendingExtraSteps = s.pendingExtraSteps ∧ CombatSliceTruePreserved s r := by
              intro s; unfold withFreshTaskScope; dsimp only
              have hs := hstep { s with taskInsertBase := some s.tasks.size } (.driver d)
              exact ⟨hs.1, hs.2.1,
                ((combatSlicePreserved_withTaskMeta s (some s.tasks.size) s.taskStopDepths).toSliceTruePreserved.trans hs.2.2).trans
                  (combatSlicePreserved_withTaskMeta _ _ _).toSliceTruePreserved⟩
            have h12 := h2 (st.popEmptyTopContinuationFrames.change .popTask)
            have hA : (let r := ((st.popEmptyTopContinuationFrames.change .popTask).withFreshTaskScope fun s0 => (s0.stepTaskFrameWith drain (.driver d), ())).1
                r.step = st.step ∧ r.pendingExtraSteps = st.pendingExtraSteps ∧ CombatSliceTruePreserved st r) :=
              ⟨h12.1.trans h1.step_eq, h12.2.1.trans h1.extraSteps_eq, h1.toSliceTruePreserved.trans h12.2.2⟩
            split
            · exact hA
            · exact (fun hd => ⟨hd.step_eq.trans hA.1, hd.extraSteps_eq.trans hA.2.1, hA.2.2.trans hd.toSliceTruePreserved⟩)
                (appendDepartedManyToTasks_preserves_all _ _).1
  have hloop : ∀ (k : Nat) (st : Game),
      (st.runTrampolineLoopFuelWith drain k).1.step = st.step ∧
      (st.runTrampolineLoopFuelWith drain k).1.pendingExtraSteps = st.pendingExtraSteps ∧
      CombatSliceTruePreserved st (st.runTrampolineLoopFuelWith drain k).1 := by
    intro k
    induction k with
    | zero => intro st; exact ⟨rfl, rfl, CombatSliceTruePreserved.refl st⟩
    | succ k ih =>
      intro st
      unfold runTrampolineLoopFuelWith
      have h1 := hstep1 st
      cases hst : st.stepTrampolineOnceWith drain with
      | mk s1 stopped =>
        rw [hst] at h1; dsimp only at h1 ⊢
        cases stopped with
        | true => exact h1
        | false =>
          have h2 := ih s1
          exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h1.2.2.trans h2.2.2⟩
  unfold runUntilIdleOrPromptFuelWith
  dsimp only at hnoOrphan ⊢
  let g0 := ({ g with taskInsertBase := none }).pushStopDepth stopDepth
  have h0 : CombatSliceTruePreserved g g0 := (combatSlicePreserved_withTaskMeta g none _).toSliceTruePreserved
  have hl := hloop fuel g0
  generalize hr : g0.runTrampolineLoopFuelWith drain fuel = res at hnoOrphan hl ⊢
  have hexit := finishRunUntilIdleOrPromptWith_combatSlicePreserved
    res.1 drain g.taskInsertBase g.tasks hnoOrphan
  exact ⟨hexit.step_eq.trans hl.1, hexit.extraSteps_eq.trans hl.2.1,
         (h0.trans hl.2.2).trans hexit.toSliceTruePreserved⟩

private theorem runUntilIdleOrPrompt_eq_finish (g : Game) (stopDepth : Nat)
    (h : ∀ drain : TrampolineDrain,
      ∃ g1 : Game,
        (({ g with taskInsertBase := none }).pushStopDepth stopDepth |>.runTrampolineLoopFuelWith drain 4) = (g1, true) ∧
        CombatSlicePreserved g (finishRunUntilIdleOrPromptWith g1 drain g.taskInsertBase g.tasks)) :
    CombatSlicePreserved g (trampolineDrain g stopDepth) := by
  unfold trampolineDrain runUntilIdleOrPrompt
  dsimp only
  rcases h _ with ⟨g1, hloop, hpres⟩
  rw [hloop]
  exact hpres

/-- **Real `trampolineDrain` Theorem 1 (Stopped / Prompt-Open Drain)**:
When the trampoline is already stopped at entry (`g.over = false`,
`g.pending ≠ .none ∨ g.tasks.size ≤ max g.activeStopDepth (min stopDepth g.tasks.size) ∨ g.tasks.back?.any TaskFrame.isProposalScope = true`)
and no orphaned `proposedSpell` exists, **real `trampolineDrain g stopDepth`**
(`Game.runUntilIdleOrPrompt g stopDepth`) executes stop-depth bookkeeping,
`remapTaskInsertBase`, `popEmptyContinuationFrames`, and `flushPendingPfeCheck`,
and satisfies `CombatSlicePreserved g (trampolineDrain g stopDepth)`. -/
theorem trampolineDrain_stopped_combatSlicePreserved (g : Game) (stopDepth : Nat := 0)
    (hover : g.over = false)
    (hstop : g.pending ≠ .none ∨
      g.tasks.size ≤ max g.activeStopDepth (min stopDepth g.tasks.size) ∨
      g.tasks.back?.any TaskFrame.isProposalScope = true)
    (hnoOrphan : g.proposedSpell = none ∨ g.pending ≠ .none ∨ g.afterRandom ≠ .none) :
    CombatSlicePreserved g (trampolineDrain g stopDepth) := by
  apply runUntilIdleOrPrompt_eq_finish g stopDepth
  intro drain
  let g0 := ({ g with taskInsertBase := none }).pushStopDepth stopDepth
  have hg0Stop : g0.activeStopDepth = max g.activeStopDepth (min stopDepth g.tasks.size) := by
    unfold g0 pushStopDepth activeStopDepth
    simp
  have hstep1 : g0.stepTrampolineOnceWith drain = (g0, true) := by
    unfold stepTrampolineOnceWith
    have h0over : g0.over = false := hover
    simp only [h0over, Bool.false_eq_true, ↓reduceIte, hg0Stop]
    rcases hstop with hpend | hsz | hprop
    · have hpne : (g0.pending != .none) = true := by
        change (g.pending != .none) = true
        cases hp : g.pending with
        | none => exact absurd hp hpend
        | _ => rfl
      simp [hpne]
    · have hle : g0.tasks.size ≤ max g.activeStopDepth (min stopDepth g.tasks.size) := hsz
      simp [hle]
    · by_cases hc : (g0.pending != .none || decide (g0.tasks.size ≤ max g.activeStopDepth (min stopDepth g.tasks.size)) ||
          (g0.afterRandom != .none && !isRestoreResolveRandom g0.tasks.back?)) = true
      · simp [hc]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        have hback : g0.tasks.back?.any TaskFrame.isProposalScope = true := hprop
        cases hb : g0.tasks.back? with
        | none => rfl
        | some fr =>
          rw [hb] at hback
          cases fr with
          | proposalScope a b c => rfl
          | work _ | interp _ | sbaFixpoint _ | driver _ => simp [TaskFrame.isProposalScope] at hback
  have hloop : g0.runTrampolineLoopFuelWith drain 4 = (g0, true) := by
    unfold runTrampolineLoopFuelWith
    rw [hstep1]; rfl
  have hnoOrphan0 : g0.proposedSpell = none ∨ g0.over = true ∨ g0.pending ≠ .none ∨ g0.afterRandom ≠ .none := by
    rcases hnoOrphan with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  exact ⟨g0, hloop, (combatSlicePreserved_withTaskMeta g none _).trans
    (finishRunUntilIdleOrPromptWith_combatSlicePreserved g0 drain g.taskInsertBase g.tasks hnoOrphan0)⟩

private theorem stepTrampolineOnceWith_receivePriority_full_clean (g : Game) (drain : TrampolineDrain)
    (p : PlayerId)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstk : g.stack = #[])
    (hcont : g.continuations = #[])
    (hprop : g.proposedSpell = none)
    (hstop : g.taskStopDepths = #[0])
    (hbase : g.taskInsertBase = none)
    (htasks : g.tasks = #[.driver (.receivePriority p .full)]) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    CombatSlicePreserved g res.1 ∧
    priorityCheckCore res.1 = priorityCheckCore g ∧
    res.1.tasks = #[.driver (.receivePriority (g.priorityInstead (g.priorityInstead p)) .afterSba), .sbaFixpoint {}] ∧
    res.1.taskStopDepths = #[0] ∧
    res.1.taskInsertBase = none := by
  have hstop0 : g.activeStopDepth = 0 := by unfold activeStopDepth; rw [hstop]; rfl
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := by rw [htasks, hstop0]; simp
  have hback : g.tasks.back? = some (.driver (.receivePriority p .full)) := by rw [htasks]; rfl
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_of_empty g hcont]
  have hPop := change_popTask_preserves_all g
  let gPop := g.change .popTask
  have hPopTasks : gPop.tasks = #[] := by rw [hPop.2.2.1, htasks]; rfl
  have hPopCore : priorityCheckCore gPop = priorityCheckCore g := hPop.2.1
  have hPopSd : gPop.taskStopDepths = #[0] := by rw [hPop.2.2.2.1, hstop]; simp
  have hPopBase : gPop.taskInsertBase = none := by rw [hPop.2.2.2.2, hbase]; rfl
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hScCore : priorityCheckCore gScoped = priorityCheckCore g := hPopCore
  have hScRes : gScoped.result = g.result := congrArg PriorityCheckCore.result hScCore
  have hScOver : gScoped.over = false := by
    unfold Game.over at hover ⊢; rw [hScRes]; exact hover
  have hScPend : gScoped.pending = .none := (congrArg PriorityCheckCore.pending hScCore).trans hpend
  have hScRand : gScoped.afterRandom = .none := (congrArg PriorityCheckCore.afterRandom hScCore).trans hrand
  have hScStk : gScoped.stack = #[] := (congrArg PriorityCheckCore.stack hScCore).trans hstk
  have hScCont : gScoped.continuations = #[] := (congrArg PriorityCheckCore.continuations hScCore).trans hcont
  have hScProp : gScoped.proposedSpell = none := (congrArg PriorityCheckCore.proposedSpell hScCore).trans hprop
  have hScMfe : gScoped.pendingMayCastFromExile = none := by
    unfold pendingMayCastFromExile topFrame; rw [hScCont]; rfl
  have hScFc : gScoped.pendingFreeCopies = none := by
    unfold pendingFreeCopies topFrame; rw [hScCont]; rfl
  have hScTasks : gScoped.tasks = #[] := hPopTasks
  have hScBase : gScoped.taskInsertBase = some 0 := by change some gPop.tasks.size = some 0; rw [hPopTasks]; rfl
  have hScPrioEq : ∀ q, gScoped.priorityInstead q = g.priorityInstead q :=
    priorityInstead_eq_of_players (congrArg PriorityCheckCore.players hScCore)
  have hScTrig : gScoped.triggerNeedingTargets = none := by unfold triggerNeedingTargets; simp [hScStk]
  have hScComp : gScoped.completeActiveResolutions = gScoped := by
    unfold completeActiveResolutions
    split
    · rfl
    · rw [hScCont]
      simp only [Array.back?_empty, hScOver, Bool.false_eq_true, ↓reduceIte]
      exact promptTriggerTargetsIfNeeded_of_stack_empty gScoped hScStk
  have hPendBne : (Pending.none != Pending.none) = false := rfl
  have hRandBne : (AfterRandom.none != AfterRandom.none) = false := rfl
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.receivePriority p .full)) =
      (gScoped.change (.pushTask (.sbaFixpoint {}))).change
        (.insertTask 0 (.driver (.receivePriority (g.priorityInstead (g.priorityInstead p)) .afterSba))) := by
    have hChain1 : gScoped.chainTask (.sbaFixpoint {}) = gScoped.change (.pushTask (.sbaFixpoint {})) := by
      unfold chainTask; rw [hScBase]; dsimp only; rw [hScTasks]; rfl
    have h1 := change_pushTask_meta gScoped (.sbaFixpoint {})
    have h1Base : (gScoped.change (.pushTask (.sbaFixpoint {}))).taskInsertBase = some 0 := h1.2.2.2.2.trans hScBase
    have h1Tasks : (gScoped.change (.pushTask (.sbaFixpoint {}))).tasks = #[.sbaFixpoint {}] := by
      rw [h1.2.2.1, hScTasks]; rfl
    have hChain2 : (gScoped.change (.pushTask (.sbaFixpoint {}))).chainTask
        (.driver (.receivePriority (g.priorityInstead (g.priorityInstead p)) .afterSba)) =
        (gScoped.change (.pushTask (.sbaFixpoint {}))).change
          (.insertTask 0 (.driver (.receivePriority (g.priorityInstead (g.priorityInstead p)) .afterSba))) := by
      unfold chainTask; rw [h1Base]; dsimp only; rw [h1Tasks]; rfl
    unfold stepTaskFrameWith stepReceivePriority
    dsimp only
    simp only [hScOver, hScPend, hScRand, hScProp, hScMfe, hScFc, hPendBne, hRandBne,
      Bool.false_eq_true, Bool.or_false, Bool.and_false, Option.isSome_none, ↓reduceIte,
      hScComp, hScCont, Array.isEmpty_empty, Bool.not_true, hScTrig, hScPrioEq]
    rw [hChain1, hChain2]
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have h1 := change_pushTask_meta gScoped (.sbaFixpoint {})
  have h2 := change_insertTask_meta (gScoped.change (.pushTask (.sbaFixpoint {}))) 0
    (.driver (.receivePriority (g.priorityInstead (g.priorityInstead p)) .afterSba))
  let gFinal := (gScoped.change (.pushTask (.sbaFixpoint {}))).change
    (.insertTask 0 (.driver (.receivePriority (g.priorityInstead (g.priorityInstead p)) .afterSba)))
  have hCoreFinal : priorityCheckCore gFinal = priorityCheckCore g := (h2.2.1.trans h1.2.1).trans hScCore
  have hPlFinal : gFinal.players = g.players := congrArg PriorityCheckCore.players hCoreFinal
  have hDep := newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  have hTasksFinal : gFinal.tasks =
      #[.driver (.receivePriority (g.priorityInstead (g.priorityInstead p)) .afterSba), .sbaFixpoint {}] := by
    have h1t : (gScoped.change (.pushTask (.sbaFixpoint {}))).tasks = #[.sbaFixpoint {}] := by
      rw [h1.2.2.1, hScTasks]; rfl
    rw [h2.2.2.1, h1t]; rfl
  have hSdFinal : gFinal.taskStopDepths = #[0] := by
    rw [h2.2.2.2.1, h1.2.2.2.1]; change gPop.taskStopDepths.map _ = #[0]; rw [hPopSd]; simp
  have hPres : CombatSlicePreserved g
      { gFinal with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gFinal.tasks) } :=
    (((hPop.1.trans (combatSlicePreserved_withTaskMeta gPop (some gPop.tasks.size) gPop.taskStopDepths)).trans
      h1.1).trans h2.1).trans (combatSlicePreserved_withTaskMeta gFinal _ gFinal.taskStopDepths)
  refine ⟨trivial, hPres, hCoreFinal, hTasksFinal, hSdFinal, ?_⟩
  change gPop.taskInsertBase.map _ = none; rw [hPopBase]; rfl

private theorem stepTrampolineOnceWith_sbaFixpoint_clean (g : Game) (drain : TrampolineDrain)
    (p : PlayerId)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hbatch : g.currentBatch = none)
    (hcont : g.continuations = #[])
    (hnoLost : g.players.any (·.lost) = false)
    (hstop : g.taskStopDepths = #[0])
    (hbase : g.taskInsertBase = none)
    (htasks : g.tasks = #[.driver (.receivePriority p .afterSba), .sbaFixpoint {}])
    (hnoSba : ∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.runSingleSbaPass = (st, false)) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    CombatSlicePreserved g res.1 ∧
    priorityCheckCore res.1 = priorityCheckCore g ∧
    res.1.tasks = #[.driver (.receivePriority p .afterSba)] ∧
    res.1.taskStopDepths = #[0] ∧
    res.1.taskInsertBase = none := by
  have hstop0 : g.activeStopDepth = 0 := by unfold activeStopDepth; rw [hstop]; rfl
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := by rw [htasks, hstop0]; simp
  have hback : g.tasks.back? = some (.sbaFixpoint {}) := by rw [htasks]; rfl
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_of_empty g hcont]
  have hPop := change_popTask_preserves_all g
  let gPop := g.change .popTask
  have hPopTasks : gPop.tasks = #[.driver (.receivePriority p .afterSba)] := by rw [hPop.2.2.1, htasks]; rfl
  have hPopCore : priorityCheckCore gPop = priorityCheckCore g := hPop.2.1
  have hPopSd : gPop.taskStopDepths = #[0] := by rw [hPop.2.2.2.1, hstop]; simp
  have hPopBase : gPop.taskInsertBase = none := by rw [hPop.2.2.2.2, hbase]; rfl
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hScCore : priorityCheckCore gScoped = priorityCheckCore g := hPopCore
  have hScRes : gScoped.result = g.result := congrArg PriorityCheckCore.result hScCore
  have hScOver : gScoped.over = false := by
    unfold Game.over at hover ⊢; rw [hScRes]; exact hover
  have hScPend : gScoped.pending = .none := (congrArg PriorityCheckCore.pending hScCore).trans hpend
  have hScRand : gScoped.afterRandom = .none := (congrArg PriorityCheckCore.afterRandom hScCore).trans hrand
  have hScBatch : gScoped.currentBatch = none := (congrArg PriorityCheckCore.currentBatch hScCore).trans hbatch
  have hScSba : gScoped.sbaPaused = false := by unfold sbaPaused; rw [hScPend]
  have hScPl : gScoped.players = g.players := congrArg PriorityCheckCore.players hScCore
  have hScNoLost : gScoped.players.any (·.lost) = false := by rw [hScPl]; exact hnoLost
  have hScNoPendingLosers : gScoped.players.any (fun r => r.lost && !r.leftTheGame) = false := by
    rw [Array.any_eq_false]
    intro i hi
    have hall := Array.any_eq_false.mp hScNoLost i hi
    simp [hall]
  have hScTasks : gScoped.tasks = #[.driver (.receivePriority p .afterSba)] := hPopTasks
  have hPendBne : (Pending.none != Pending.none) = false := rfl
  have hPendBeq : (Pending.none == Pending.none) = true := rfl
  have hRandBeq : (AfterRandom.none == AfterRandom.none) = true := rfl
  have hFlush : ∀ (saved? : Option Pending) (hdr : Bool),
      gScoped.flushDismissedPausedBatchWith drain saved? hdr = gScoped := by
    intro saved? hdr
    unfold flushDismissedPausedBatchWith
    simp only [hScOver, hScSba, hScPend, hPendBne, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rw [hScBatch]
  have hSbaStep : gScoped.runSbaFixpointCoreWith drain {} = (gScoped, {}, true) := by
    have hleave : gScoped.leavePlayersWhoLostCoreWith drain none #[] false false = (gScoped, none, #[], false) := by
      unfold leavePlayersWhoLostCoreWith
      simp [hScOver, hScSba, hScNoLost]
    have hBatchBne : ((none : Option (BatchId × Option EventCause)) != none) = false := rfl
    have hgen : ∀ cont, gScoped.runSbaFixpointStepWith drain {} cont = (gScoped, {}, true) := by
      intro cont
      unfold runSbaFixpointStepWith normalizePendingLegendChoice
      dsimp only
      simp only [hScOver, hScPend, hScSba, Bool.false_eq_true, Bool.or_false,
        Bool.false_and, ↓reduceIte, hFlush, hScBatch, Option.isSome_none, hBatchBne,
        hPendBne, hScNoPendingLosers, hnoSba gScoped hScCore, hleave, bne_self_eq_false,
        Nat.lt_irrefl, decide_false]
    exact hgen _
  have hStep : gScoped.stepTaskFrameWith drain (.sbaFixpoint {}) = gScoped := by
    unfold stepTaskFrameWith stepSbaFixpointWith
    dsimp only
    rw [hSbaStep]
    simp only [hScOver, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
    unfold restoreSavedPostLeaveWith
    simp only [Bool.not_false, ↓reduceIte, hFlush, hScOver, hScPend, hScRand, hPendBeq, hRandBeq,
      Bool.and_self, hScTasks]
    rfl
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have hDep := newlyDeparted_empty_of_same_players haligned hScPl
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  have hPres : CombatSlicePreserved g
      { gScoped with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gScoped.tasks) } :=
    (hPop.1.trans (combatSlicePreserved_withTaskMeta gPop (some gPop.tasks.size) gPop.taskStopDepths)).trans
      (combatSlicePreserved_withTaskMeta gScoped _ gScoped.taskStopDepths)
  refine ⟨trivial, hPres, hScCore, hScTasks, hPopSd, ?_⟩
  change gPop.taskInsertBase.map _ = none; rw [hPopBase]; rfl

private theorem nextTriggerStackingPlayer?_of_empty (g : Game) (hwt : g.waitingTriggers = #[]) :
    g.nextTriggerStackingPlayer? = none := by
  unfold nextTriggerStackingPlayer? currentTriggerBatch waitingTriggersPart
  rw [hwt]
  simp only [Array.filter_empty, Array.isEmpty_empty, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Array.any_empty]
  have hnone : ∀ (xs : Array PlayerId), xs.find? (fun _ => false) = none := by
    intro xs
    rw [Array.find?_eq_none]
    intro _ _
    simp
  exact hnone g.apnapPlayers

private theorem stepTrampolineOnceWith_receivePriority_afterSba_empty_clean (g : Game)
    (drain : TrampolineDrain) (p : PlayerId)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstk : g.stack = #[])
    (hcont : g.continuations = #[])
    (hwt : g.waitingTriggers = #[])
    (hstop : g.taskStopDepths = #[0])
    (hbase : g.taskInsertBase = none)
    (htasks : g.tasks = #[.driver (.receivePriority p .afterSba)])
    (hnoStateTrig : ∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.queueStateTriggers = st) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    CombatSlicePreserved g res.1 ∧
    priorityCheckCore res.1 = priorityCheckCore g ∧
    res.1.tasks = #[] ∧
    res.1.taskStopDepths = #[0] ∧
    res.1.taskInsertBase = none := by
  have hstop0 : g.activeStopDepth = 0 := by unfold activeStopDepth; rw [hstop]; rfl
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := by rw [htasks, hstop0]; simp
  have hback : g.tasks.back? = some (.driver (.receivePriority p .afterSba)) := by rw [htasks]; rfl
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_of_empty g hcont]
  have hPop := change_popTask_preserves_all g
  let gPop := g.change .popTask
  have hPopTasks : gPop.tasks = #[] := by rw [hPop.2.2.1, htasks]; rfl
  have hPopCore : priorityCheckCore gPop = priorityCheckCore g := hPop.2.1
  have hPopSd : gPop.taskStopDepths = #[0] := by rw [hPop.2.2.2.1, hstop]; simp
  have hPopBase : gPop.taskInsertBase = none := by rw [hPop.2.2.2.2, hbase]; rfl
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hScCore : priorityCheckCore gScoped = priorityCheckCore g := hPopCore
  have hScRes : gScoped.result = g.result := congrArg PriorityCheckCore.result hScCore
  have hScOver : gScoped.over = false := by
    unfold Game.over at hover ⊢; rw [hScRes]; exact hover
  have hScPend : gScoped.pending = .none := (congrArg PriorityCheckCore.pending hScCore).trans hpend
  have hScRand : gScoped.afterRandom = .none := (congrArg PriorityCheckCore.afterRandom hScCore).trans hrand
  have hScStk : gScoped.stack = #[] := (congrArg PriorityCheckCore.stack hScCore).trans hstk
  have hScWt : gScoped.waitingTriggers = #[] := (congrArg PriorityCheckCore.waitingTriggers hScCore).trans hwt
  have hScTrig : gScoped.triggerNeedingTargets = none := by unfold triggerNeedingTargets; simp [hScStk]
  have hScNext : gScoped.nextTriggerStackingPlayer? = none := nextTriggerStackingPlayer?_of_empty gScoped hScWt
  have hPendBne : (Pending.none != Pending.none) = false := rfl
  have hRandBne : (AfterRandom.none != AfterRandom.none) = false := rfl
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.receivePriority p .afterSba)) =
      (gScoped.change (.priority (gScoped.priorityInstead p))).change (.consecutivePasses 0) := by
    unfold stepTaskFrameWith stepReceivePriority
    dsimp only
    simp only [hScOver, hScPend, hScRand, hPendBne, hRandBne, Bool.false_eq_true, Bool.or_false,
      ↓reduceIte, hnoStateTrig gScoped hScCore, hScTrig, Option.isSome_none, hScNext, hScWt,
      Array.isEmpty_empty]
    rfl
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  have h1 := change_priority_meta gScoped (gScoped.priorityInstead p)
  have h2 := change_consecutivePasses_meta (gScoped.change (.priority (gScoped.priorityInstead p))) 0
  let gFinal := (gScoped.change (.priority (gScoped.priorityInstead p))).change (.consecutivePasses 0)
  have hCoreFinal : priorityCheckCore gFinal = priorityCheckCore g := (h2.2.1.trans h1.2.1).trans hScCore
  have hPlFinal : gFinal.players = g.players := congrArg PriorityCheckCore.players hCoreFinal
  have hDep := newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  have hPres : CombatSlicePreserved g
      { gFinal with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gFinal.tasks) } :=
    (((hPop.1.trans (combatSlicePreserved_withTaskMeta gPop (some gPop.tasks.size) gPop.taskStopDepths)).trans
      h1.1).trans h2.1).trans (combatSlicePreserved_withTaskMeta gFinal _ gFinal.taskStopDepths)
  refine ⟨trivial, hPres, hCoreFinal, ?_, ?_, ?_⟩
  · exact (h2.2.2.1.trans h1.2.2.1).trans hPopTasks
  · exact (h2.2.2.2.trans h1.2.2.2).trans hPopSd
  · change gPop.taskInsertBase.map _ = none; rw [hPopBase]; rfl

private theorem stepTrampolineOnceWith_receivePriority_afterSba_chooseTriggerToStack (g : Game)
    (drain : TrampolineDrain) (p q : PlayerId)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstk : g.stack = #[])
    (hcont : g.continuations = #[])
    (hstop : g.taskStopDepths = #[0])
    (htasks : g.tasks = #[.driver (.receivePriority p .afterSba)])
    (hnoStateTrig : ∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.queueStateTriggers = st)
    (hnext : g.nextTriggerStackingPlayer? = some q)
    (hchoose :
      let mine := g.waitingTriggersOf q
      let allIdentical :=
        match mine[0]? with
        | none => true
        | some first =>
          mine.size ≤ 1 ||
            mine.all (fun w =>
              w.source.id == first.source.id && w.ability == first.ability &&
                w.pattern == first.pattern && w.causeId == first.causeId &&
                w.causeIds == first.causeIds && w.causeController == first.causeController &&
                w.lastKnownPower == first.lastKnownPower && w.lastKnownToughness == first.lastKnownToughness &&
                w.delayedTrigger == first.delayedTrigger && w.abilityEffect == first.abilityEffect &&
                w.isReflexive == first.isReflexive)
      (allIdentical || mine.all (·.ordered)) = false) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    CombatSlicePreserved g res.1 ∧
    res.1.over = false ∧
    res.1.pending = .chooseTriggerToStack q ∧
    res.1.taskStopDepths = #[0] := by
  have hstop0 : g.activeStopDepth = 0 := by unfold activeStopDepth; rw [hstop]; rfl
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := by rw [htasks, hstop0]; simp
  have hback : g.tasks.back? = some (.driver (.receivePriority p .afterSba)) := by rw [htasks]; rfl
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  rw [popEmptyTopContinuationFrames_of_empty g hcont]
  have hPop := change_popTask_preserves_all g
  let gPop := g.change .popTask
  have hPopTasks : gPop.tasks = #[] := by rw [hPop.2.2.1, htasks]; rfl
  have hPopCore : priorityCheckCore gPop = priorityCheckCore g := hPop.2.1
  have hPopSd : gPop.taskStopDepths = #[0] := by rw [hPop.2.2.2.1, hstop]; simp
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hScCore : priorityCheckCore gScoped = priorityCheckCore g := hPopCore
  have hScRes : gScoped.result = g.result := congrArg PriorityCheckCore.result hScCore
  have hScOver : gScoped.over = false := by
    unfold Game.over at hover ⊢; rw [hScRes]; exact hover
  have hScPend : gScoped.pending = .none := (congrArg PriorityCheckCore.pending hScCore).trans hpend
  have hScRand : gScoped.afterRandom = .none := (congrArg PriorityCheckCore.afterRandom hScCore).trans hrand
  have hScStk : gScoped.stack = #[] := (congrArg PriorityCheckCore.stack hScCore).trans hstk
  have hScTrig : gScoped.triggerNeedingTargets = none := by unfold triggerNeedingTargets; simp [hScStk]
  have hScWtEq : gScoped.waitingTriggers = g.waitingTriggers := congrArg PriorityCheckCore.waitingTriggers hScCore
  have hScBatchEq : gScoped.currentTriggerBatch = g.currentTriggerBatch := by
    unfold currentTriggerBatch waitingTriggersPart; rw [hScWtEq]
  have hScApnapEq : gScoped.apnapPlayers = g.apnapPlayers :=
    apnapPlayers_eq_of_players_active (congrArg PriorityCheckCore.players hScCore) (congrArg PriorityCheckCore.activePlayer hScCore)
  have hScNext : gScoped.nextTriggerStackingPlayer? = some q := by
    unfold nextTriggerStackingPlayer?; rw [hScBatchEq, hScApnapEq]; exact hnext
  have hScMine : gScoped.waitingTriggersOf q = g.waitingTriggersOf q := by
    unfold waitingTriggersOf; rw [hScBatchEq]
  have hPendBne : (Pending.none != Pending.none) = false := rfl
  have hRandBne : (AfterRandom.none != AfterRandom.none) = false := rfl
  have hStep : gScoped.stepTaskFrameWith drain (.driver (.receivePriority p .afterSba)) =
      let g1 := gScoped.chainTask (.driver (.receivePriority (gScoped.priorityInstead p) .stackingTriggers))
      (g1.change (.pending (.chooseTriggerToStack q))).logMsg
        s!"{g1.playerName q} chooses the order of triggered abilities (CR 603.3b)" := by
    unfold stepTaskFrameWith stepReceivePriority
    dsimp only
    simp only [hScOver, hScPend, hScRand, hPendBne, hRandBne, Bool.false_eq_true, Bool.or_false,
      ↓reduceIte, hnoStateTrig gScoped hScCore, hScTrig, Option.isSome_none, hScNext]
    have hcond : ∀ (c : Bool) (t e : Game), c = false → (if c = true then t else e) = e := by
      intro c t e hc; rw [hc]; rfl
    apply hcond
    dsimp only at hchoose ⊢
    rw [hScMine]
    exact hchoose
  rw [withFreshTaskScope_unit_eq_of_step hStep]
  dsimp only
  let g1 := gScoped.chainTask (.driver (.receivePriority (gScoped.priorityInstead p) .stackingTriggers))
  have hScTasks : gScoped.tasks = #[] := hPopTasks
  have hScBase : gScoped.taskInsertBase = some 0 := by change some gPop.tasks.size = some 0; rw [hPopTasks]; rfl
  have h1Eq : g1 = gScoped.change (.pushTask (.driver (.receivePriority (gScoped.priorityInstead p) .stackingTriggers))) := by
    dsimp only [g1]; unfold chainTask; rw [hScBase]; dsimp only; rw [hScTasks]; rfl
  have h1 : CombatSlicePreserved gScoped g1 ∧ priorityCheckCore g1 = priorityCheckCore gScoped ∧
      g1.taskStopDepths = #[0] := by
    rw [h1Eq]
    have hc := change_pushTask_meta gScoped (.driver (.receivePriority (gScoped.priorityInstead p) .stackingTriggers))
    exact ⟨hc.1, hc.2.1, hc.2.2.2.1.trans hPopSd⟩
  have h2 := change_pending_meta g1 (.chooseTriggerToStack q)
  have h3 := logMsg_meta (g1.change (.pending (.chooseTriggerToStack q)))
    s!"{g1.playerName q} chooses the order of triggered abilities (CR 603.3b)"
  let gFinal := (g1.change (.pending (.chooseTriggerToStack q))).logMsg
    s!"{g1.playerName q} chooses the order of triggered abilities (CR 603.3b)"
  have hCoreFinal : priorityCheckCore gFinal = { priorityCheckCore g with pending := .chooseTriggerToStack q } := by
    rw [h3.2.1, h2.2.1, h1.2.1, hScCore]
  have hPlFinal : gFinal.players = g.players := congrArg PriorityCheckCore.players hCoreFinal
  have hDep := newlyDeparted_empty_of_same_players haligned hPlFinal
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  have hPres : CombatSlicePreserved g
      { gFinal with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gFinal.tasks) } :=
    ((((hPop.1.trans (combatSlicePreserved_withTaskMeta gPop (some gPop.tasks.size) gPop.taskStopDepths)).trans
      h1.1).trans h2.1).trans h3.1).trans (combatSlicePreserved_withTaskMeta gFinal _ gFinal.taskStopDepths)
  refine ⟨trivial, hPres, ?_, ?_, ?_⟩
  · unfold Game.over at hover ⊢
    have hres : gFinal.result = g.result := congrArg PriorityCheckCore.result hCoreFinal
    rw [hres]; exact hover
  · exact congrArg PriorityCheckCore.pending hCoreFinal
  · exact (h3.2.2.2.trans h2.2.2.2).trans h1.2.2

/-- **Real `trampolineDrain` Theorem 2 (Full 4-Step Post-Declaration Priority-Granting Cycle)**:
Starting from the exact post-declaration state `g` with
`g.tasks = #[.driver (.receivePriority p .full)]` (inserted by `ensureControlOwner`
at the end of `commitDeclaredAttackersWith`), clean priority-check preconditions
(no SBAs, no lost players, no waiting triggers, no state triggers, empty stack
and continuations, no active batch or proposed spell), **real `trampolineDrain g 0`**
(`Game.runUntilIdleOrPrompt g 0`) executes all four real trampoline iterations
(`.receivePriority p .full` → clean `.sbaFixpoint {}` → `.receivePriority p' .afterSba`
granting priority → stopped) followed by `finishRunUntilIdleOrPromptWith`
(`popStopDepth`, `remapTaskInsertBase`, `popEmptyContinuationFrames`,
`flushPendingPfeCheck`), and satisfies `CombatSlicePreserved g (trampolineDrain g 0)`. -/
theorem trampolineDrain_receivePriority_clean_combatSlicePreserved (g : Game) (p : PlayerId)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hbatch : g.currentBatch = none)
    (hstk : g.stack = #[])
    (hcont : g.continuations = #[])
    (hwt : g.waitingTriggers = #[])
    (hprop : g.proposedSpell = none)
    (hnoLost : g.players.any (·.lost) = false)
    (hstop : g.taskStopDepths = #[])
    (htasks : g.tasks = #[.driver (.receivePriority p .full)])
    (hnoSba : ∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.runSingleSbaPass = (st, false))
    (hnoStateTrig : ∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.queueStateTriggers = st) :
    CombatSlicePreserved g (trampolineDrain g 0) := by
  apply runUntilIdleOrPrompt_eq_finish g 0
  intro drain
  let g0 := ({ g with taskInsertBase := none }).pushStopDepth 0
  have hg0Sd : g0.taskStopDepths = #[0] := by unfold g0 pushStopDepth activeStopDepth; simp [hstop]
  have h1 := stepTrampolineOnceWith_receivePriority_full_clean g0 drain p haligned hover hpend hrand
    hstk hcont hprop hg0Sd rfl htasks
  generalize hs1 : g0.stepTrampolineOnceWith drain = r1 at h1
  cases r1 with
  | mk s1 b1 =>
    dsimp only at h1
    rcases h1 with ⟨rfl, h1Pres, h1Core, h1Tasks, h1Sd, h1Base⟩
    have hs1Pl : s1.players = g.players := congrArg PriorityCheckCore.players h1Core
    have hs1Res : s1.result = g.result := congrArg PriorityCheckCore.result h1Core
    have hs1Al : PlayerSeatsAligned s1.players := by rw [hs1Pl]; exact haligned
    have hs1Over : s1.over = false := by unfold Game.over at hover ⊢; rw [hs1Res]; exact hover
    have hs1NoLost : s1.players.any (·.lost) = false := by rw [hs1Pl]; exact hnoLost
    have h2 := stepTrampolineOnceWith_sbaFixpoint_clean s1 drain (g0.priorityInstead (g0.priorityInstead p))
      hs1Al hs1Over
      ((congrArg PriorityCheckCore.pending h1Core).trans hpend)
      ((congrArg PriorityCheckCore.afterRandom h1Core).trans hrand)
      ((congrArg PriorityCheckCore.currentBatch h1Core).trans hbatch)
      ((congrArg PriorityCheckCore.continuations h1Core).trans hcont)
      hs1NoLost h1Sd h1Base h1Tasks
      (fun st hst => hnoSba st (hst.trans h1Core))
    generalize hs2 : s1.stepTrampolineOnceWith drain = r2 at h2
    cases r2 with
    | mk s2 b2 =>
      dsimp only at h2
      rcases h2 with ⟨rfl, h2Pres, h2Core, h2Tasks, h2Sd, h2Base⟩
      have h2CoreG : priorityCheckCore s2 = priorityCheckCore g := h2Core.trans h1Core
      have hs2Pl : s2.players = g.players := congrArg PriorityCheckCore.players h2CoreG
      have hs2Res : s2.result = g.result := congrArg PriorityCheckCore.result h2CoreG
      have hs2Al : PlayerSeatsAligned s2.players := by rw [hs2Pl]; exact haligned
      have hs2Over : s2.over = false := by unfold Game.over at hover ⊢; rw [hs2Res]; exact hover
      have h3 := stepTrampolineOnceWith_receivePriority_afterSba_empty_clean s2 drain
        (g0.priorityInstead (g0.priorityInstead p)) hs2Al hs2Over
        ((congrArg PriorityCheckCore.pending h2CoreG).trans hpend)
        ((congrArg PriorityCheckCore.afterRandom h2CoreG).trans hrand)
        ((congrArg PriorityCheckCore.stack h2CoreG).trans hstk)
        ((congrArg PriorityCheckCore.continuations h2CoreG).trans hcont)
        ((congrArg PriorityCheckCore.waitingTriggers h2CoreG).trans hwt)
        h2Sd h2Base h2Tasks
        (fun st hst => hnoStateTrig st (hst.trans h2CoreG))
      generalize hs3 : s2.stepTrampolineOnceWith drain = r3 at h3
      cases r3 with
      | mk s3 b3 =>
        dsimp only at h3
        rcases h3 with ⟨rfl, h3Pres, h3Core, h3Tasks, h3Sd, _⟩
        have h3CoreG : priorityCheckCore s3 = priorityCheckCore g := h3Core.trans h2CoreG
        have hs3Res : s3.result = g.result := congrArg PriorityCheckCore.result h3CoreG
        have hs3Over : s3.over = false := by unfold Game.over at hover ⊢; rw [hs3Res]; exact hover
        have hs3Stop : s3.activeStopDepth = 0 := by unfold activeStopDepth; rw [h3Sd]; rfl
        have hs4 : s3.stepTrampolineOnceWith drain = (s3, true) := by
          unfold stepTrampolineOnceWith
          simp [hs3Over, h3Tasks, hs3Stop]
        have hloop : g0.runTrampolineLoopFuelWith drain 4 = (s3, true) := by
          unfold runTrampolineLoopFuelWith
          rw [hs1]; dsimp only
          unfold runTrampolineLoopFuelWith
          rw [hs2]; dsimp only
          unfold runTrampolineLoopFuelWith
          rw [hs3]; dsimp only
          unfold runTrampolineLoopFuelWith
          rw [hs4]; rfl
        have h3Prop : s3.proposedSpell = none := (congrArg PriorityCheckCore.proposedSpell h3CoreG).trans hprop
        refine ⟨s3, hloop, ?_⟩
        exact ((((combatSlicePreserved_withTaskMeta g none _).trans h1Pres).trans h2Pres).trans h3Pres).trans
          (finishRunUntilIdleOrPromptWith_combatSlicePreserved s3 drain g.taskInsertBase g.tasks (Or.inl h3Prop))

/-- **Real `trampolineDrain` Theorem 3 (Full 4-Step Trigger-Ordering Pause Cycle)**:
When the post-declaration state `g` has multiple distinct waiting triggers for
`q` (e.g., a CR 702.154a Enlist reflexive trigger alongside another attack
trigger), **real `trampolineDrain g 0`** executes all four trampoline steps
(`.receivePriority p .full` → clean `.sbaFixpoint {}` → `.receivePriority p' .afterSba`
opening `Pending.chooseTriggerToStack q` → stopped on open prompt) followed by
`finishRunUntilIdleOrPromptWith`, and satisfies
`CombatSlicePreserved g (trampolineDrain g 0)`. -/
theorem trampolineDrain_receivePriority_chooseTriggerToStack_combatSlicePreserved
    (g : Game) (p q : PlayerId)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hbatch : g.currentBatch = none)
    (hstk : g.stack = #[])
    (hcont : g.continuations = #[])
    (hprop : g.proposedSpell = none)
    (hnoLost : g.players.any (·.lost) = false)
    (hstop : g.taskStopDepths = #[])
    (htasks : g.tasks = #[.driver (.receivePriority p .full)])
    (hnoSba : ∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.runSingleSbaPass = (st, false))
    (hnoStateTrig : ∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.queueStateTriggers = st)
    (hnext : g.nextTriggerStackingPlayer? = some q)
    (hchoose :
      let mine := g.waitingTriggersOf q
      let allIdentical :=
        match mine[0]? with
        | none => true
        | some first =>
          mine.size ≤ 1 ||
            mine.all (fun w =>
              w.source.id == first.source.id && w.ability == first.ability &&
                w.pattern == first.pattern && w.causeId == first.causeId &&
                w.causeIds == first.causeIds && w.causeController == first.causeController &&
                w.lastKnownPower == first.lastKnownPower && w.lastKnownToughness == first.lastKnownToughness &&
                w.delayedTrigger == first.delayedTrigger && w.abilityEffect == first.abilityEffect &&
                w.isReflexive == first.isReflexive)
      (allIdentical || mine.all (·.ordered)) = false) :
    CombatSlicePreserved g (trampolineDrain g 0) := by
  apply runUntilIdleOrPrompt_eq_finish g 0
  intro drain
  let g0 := ({ g with taskInsertBase := none }).pushStopDepth 0
  have hg0Sd : g0.taskStopDepths = #[0] := by unfold g0 pushStopDepth activeStopDepth; simp [hstop]
  have h1 := stepTrampolineOnceWith_receivePriority_full_clean g0 drain p haligned hover hpend hrand
    hstk hcont hprop hg0Sd rfl htasks
  generalize hs1 : g0.stepTrampolineOnceWith drain = r1 at h1
  cases r1 with
  | mk s1 b1 =>
    dsimp only at h1
    rcases h1 with ⟨rfl, h1Pres, h1Core, h1Tasks, h1Sd, h1Base⟩
    have hs1Pl : s1.players = g.players := congrArg PriorityCheckCore.players h1Core
    have hs1Res : s1.result = g.result := congrArg PriorityCheckCore.result h1Core
    have hs1Al : PlayerSeatsAligned s1.players := by rw [hs1Pl]; exact haligned
    have hs1Over : s1.over = false := by unfold Game.over at hover ⊢; rw [hs1Res]; exact hover
    have hs1NoLost : s1.players.any (·.lost) = false := by rw [hs1Pl]; exact hnoLost
    have h2 := stepTrampolineOnceWith_sbaFixpoint_clean s1 drain (g0.priorityInstead (g0.priorityInstead p))
      hs1Al hs1Over
      ((congrArg PriorityCheckCore.pending h1Core).trans hpend)
      ((congrArg PriorityCheckCore.afterRandom h1Core).trans hrand)
      ((congrArg PriorityCheckCore.currentBatch h1Core).trans hbatch)
      ((congrArg PriorityCheckCore.continuations h1Core).trans hcont)
      hs1NoLost h1Sd h1Base h1Tasks
      (fun st hst => hnoSba st (hst.trans h1Core))
    generalize hs2 : s1.stepTrampolineOnceWith drain = r2 at h2
    cases r2 with
    | mk s2 b2 =>
      dsimp only at h2
      rcases h2 with ⟨rfl, h2Pres, h2Core, h2Tasks, h2Sd, h2Base⟩
      have h2CoreG : priorityCheckCore s2 = priorityCheckCore g := h2Core.trans h1Core
      have hs2Pl : s2.players = g.players := congrArg PriorityCheckCore.players h2CoreG
      have hs2Res : s2.result = g.result := congrArg PriorityCheckCore.result h2CoreG
      have hs2Al : PlayerSeatsAligned s2.players := by rw [hs2Pl]; exact haligned
      have hs2Over : s2.over = false := by unfold Game.over at hover ⊢; rw [hs2Res]; exact hover
      have hs2WtEq : s2.waitingTriggers = g.waitingTriggers := congrArg PriorityCheckCore.waitingTriggers h2CoreG
      have hs2BatchEq : s2.currentTriggerBatch = g.currentTriggerBatch := by
        unfold currentTriggerBatch waitingTriggersPart; rw [hs2WtEq]
      have hs2ApnapEq : s2.apnapPlayers = g.apnapPlayers :=
        apnapPlayers_eq_of_players_active hs2Pl (congrArg PriorityCheckCore.activePlayer h2CoreG)
      have hs2Next : s2.nextTriggerStackingPlayer? = some q := by
        unfold nextTriggerStackingPlayer?; rw [hs2BatchEq, hs2ApnapEq]; exact hnext
      have hs2Mine : s2.waitingTriggersOf q = g.waitingTriggersOf q := by
        unfold waitingTriggersOf; rw [hs2BatchEq]
      have h3 := stepTrampolineOnceWith_receivePriority_afterSba_chooseTriggerToStack s2 drain
        (g0.priorityInstead (g0.priorityInstead p)) q hs2Al hs2Over
        ((congrArg PriorityCheckCore.pending h2CoreG).trans hpend)
        ((congrArg PriorityCheckCore.afterRandom h2CoreG).trans hrand)
        ((congrArg PriorityCheckCore.stack h2CoreG).trans hstk)
        ((congrArg PriorityCheckCore.continuations h2CoreG).trans hcont)
        h2Sd h2Tasks
        (fun st hst => hnoStateTrig st (hst.trans h2CoreG))
        hs2Next (by dsimp only; rw [hs2Mine]; exact hchoose)
      generalize hs3 : s2.stepTrampolineOnceWith drain = r3 at h3
      cases r3 with
      | mk s3 b3 =>
        dsimp only at h3
        rcases h3 with ⟨rfl, h3Pres, h3Over, h3Pend, _⟩
        have hs4 : s3.stepTrampolineOnceWith drain = (s3, true) := by
          unfold stepTrampolineOnceWith
          have hpne : (s3.pending != .none) = true := by rw [h3Pend]; rfl
          simp [h3Over, hpne]
        have hloop : g0.runTrampolineLoopFuelWith drain 4 = (s3, true) := by
          unfold runTrampolineLoopFuelWith
          rw [hs1]; dsimp only
          unfold runTrampolineLoopFuelWith
          rw [hs2]; dsimp only
          unfold runTrampolineLoopFuelWith
          rw [hs3]; dsimp only
          unfold runTrampolineLoopFuelWith
          rw [hs4]; rfl
        have h3PendNe : s3.pending ≠ .none := by rw [h3Pend]; intro h; cases h
        refine ⟨s3, hloop, ?_⟩
        exact ((((combatSlicePreserved_withTaskMeta g none _).trans h1Pres).trans h2Pres).trans h3Pres).trans
          (finishRunUntilIdleOrPromptWith_combatSlicePreserved s3 drain g.taskInsertBase g.tasks (Or.inr (Or.inr (Or.inl h3PendNe))))

/-- Clean real-`trampolineDrain` exit characterization for post-declaration states:
either the trampoline stops immediately (`trampolineDrain_stopped_combatSlicePreserved`),
completes the 4-step clean priority-granting cycle
(`trampolineDrain_receivePriority_clean_combatSlicePreserved`), or completes the
4-step cycle pausing on `Pending.chooseTriggerToStack`
(`trampolineDrain_receivePriority_chooseTriggerToStack_combatSlicePreserved`). -/
def CleanPostDeclarationDrainState (g : Game) : Prop :=
  g.over = false ∧
  ((g.pending ≠ .none ∨ g.tasks.size ≤ g.activeStopDepth ∨ g.tasks.back?.any TaskFrame.isProposalScope = true) ∧
    (g.proposedSpell = none ∨ g.pending ≠ .none ∨ g.afterRandom ≠ .none) ∨
   (∃ p : PlayerId,
     PlayerSeatsAligned g.players ∧
     g.pending = .none ∧ g.afterRandom = .none ∧ g.currentBatch = none ∧
     g.stack = #[] ∧ g.continuations = #[] ∧ g.proposedSpell = none ∧
     g.players.any (·.lost) = false ∧ g.taskStopDepths = #[] ∧
     g.tasks = #[.driver (.receivePriority p .full)] ∧
     (∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.runSingleSbaPass = (st, false)) ∧
     (∀ st : Game, priorityCheckCore st = priorityCheckCore g → st.queueStateTriggers = st) ∧
     (g.waitingTriggers = #[] ∨
       ∃ q : PlayerId,
         g.nextTriggerStackingPlayer? = some q ∧
         let mine := g.waitingTriggersOf q
         let allIdentical :=
           match mine[0]? with
           | none => true
           | some first =>
             mine.size ≤ 1 ||
               mine.all (fun w =>
                 w.source.id == first.source.id && w.ability == first.ability &&
                   w.pattern == first.pattern && w.causeId == first.causeId &&
                   w.causeIds == first.causeIds && w.causeController == first.causeController &&
                   w.lastKnownPower == first.lastKnownPower && w.lastKnownToughness == first.lastKnownToughness &&
                   w.delayedTrigger == first.delayedTrigger && w.abilityEffect == first.abilityEffect &&
                   w.isReflexive == first.isReflexive)
         (allIdentical || mine.all (·.ordered)) = false)))

theorem trampolineDrain_cleanPostDeclaration_combatSlicePreserved (g : Game)
    (hclean : CleanPostDeclarationDrainState g) :
    CombatSlicePreserved g (trampolineDrain g 0) := by
  rcases hclean with ⟨hover, hstopped | ⟨p, hal, hpend, hrand, hbatch, hstk, hcont, hprop, hnoLost, hstop, htasks, hnoSba, hnoSt, hwt⟩⟩
  · rcases hstopped with ⟨hs, hno⟩
    apply trampolineDrain_stopped_combatSlicePreserved g 0 hover _ hno
    rcases hs with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr h3)
  · rcases hwt with hemp | ⟨q, hnext, hchoose⟩
    · exact trampolineDrain_receivePriority_clean_combatSlicePreserved g p hal hover hpend hrand
        hbatch hstk hcont hemp hprop hnoLost hstop htasks hnoSba hnoSt
    · exact trampolineDrain_receivePriority_chooseTriggerToStack_combatSlicePreserved g p q hal hover
        hpend hrand hbatch hstk hcont hprop hnoLost hstop htasks hnoSba hnoSt hnext hchoose

/-- **Real End-to-End CR 508.8 Empty-Declaration Skip Theorem (`Game.declareAttackers`
with Real `trampolineDrain`)**:
Starting from a clean `.declareAttackers` state with `hadAttackersThisCombat = false`
(no creature put onto the battlefield attacking earlier this combat), no open batch,
no pending Noctis triggers, empty `stack`/`tasks`/`continuations`/`waitingTriggers`,
aligned living seats, and no pending SBAs or state-triggered abilities, if the
**real hook-free `Game.declareAttackers p #[] ...`** (executing real
`trampolineDrain` through the complete 4-step priority-granting cycle
`.receivePriority .full` → clean `.sbaFixpoint` → `.receivePriority .afterSba` →
stopped → `finishRunUntilIdleOrPromptWith`) succeeds with `gOut` (with `!gOut.over`
and empty mana pools), then `gOut.stepTurnMachineWith stepDrain .advanceStep`
skips BOTH `.declareBlockers` and `.combatDamage` and chains
`.driver (.turnStep (.beginStepCont .endOfCombat))`. -/
theorem declareAttackers_empty_ok_advanceStep_skips
    (g : Game) (stepDrain : TrampolineDrain) (p : PlayerId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (gOut : Game)
    (haligned : PlayerSeatsAligned g.players)
    (hover0 : g.over = false)
    (hstep : g.step = .declareAttackers)
    (hnoAtk : g.hadAttackersThisCombat = false)
    (hrand : g.afterRandom = .none)
    (hbatch : g.currentBatch = none)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hcont : g.continuations = #[])
    (hwt : g.waitingTriggers = #[])
    (hprop : g.proposedSpell = none)
    (hnoLost : g.players.any (·.lost) = false)
    (hstop : g.taskStopDepths = #[])
    (htasks : g.tasks = #[])
    (hnoNoctis : (g.delayedTriggers.filter fun dt =>
      match dt.kind with
      | .atOwnersNextDeclareAttackers oid _ _ _ =>
        g.stillInGame dt.controller && (g.findObject? oid).any (fun o => o.owner == g.activePlayer)
      | _ => false).isEmpty = true)
    (hnoSba : ∀ st : Game, priorityCheckCore st = { priorityCheckCore g with pending := .none } →
      st.runSingleSbaPass = (st, false))
    (hnoStateTrig : ∀ st : Game, priorityCheckCore st = { priorityCheckCore g with pending := .none } →
      st.queueStateTriggers = st)
    (hok : g.declareAttackers p #[] defender each planeswalkers #[] = Except.ok gOut)
    (hover : gOut.over = false)
    (hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := gOut.recordStepEnded .declareAttackers
    gOut.stepTurnMachineWith stepDrain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .endOfCombat))) := by
  unfold declareAttackers at hok
  rw [declareAttackersWith_empty_eq_commit g trampolineDrain p defender each planeswalkers #[]] at hok
  unfold commitDeclaredAttackersWith at hok
  by_cases hguard : (g.pending != .declareAttackers || g.priorityInstead g.activePlayer != p) = true
  · simp only [hguard, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hok
    cases hok
  · have hok_bind : ∀ {α β : Type} (a : α) (f : α → Except String β),
        (Bind.bind (Except.ok a) f) = f a := fun _ _ => rfl
    have herr_bind : ∀ {α β : Type} (e : String) (f : α → Except String β),
        (Bind.bind (Except.error e) f) = Except.error e := fun _ _ => rfl
    simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hok
    have hvalIn : g.validateDeclaredAttackerInputs #[] #[] = Except.ok () := rfl
    rw [hvalIn, hok_bind] at hok
    let bodyEmpty : Game → Except String Game := fun g0 => do
      let (decls, steps) ← g0.collectDeclaredAttackers p #[] defender each planeswalkers
      let gPreTap := g0
      let mut g := g0.applyDeclaredEnlistPairs p #[]
      if !decls.isEmpty then
        let taggedDecls :=
          decls.map fun (eo, tgt) =>
            let otherDecl := decls.any (fun (eo', _) => eo'.id != eo.id)
            let otherLive := g.battlefield.any (fun x =>
              x.status.attacking && some x.id != eo.id)
            ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
        g := g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls
          (cause := some (.turnBased .declareAttackers)))
      applyDeclaredAttackerSteps gPreTap g p steps #[]
    have hbody : ∀ g0 : Game, bodyEmpty g0 = Except.ok g0 := fun g0 => by
      dsimp only [bodyEmpty]; rw [collectDeclaredAttackers_empty]; rfl
    have hbodyDef : (fun g : Game => do
        let (decls, steps) ← g.collectDeclaredAttackers p #[] defender each planeswalkers
        let gPreTap := g
        let mut g := g.applyDeclaredEnlistPairs p #[]
        if !decls.isEmpty then
          let taggedDecls :=
            decls.map fun (eo, tgt) =>
              let otherDecl := decls.any (fun (eo', _) => eo'.id != eo.id)
              let otherLive := g.battlefield.any (fun x =>
                x.status.attacking && some x.id != eo.id)
              ({ eo with attackingAlone := !otherDecl && !otherLive }, tgt)
          g := g.record (GameEvent.attackersDeclared g.turnNumber p taggedDecls
            (cause := some (.turnBased .declareAttackers)))
        applyDeclaredAttackerSteps gPreTap g p steps #[]) = bodyEmpty := rfl
    rw [hbodyDef] at hok
    -- Evaluate `withBatchM` on empty body with `g.currentBatch = none`
    have hpendDecl : g.pending = .declareAttackers := by
      cases hp : g.pending with
      | declareAttackers => rfl
      | _ => exfalso; apply hguard; rw [hp]; rfl
    let g2Raw : Game := { g with currentBatch := none, openBatch := {}, openBatchSuppressInteractive := false }
    let suppressFin : Bool := g.openBatchSuppressInteractive || g.suppressInteractiveReplay
    let g1 : Game := if suppressFin || g2Raw.suppressInteractiveReplay then g2Raw
      else g2Raw.flushPendingPfeCheck (keepStillPlayable := g2Raw.hasPendingPfeWork)
    have hg1Eq : g.withBatchM (some (.turnBased .declareAttackers)) bodyEmpty = Except.ok g1 := by
      let g0 : Game :=
        { g with
          currentBatch := some (⟨g.nextBatchId⟩, some (.turnBased .declareAttackers))
          openBatch := g.captureOpenBatchSnapshot
          openBatchSuppressInteractive := false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }
      have hfinEq : g0.finishOpenBatchSync ⟨g.nextBatchId⟩ g.events.size
          (false || g.openBatchSuppressInteractive || g0.suppressInteractiveReplay) = g1 := by
        unfold finishOpenBatchSync
        dsimp only
        have hextr : g.events.extract (min g.events.size g.events.size) g.events.size = #[] := by simp
        change (let g3 := if ((false || g.openBatchSuppressInteractive || g.suppressInteractiveReplay) || g2Raw.over || g2Raw.suppressInteractiveReplay ||
            ((g.events.extract (min g.events.size g.events.size) g.events.size).filter (fun ev =>
              match ev.change with | .rules _ => ev.batch == some ⟨g.nextBatchId⟩ | .engine _ => false)).isEmpty) = true then g2Raw else _
          if ((false || g.openBatchSuppressInteractive || g.suppressInteractiveReplay) || g3.suppressInteractiveReplay) = true then g3
          else g3.flushPendingPfeCheck (keepStillPlayable := g3.hasPendingPfeWork)) = g1
        rw [hextr]
        simp only [Array.filter_empty, Array.isEmpty_empty, Bool.or_true, ↓reduceIte, Bool.false_or]
        rfl
      have hg1Meta := flushPendingPfeCheck_priorityCheckCore g2Raw g2Raw.hasPendingPfeWork
      have hg1Qle : g1.queuedLinkedExile = #[] := by
        dsimp only [g1]; split
        · exact hqle
        · exact (congrArg PriorityCheckCore.queuedLinkedExile hg1Meta.1).trans hqle
      have hwrap : ∀ (p : Game × Except String Unit),
          p = (g1, Except.ok ()) →
          (p.2.map fun a =>
            (if p.1.currentBatch.isSome || p.1.queuedLinkedExile.isEmpty then p.1
             else p.1.flushQueuedLinkedExile, a)).map Prod.fst = Except.ok g1 := by
        intro p hp
        rw [hp]
        dsimp only [Except.map]
        simp [hg1Qle]
      unfold withBatchM withBatchExcept withBatchReturn
      dsimp only
      apply hwrap
      unfold withBatchCoreReturn
      rw [hbatch]
      dsimp only [Bind.bind, Except.bind, pure, Except.pure]
      rw [hbody]
      dsimp only
      have hite : ∀ (c : Bool) (t e : Game × Except String Unit),
          c = false → e = (g1, Except.ok ()) → (if c = true then t else e) = (g1, Except.ok ()) :=
        fun _ _ _ hc he => by rw [hc, he]; rfl
      apply hite
      · change (!(false || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay || g.over || g.suppressInteractiveReplay) &&
            match g.pending with
            | .chooseReplacement .. | .chooseLegend .. => true
            | .none => false
            | _ =>
              (g.tasks.filter (fun | TaskFrame.work _ | TaskFrame.sbaFixpoint _ => true | _ => false)) !=
                (g.tasks.filter (fun | TaskFrame.work _ | TaskFrame.sbaFixpoint _ => true | _ => false))) = false
        rw [hpendDecl, htasks]; simp; intro _ _ _ _ _; rfl
      · exact congrArg (·, Except.ok ()) hfinEq
    rw [hg1Eq, hok_bind] at hok
    have hg2RawPres : CombatSlicePreserved g g2Raw :=
      ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ _ => rfl, fun _ hi hge => absurd hi (Nat.not_lt.mpr hge), fun h => h⟩
    have hg1Pres : CombatSlicePreserved g g1 := by
      dsimp only [g1]; split
      · exact hg2RawPres
      · exact hg2RawPres.trans (flushPendingPfeCheck_preserves_hadAttackersThisCombat g2Raw g2Raw.hasPendingPfeWork).1
    have hg2RawCore : priorityCheckCore g2Raw = priorityCheckCore g := by
      unfold priorityCheckCore g2Raw; dsimp only; congr 1; exact hbatch.symm
    have hg1Core : priorityCheckCore g1 = priorityCheckCore g ∧ g1.tasks = #[] ∧ g1.taskStopDepths = #[] ∧ g1.delayedTriggers = g.delayedTriggers := by
      dsimp only [g1]; split
      · exact ⟨hg2RawCore, htasks, hstop, rfl⟩
      · have hf := flushPendingPfeCheck_priorityCheckCore g2Raw g2Raw.hasPendingPfeWork
        exact ⟨hf.1.trans hg2RawCore, hf.2.1.trans htasks, hf.2.2.1.trans hstop, hf.2.2.2⟩
    have hg1Dt : g1.delayedTriggers = g.delayedTriggers := hg1Core.2.2.2
    cases hpostVal : g1.validatePostDeclarationCombatRules p #[] with
    | error e => rw [hpostVal, herr_bind] at hok; cases hok
    | ok _ =>
      rw [hpostVal, hok_bind] at hok
      dsimp only [Bind.bind, Except.bind, pure, Except.pure, Array.foldl_empty, Array.isEmpty_empty, ↓reduceIte] at hok
      have htax : ¬((0 : Nat) > 0) := Nat.not_lt.mpr (Nat.le_refl 0)
      simp only [htax, ↓reduceIte] at hok
      let g2 := g1.logMsg s!"{g1.playerName p} does not attack"
      have h2 := logMsg_meta g1 s!"{g1.playerName p} does not attack"
      have h2Core : priorityCheckCore g2 = priorityCheckCore g := h2.2.1.trans hg1Core.1
      have h2Dt : g2.delayedTriggers = g.delayedTriggers := hg1Dt
      have h2NoNoctis : g2.fireNoctisDeclareAttackersTriggers = g2 := by
        have hfire : ∀ (st : Game),
            (st.delayedTriggers.filter fun dt =>
              match dt.kind with
              | .atOwnersNextDeclareAttackers oid _ _ _ =>
                st.stillInGame dt.controller && (st.findObject? oid).any (fun (o : GameObject) => o.owner == st.activePlayer)
              | _ => false).isEmpty = true →
            st.fireNoctisDeclareAttackersTriggers = st := by
          intro st hfe
          unfold fireNoctisDeclareAttackersTriggers
          dsimp only
          have hiteFalse : ∀ (c : Bool) (t e : Game), c = false → (if c = true then t else e) = e :=
            fun _ _ _ hc => by rw [hc]; rfl
          apply hiteFalse
          simp only [Bool.not_eq_false']
          exact hfe
        apply hfire g2
        have hstEq : ∀ q, g2.stillInGame q = g.stillInGame q := by
          intro q; unfold stillInGame Game.HasPlayer Game.playerOf
          have hplEq : g2.players = g.players := congrArg PriorityCheckCore.players h2Core
          simp only [hplEq]; rfl
        have hfoEq : ∀ oid, g2.findObject? oid = g.findObject? oid := by
          intro oid
          have hobjEq : g2.objects = g.objects := congrArg PriorityCheckCore.objects h2Core
          have hidxEq : objIndexSig g2.stateIndex = objIndexSig g.stateIndex := congrArg PriorityCheckCore.idxSig h2Core
          have hfi : g2.findObjectIdx? oid = g.findObjectIdx? oid :=
            findObjectIdx?_eq_of_same_objIdx_and_ids
              (congrArg Prod.fst hidxEq) (congrArg (fun x => x.2.1) hidxEq) (congrArg (fun x => x.2.2.1) hidxEq)
              (congrArg Array.size hobjEq) (fun k hk => by simp [hobjEq]) oid
          unfold findObject?; rw [hfi, hobjEq]
        have hapEq : g2.activePlayer = g.activePlayer := congrArg PriorityCheckCore.activePlayer h2Core
        have hpredEq : (fun dt : DelayedTrigger =>
            match dt.kind with
            | .atOwnersNextDeclareAttackers oid _ _ _ =>
              g2.stillInGame dt.controller && (g2.findObject? oid).any (fun (o : GameObject) => o.owner == g2.activePlayer)
            | _ => false) = (fun dt : DelayedTrigger =>
            match dt.kind with
            | .atOwnersNextDeclareAttackers oid _ _ _ =>
              g.stillInGame dt.controller && (g.findObject? oid).any (fun (o : GameObject) => o.owner == g.activePlayer)
            | _ => false) := by
          funext dt; cases dt.kind <;> simp [hstEq, hfoEq, hapEq]
        rw [h2Dt, hpredEq]; exact hnoNoctis
      let g4 := g2.change (.pending .none)
      have h4 := change_pending_meta g2 .none
      have h4Core : priorityCheckCore g4 = { priorityCheckCore g with pending := .none } := by
        rw [h4.2.1, h2Core]
      have h4Tasks : g4.tasks = #[] := (h4.2.2.1.trans h2.2.2.1).trans hg1Core.2.1
      have h4Sd : g4.taskStopDepths = #[] := (h4.2.2.2.trans h2.2.2.2).trans hg1Core.2.2.1
      have h4Stk : g4.stack = #[] := (congrArg PriorityCheckCore.stack h4Core).trans hstk
      have h4Pend : g4.pending = .none := congrArg PriorityCheckCore.pending h4Core
      have h4Res : g4.result = g.result := congrArg PriorityCheckCore.result h4Core
      have h4Over : g4.over = false := by unfold Game.over at hover0 ⊢; rw [h4Res]; exact hover0
      have h4Prompt : g4.promptTriggerTargetsIfNeeded = g4 := promptTriggerTargetsIfNeeded_of_stack_empty g4 h4Stk
      have h4Eco : g4.ensureControlOwner p =
          let g' := g4.change (.insertTask 0 (.driver (.receivePriority (g4.priorityInstead p))))
          match g4.taskInsertBase with | some b => { g' with taskInsertBase := some (b + 1) } | none => g' := by
        unfold ensureControlOwner hasControlOwner insertBottomDriver
        simp only [h4Over, h4Tasks, Array.any_empty, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rfl
      let gPre := g4.ensureControlOwner p
      have h5 := change_insertTask_meta g4 0 (.driver (.receivePriority (g4.priorityInstead p)))
      have hPrePres : CombatSlicePreserved g gPre := by
        have h5p : CombatSlicePreserved g4 gPre := by
          dsimp only [gPre]; rw [h4Eco]
          cases g4.taskInsertBase with
          | none => exact h5.1
          | some b => exact h5.1.trans (combatSlicePreserved_withTaskMeta _ _ _)
        exact ((hg1Pres.trans h2.1).trans h4.1).trans h5p
      have hPreCore : priorityCheckCore gPre = { priorityCheckCore g with pending := .none } := by
        have h5c : priorityCheckCore gPre = priorityCheckCore g4 := by
          dsimp only [gPre]; rw [h4Eco]; cases g4.taskInsertBase <;> exact h5.2.1
        exact h5c.trans h4Core
      have hPreTasks : gPre.tasks = #[.driver (.receivePriority (g4.priorityInstead p) .full)] := by
        have h5t : gPre.tasks =
            (let pos := min 0 g4.tasks.size
             g4.tasks.extract 0 pos ++ #[.driver (.receivePriority (g4.priorityInstead p))] ++ g4.tasks.extract pos g4.tasks.size) := by
          dsimp only [gPre]; rw [h4Eco]; cases g4.taskInsertBase <;> exact h5.2.2.1
        rw [h5t, h4Tasks]; rfl
      have hPreSd : gPre.taskStopDepths = #[] := by
        have h5s : gPre.taskStopDepths = g4.taskStopDepths.map (fun s => if min 0 g4.tasks.size < s then s + 1 else s) := by
          dsimp only [gPre]; rw [h4Eco]; cases g4.taskInsertBase <;> exact h5.2.2.2.1
        rw [h5s, h4Sd]; simp
      have hPendBne : (Pending.none != Pending.none) = false := rfl
      have hOutEq : gOut = trampolineDrain gPre 0 := by
        change (let g3 := g2.fireNoctisDeclareAttackersTriggers.change (.pending .none)
                if g3.tasks.isEmpty then
                  let g3 := g3.promptTriggerTargetsIfNeeded
                  if g3.pending != .none then Except.ok (g3.ensureControlOwner p)
                  else Except.ok (trampolineDrain (g3.ensureControlOwner p) 0)
                else Except.ok (trampolineDrain (g3.ensureControlOwner p) 0)) = Except.ok gOut at hok
        rw [h2NoNoctis] at hok
        change (if g4.tasks.isEmpty then
                  let g3 := g4.promptTriggerTargetsIfNeeded
                  if g3.pending != .none then Except.ok (g3.ensureControlOwner p)
                  else Except.ok (trampolineDrain (g3.ensureControlOwner p) 0)
                else Except.ok (trampolineDrain (g4.ensureControlOwner p) 0)) = Except.ok gOut at hok
        simp only [h4Tasks, Array.isEmpty_empty, ↓reduceIte, h4Prompt, h4Pend, hPendBne,
          Bool.false_eq_true, Except.ok.injEq] at hok
        exact hok.symm
      have hPrePl : gPre.players = g.players := congrArg PriorityCheckCore.players hPreCore
      have hPreRes : gPre.result = g.result := congrArg PriorityCheckCore.result hPreCore
      have hDrain : CombatSlicePreserved gPre (trampolineDrain gPre 0) :=
        trampolineDrain_receivePriority_clean_combatSlicePreserved gPre (g4.priorityInstead p)
          (by rw [hPrePl]; exact haligned)
          (by unfold Game.over at hover0 ⊢; rw [hPreRes]; exact hover0)
          (congrArg PriorityCheckCore.pending hPreCore)
          ((congrArg PriorityCheckCore.afterRandom hPreCore).trans hrand)
          ((congrArg PriorityCheckCore.currentBatch hPreCore).trans hbatch)
          ((congrArg PriorityCheckCore.stack hPreCore).trans hstk)
          ((congrArg PriorityCheckCore.continuations hPreCore).trans hcont)
          ((congrArg PriorityCheckCore.waitingTriggers hPreCore).trans hwt)
          ((congrArg PriorityCheckCore.proposedSpell hPreCore).trans hprop)
          (by rw [hPrePl]; exact hnoLost)
          hPreSd hPreTasks
          (fun st hst => hnoSba st (hst.trans hPreCore))
          (fun st hst => hnoStateTrig st (hst.trans hPreCore))
      have hTotal : CombatSlicePreserved g gOut := by rw [hOutEq]; exact hPrePres.trans hDrain
      exact stepTurnMachineWith_advanceStep_declareAttackers_skip_emptyMana gOut stepDrain hover
        (hTotal.step_eq.trans hstep) (hTotal.preserves_hadAttackersThisCombat_false hnoAtk) hmana

/-- **Real End-to-End CR 508.8 Non-Empty-Declaration Non-Skip Theorem
(`commitDeclaredAttackersWith trampolineDrain`, Arbitrary / Non-Empty `enlistedPairs`)**:
Starting from `.declareAttackers` with `pendingExtraSteps = #[]`,
`queuedLinkedExile = #[]`, and `stack = #[]`, if
`commitDeclaredAttackersWith trampolineDrain` succeeds with a non-empty `ids`
array and **arbitrary** (possibly non-empty) `enlistedPairs`, and the
post-declaration pre-drain state satisfies `CleanPostDeclarationDrainState`
(stopped, clean 4-step priority-granting cycle, or 4-step
`Pending.chooseTriggerToStack` pause), then **real `trampolineDrain`** preserves
`step`, `pendingExtraSteps`, and `hadAttackersThisCombat = true` unconditionally,
and `gOut.stepTurnMachineWith stepDrain .advanceStep` does NOT skip — it chains
`.driver (.turnStep (.beginStepCont .declareBlockers))`. -/
theorem commitDeclaredAttackersWith_nonempty_ok_trampoline_advanceStep_noSkip
    (g : Game) (stepDrain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[])
    (enlistedPairs : Array (ObjectId × ObjectId) := #[])
    (gOut : Game)
    (hstep : g.step = .declareAttackers)
    (hnoExtra : g.pendingExtraSteps = #[])
    (hne : ids.isEmpty = false)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hclean : ∀ gPre : Game, gOut = trampolineDrain gPre 0 → CleanPostDeclarationDrainState gPre)
    (hok : g.commitDeclaredAttackersWith trampolineDrain p ids defender each planeswalkers exertAttackers enlistedPairs = Except.ok gOut)
    (hover : gOut.over = false)
    (hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := gOut.recordStepEnded .declareAttackers
    gOut.stepTurnMachineWith stepDrain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  rcases commitDeclaredAttackersWith_nonempty_ok_makes_hadAttackersThisCombat
      g trampolineDrain p ids defender each planeswalkers exertAttackers enlistedPairs gOut hne hqle hstk hok with
    ⟨gPre, hEq, hStepPre, hExtraPre, hSlicePre, hHadPre⟩
  rcases hEq with hEq1 | hEqD
  · rw [hEq1] at hover hmana ⊢
    exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana gPre stepDrain hover
      (hStepPre.trans hstep) hHadPre (by rw [hExtraPre, hnoExtra]; rfl) hmana
  · have hDr := trampolineDrain_cleanPostDeclaration_combatSlicePreserved gPre (hclean gPre hEqD)
    rw [hEqD] at hover hmana ⊢
    exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana (trampolineDrain gPre 0) stepDrain hover
      (hDr.step_eq.trans (hStepPre.trans hstep))
      (hDr.preserves_hadAttackersThisCombat_of_slice_any hSlicePre)
      (by rw [hDr.extraSteps_eq, hExtraPre, hnoExtra]; rfl) hmana

/-- **Real End-to-End CR 508.8 Non-Empty `Game.declareAttackers` Non-Skip Theorem**:
Composes the hook-free entry point `Game.declareAttackers` (which calls
`declareAttackersWith trampolineDrain`) when non-empty `ids` are declared with
no Enlist prompt into `.advanceStep` chaining `.beginStepCont .declareBlockers`. -/
theorem declareAttackers_nonempty_ok_noEnlist_advanceStep_noSkip
    (g : Game) (stepDrain : TrampolineDrain) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[])
    (gOut : Game)
    (hstep : g.step = .declareAttackers)
    (hnoExtra : g.pendingExtraSteps = #[])
    (hne : ids.isEmpty = false)
    (hnoEnlist :
      (ids.foldl (fun acc id =>
        match g.findObject? id with
        | some o =>
          let cnt := ((g.currentKeywords o).filter (· == .simple (.mechanic .enlist))).size
          acc ++ Array.replicate cnt id
        | none => acc) #[]).isEmpty = true ∨
      (g.legalEnlistCandidates p ids #[]).isEmpty = true)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hclean : ∀ gPre : Game, gOut = trampolineDrain gPre 0 → CleanPostDeclarationDrainState gPre)
    (hok : g.declareAttackers p ids defender each planeswalkers exertAttackers = Except.ok gOut)
    (hover : gOut.over = false)
    (hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := gOut.recordStepEnded .declareAttackers
    gOut.stepTurnMachineWith stepDrain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  unfold declareAttackers at hok
  rcases declareAttackersWith_nonempty_ok_noEnlist_makes_hadAttackersThisCombat
      g trampolineDrain p ids defender each planeswalkers exertAttackers gOut hne hnoEnlist hqle hstk hok with
    ⟨gPre, hEq, hStepPre, hExtraPre, hSlicePre, hHadPre⟩
  rcases hEq with hEq1 | hEqD
  · rw [hEq1] at hover hmana ⊢
    exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana gPre stepDrain hover
      (hStepPre.trans hstep) hHadPre (by rw [hExtraPre, hnoExtra]; rfl) hmana
  · have hDr := trampolineDrain_cleanPostDeclaration_combatSlicePreserved gPre (hclean gPre hEqD)
    rw [hEqD] at hover hmana ⊢
    exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana (trampolineDrain gPre 0) stepDrain hover
      (hDr.step_eq.trans (hStepPre.trans hstep))
      (hDr.preserves_hadAttackersThisCombat_of_slice_any hSlicePre)
      (by rw [hDr.extraSteps_eq, hExtraPre, hnoExtra]; rfl) hmana

/-- **Real End-to-End CR 508.8 / 702.154a Post-Enlist Non-Skip Theorem
(`BoolAndObjects.lean` `answerChooseObjects` → `commitDeclaredAttackersWith trampolineDrain`
→ `.advanceStep`)**:
Completing the final CR 702.154a Enlist choice via `answerChooseObjects` — either
by `.decline` (with arbitrary `enlistedPairs`) or by `.objects #[enlId]` (with
guaranteed non-empty `enlistedPairs.push (attackerId, enlId)`) — and draining
via real `trampolineDrain` (either hitting a concrete `CleanPostDeclarationDrainState`
stop/priority/trigger-ordering outcome OR any multi-step drain preserving `step`,
`pendingExtraSteps`, and `CombatSliceTruePreserved`, e.g., stacking and resolving
the Enlist reflexive trigger) ensures `.advanceStep` does NOT skip and chains
`.driver (.turnStep (.beginStepCont .declareBlockers))`. -/
theorem answerChooseObjects_enlistCreature_final_ok_advanceStep_noSkip
    (g : Game) (stepDrain : TrampolineDrain) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (attackerId : ObjectId) (remainingAttackers : Array ObjectId)
    (enlistedPairs : Array (ObjectId × ObjectId)) (declarer : PlayerId)
    (allIds : Array ObjectId) (defender : Option PlayerId)
    (each : Array (Option PlayerId)) (planeswalkers : Array (Option ObjectId))
    (exertAttackers : Array ObjectId) (answer : ChoiceAnswer) (gOut : Game)
    (hstep : g.step = .declareAttackers)
    (hnoExtra : g.pendingExtraSteps = #[])
    (hact : spec.action = .enlistCreature attackerId remainingAttackers enlistedPairs
      declarer allIds defender each planeswalkers exertAttackers)
    (hpol : spec.policy = .range 0 1 true)
    (hne : allIds.isEmpty = false)
    (hqle : g.queuedLinkedExile = #[])
    (hstk : g.stack = #[])
    (hanswer :
      (answer = .decline ∧
        (remainingAttackers[0]? = none ∨
          (g.legalEnlistCandidates declarer allIds (enlistedPairs.map Prod.snd)).isEmpty = true)) ∨
      (∃ (enlId : ObjectId) (enlObj : GameObject),
        answer = .objects #[enlId] ∧
        spec.liveZone? = some .battlefield ∧
        spec.requireUntapped = true ∧
        spec.distinctPowers = false ∧
        spec.distinctManaValues = false ∧
        spec.minCardTypes? = none ∧
        spec.shareLandType = false ∧
        spec.candidates.contains enlId = true ∧
        g.findObject? enlId = some enlObj ∧
        enlObj.isOnBattlefield = true ∧
        enlObj.status.tapped = false ∧
        (remainingAttackers[0]? = none ∨
          (g.legalEnlistCandidates declarer allIds
            ((enlistedPairs.push (attackerId, enlId)).map Prod.snd)).isEmpty = true)))
    (hdrain : ∀ gPre : Game, gOut = trampolineDrain gPre 0 →
      CleanPostDeclarationDrainState gPre ∨
      ((trampolineDrain gPre 0).step = gPre.step ∧
       (trampolineDrain gPre 0).pendingExtraSteps = gPre.pendingExtraSteps ∧
       CombatSliceTruePreserved gPre (trampolineDrain gPre 0)))
    (hok : g.answerChooseObjects p resolvingForObj spec answer = Except.ok gOut)
    (hover : gOut.over = false)
    (hmana : gOut.players.any (fun pl => gOut.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    let g2 := gOut.recordStepEnded .declareAttackers
    gOut.stepTurnMachineWith stepDrain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .declareBlockers))) := by
  rcases answerChooseObjects_enlistCreature_final_ok_makes_hadAttackersThisCombat
      g p resolvingForObj spec attackerId remainingAttackers enlistedPairs declarer allIds
      defender each planeswalkers exertAttackers answer gOut hact hpol hne hqle hstk hanswer hok with
    ⟨gPre, hEq, hStepPre, hExtraPre, hSlicePre, hHadPre⟩
  rcases hEq with hEq1 | hEqD
  · rw [hEq1] at hover hmana ⊢
    exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana gPre stepDrain hover
      (hStepPre.trans hstep) hHadPre (by rw [hExtraPre, hnoExtra]; rfl) hmana
  · rcases hdrain gPre hEqD with hclean | ⟨hStepD, hExtraD, hSliceD⟩
    · have hDr := trampolineDrain_cleanPostDeclaration_combatSlicePreserved gPre hclean
      rw [hEqD] at hover hmana ⊢
      exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana (trampolineDrain gPre 0) stepDrain hover
        (hDr.step_eq.trans (hStepPre.trans hstep))
        (hDr.preserves_hadAttackersThisCombat_of_slice_any hSlicePre)
        (by rw [hDr.extraSteps_eq, hExtraPre, hnoExtra]; rfl) hmana
    · rw [hEqD] at hover hmana ⊢
      exact stepTurnMachineWith_advanceStep_declareAttackers_noSkip_emptyMana (trampolineDrain gPre 0) stepDrain hover
        (hStepD.trans (hStepPre.trans hstep))
        (hSliceD.preserves_hadAttackersThisCombat_true hSlicePre)
        (by rw [hExtraD, hExtraPre, hnoExtra]; rfl) hmana

end Game
end Mtg.Engine
