import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreActions

/-!
# CR 512.1 Ending Phase Formal Proofs (`Mtg.Engine.Proofs.RulesEndingPhase`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every clause
and runtime interaction of **CR 512.1** (6 November 2026 Comprehensive Rules):

> **512. Ending Phase**
> **512.1.** The ending phase consists of two steps: end and cleanup.

The suite is organized into seven sections:

1. **Turn-Structure, Exact Step Membership, Cardinality, Ordering & Phase
   Metadata (`Turn.lean`, `Turns.lean`, CR 512.1 / 500.1 / 513 / 514)**:
   - `Phase.ending_englishName`, `Step.end_englishName`,
     `Step.cleanup_englishName`, `Step.end_phase`, `Step.cleanup_phase`,
     `Step.phase_eq_ending_iff` (exact two-step membership: `end` and `cleanup`
     and no other step), `Step.end_ne_cleanup`, `Step.all_filter_ending` (exact
     order `[.end, .cleanup]`), `Step.ending_step_count` (exact cardinality `2`),
     `Step.end_orderIndex`, `Step.cleanup_orderIndex`, `Step.end_before_cleanup`,
     `Step.ending_is_final_phase` (final phase of the turn), `Step.end_next?`,
     `Step.cleanup_next?`, `Step.postcombatMain_next?`,
     `Step.next?_eq_some_end_iff`, `Step.next?_eq_some_cleanup_iff`,
     `Step.next?_eq_none_iff_cleanup`, `Step.ending_not_main_not_combat`,
     `Step.end_playersReceivePriority`, `Step.cleanup_playersReceivePriority`,
     `Game.isPhaseStartStep_end`, `Game.isPhaseStartStep_cleanup`,
     `Game.isPhaseStartStep_ending_iff`.

2. **Ending-Phase Event Reducers, Priority, Sorcery-Speed & Extra-Combat Gates
   (`Layers/ApplyChange.lean`, `Timing.lean`, `Layers/CombatQueries.lean`,
   CR 512.1 / 500.8 / 505 / 513.2 / 514.3 / 514.3a)**:
   - `Game.applyPhaseBeganEvent_ending`, `Game.applyTurnEvent_phaseBegan_ending`,
     `Game.applyTurnEvent_stepBegan_end`, `Game.applyTurnEvent_stepBegan_cleanup`,
     `Game.applyTurnEvent_stepBegan_in_ending_iff`,
     `Game.applyTurnEvent_stepEnded_end`, `Game.applyTurnEvent_stepEnded_cleanup`,
     `Game.applyTurnEvent_phaseEnded_ending`,
     `Game.playersReceivePriority_of_end`,
     `Game.playersReceivePriority_of_cleanup`,
     `Game.asSorcery?_of_ending`,
     `Game.nextStepIsExtraCombat_of_ending` (unconditionally `false` in both
     `.end` and `.cleanup`).

3. **Ending-Phase Core-Field Preservation Across Mana Emptying & Event Recording
   (`Leaving/Permanent.lean`, `TriggerMatch/Batch.lean`, `Turns.lean`,
   CR 512.1 / 500.4–500.5 / 703.4q)**:
   - `Game.emptyManaPools_eq_self_of_empty`,
     `Game.emptyManaPools_preserves_endingFields` (arbitrary mana pools whenever
     `g.queuedLinkedExile = #[]`),
     `Game.clearProposalScopesFuel_preserves_endingFields`,
     `Game.record_phaseBegan_ending_preserves`,
     `Game.record_stepBegan_end_sets_step_and_phase`,
     `Game.record_stepBegan_cleanup_sets_step_and_phase`,
     `Game.record_stepEnded_ending_preserves`,
     `Game.record_phaseEnded_ending_preserves`.

4. **Turn-Machine Entry into `Phase.ending` (`Step.end`) (`Turns.lean`,
   CR 512.1 / 500.1 / 500.8 / 500.11 / 513.1)**:
   - Every normal and extra-phase entry route into `Step.end`:
     `Game.stepTurnMachineWith_advanceStep_postcombatMain_to_advanceAfterStepEnded`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_postcombatMain_enters_end`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_postcombatExtraCombat_enters_end`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_upkeepOnlyBeginning_enters_end`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_extraBeginningDraw_enters_end`,
     `Game.stepTurnMachineWith_beginStepBody_skippedExtraBeginningDraw_enters_end`,
     `Game.stepTurnMachineWith_beginStepCont_end_from_nonCombat`,
     `Game.stepTurnMachineWith_beginStepCont_end_from_endOfCombat`,
     `Game.stepTurnMachineWith_beginStep_end_records_phaseBegan_ending`,
     `Game.stepTurnMachineWith_beginStep_records_phaseBegan_ending_iff`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_end`,
     `Game.stepTurnMachineWith_beginStepBody_end`.

5. **Progression Within `Phase.ending`: `Step.end` → `Step.cleanup`
   (`Turns.lean`, `PriorityActions.lean`, `StateBasedActions.lean`,
   CR 512.1 / 500.9 / 513.2 / 514.1–514.3)**:
   - `Game.pass_end_all_passed_calls_advanceStep`,
     `Game.stepTurnMachineWith_advanceStep_end_chains_cleanup` (direct intra-phase
     transition `.end` → `.beginStepCont .cleanup` with no `phaseEnded .ending`,
     for arbitrary mana pools),
     `Game.stepTurnMachineWith_advanceStep_end_extraStep_same_phase`,
     `Game.stepTurnMachineWith_advanceStep_end_extraStep_other_phase`,
     `Game.stepTurnMachineWith_beginStepCont_cleanup`,
     `Game.stepTurnMachineWith_beginStep_cleanup_no_phaseBegan`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_cleanup`,
     `Game.stepTurnMachineWith_beginStepBody_cleanup`,
     `Game.stepTurnMachineWith_cleanupAfterDiscard`,
     `Game.stepTurnMachineWith_cleanupAfterClearEot`,
     `Game.stepSbaFixpointWith_forCleanup_chains_postSbaCleanup`.

6. **Exiting `Phase.ending`, CR 514.3a Extra Cleanup Within `Phase.ending` &
   CR 725.1d End-the-Turn Shortcut (`Turns.lean`, `PriorityActions.lean`,
   `Interpreter/DamageLife.lean`, CR 512.1 / 514.3 / 514.3a / 725.1d)**:
   - `Game.stepTurnMachineWith_postSbaCleanup_clean_ends_cleanup`,
     `Game.stepTurnMachineWith_postSbaCleanup_priority_stays_in_cleanup`,
     `Game.pass_cleanup_no_priority_rejected`,
     `Game.pass_cleanup_priority_all_passed_calls_advanceStep`,
     `Game.stepTurnMachineWith_advanceStep_cleanup_extra_cleanup`,
     `Game.stepTurnMachineWith_advanceStep_cleanup_repeats_when_priority_granted`
     (CR 514.3a repeated cleanup stays inside `Phase.ending` with no
     `phaseEnded .ending`),
     `Game.stepTurnMachineWith_advanceStep_cleanup_normal_ends_phase`,
     `Game.stepTurnMachineWith_endTurnAfterCleanupStepEnded` (emits
     `phaseEnded .ending` and chains `.startNextTurn true`),
     `Game.endTurnContinue_afterCombatExpiry_from_nonEnding` (CR 725.1d ends
     current phase, begins `Phase.ending`, and enters `.cleanup` directly),
     `Game.endTurnContinue_afterCombatExpiry_from_ending` (CR 725.1d inside
     `Phase.ending` jumps directly to `.cleanup` without ending/re-beginning
     `Phase.ending`).

7. **Trampoline Progression & Concrete End-to-End Witnesses (`Trampoline.lean`,
   CR 512.1 / 513 / 514 / 725.1d)**:
   - Single-step trampoline theorems
     `Game.stepTrampolineOnceWith_beginStepCont_end`,
     `Game.stepTrampolineOnceWith_beginStepBody_end`,
     `Game.stepTrampolineOnceWith_beginStepCont_cleanup`,
     `Game.stepTrampolineOnceWith_cleanupAfterClearEot`,
     `Game.stepTrampolineOnceWith_postSbaCleanup_priority`.
   - Concrete non-vacuous two-player witnesses verifying the actual step/phase
     order (`concrete_ending_phase_end_to_cleanup`,
     `concrete_ending_phase_extra_cleanup_stays_in_ending`,
     `concrete_endTurn_enters_ending_cleanup`).
-/

namespace Mtg.Engine

private local instance instLawfulBEqStepEP : LawfulBEq Step where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqPhaseEP : LawfulBEq Phase where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqPlayerIdEP : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private theorem step_beq_eq_decide (a b : Step) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem phase_beq_eq_decide (a b : Phase) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-! ## Section 1: Turn-Structure, Exact Step Membership, Cardinality, Ordering & Metadata -/

namespace Phase

/-- CR 512.1: Canonical English name of `Phase.ending`. -/
theorem ending_englishName : Phase.ending.englishName = "ending phase" := rfl

end Phase

namespace Step

/-- CR 512.1 / 513: Canonical English name of `Step.end`. -/
theorem end_englishName : Step.end.englishName = "end step" := rfl

/-- CR 512.1 / 514: Canonical English name of `Step.cleanup`. -/
theorem cleanup_englishName : Step.cleanup.englishName = "cleanup step" := rfl

/-- CR 512.1: The end step belongs to the ending phase. -/
theorem end_phase : Step.end.phase = .ending := rfl

/-- CR 512.1: The cleanup step belongs to the ending phase. -/
theorem cleanup_phase : Step.cleanup.phase = .ending := rfl

/-- CR 512.1: The ending phase consists of exactly two steps: end and cleanup.
No other step belongs to `Phase.ending`. -/
theorem phase_eq_ending_iff (s : Step) :
    s.phase = .ending ↔ s = .end ∨ s = .cleanup := by
  cases s <;> decide

/-- CR 512.1: The end step and cleanup step are distinct steps. -/
theorem end_ne_cleanup : Step.end ≠ Step.cleanup := by decide

/-- CR 512.1: Filtering the canonical turn step list `Step.all` to `Phase.ending`
yields exactly `[.end, .cleanup]` in order. -/
theorem all_filter_ending :
    Step.all.filter (fun s => s.phase == .ending) = [.end, .cleanup] := rfl

/-- CR 512.1: Exactly two steps belong to `Phase.ending`. -/
theorem ending_step_count :
    (Step.all.filter (fun s => s.phase == .ending)).length = 2 := rfl

/-- CR 512.1 / 500.1: `Step.end` has canonical order index `10`. -/
theorem end_orderIndex : Step.end.orderIndex = 10 := rfl

/-- CR 512.1 / 500.1: `Step.cleanup` has canonical order index `11`. -/
theorem cleanup_orderIndex : Step.cleanup.orderIndex = 11 := rfl

/-- CR 512.1: Within the ending phase, the end step immediately precedes the
cleanup step. -/
theorem end_before_cleanup :
    Step.end.orderIndex < Step.cleanup.orderIndex ∧
    Step.cleanup.orderIndex = Step.end.orderIndex + 1 := by
  decide

/-- CR 512.1 / 500.1: The ending phase is the final phase of a turn—every
non-ending step has a strictly smaller `orderIndex` than both `Step.end` and
`Step.cleanup`. -/
theorem ending_is_final_phase (s : Step) (h : s.phase ≠ .ending) :
    s.orderIndex < Step.end.orderIndex ∧ s.orderIndex < Step.cleanup.orderIndex := by
  cases s <;> simp [phase] at h <;> decide

/-- CR 512.1: The step immediately following `Step.end` is `Step.cleanup`. -/
theorem end_next? : Step.end.next? = some .cleanup := rfl

/-- CR 512.1 / 500.1: `Step.cleanup` is the last step of the turn (`next? = none`). -/
theorem cleanup_next? : Step.cleanup.next? = none := rfl

/-- CR 500.1 / 512.1: In a normal turn, `Step.postcombatMain` transitions to `Step.end`. -/
theorem postcombatMain_next? : Step.postcombatMain.next? = some .end := rfl

/-- CR 500.1 / 512.1: `Step.postcombatMain` is the unique step whose canonical
successor `next?` is `Step.end`. -/
theorem next?_eq_some_end_iff (s : Step) :
    s.next? = some .end ↔ s = .postcombatMain := by
  cases s <;> decide

/-- CR 512.1: `Step.end` is the unique step whose canonical successor `next?`
is `Step.cleanup`. -/
theorem next?_eq_some_cleanup_iff (s : Step) :
    s.next? = some .cleanup ↔ s = .end := by
  cases s <;> decide

/-- CR 512.1: `Step.cleanup` is the unique step with `next? = none`. -/
theorem next?_eq_none_iff_cleanup (s : Step) :
    s.next? = none ↔ s = .cleanup :=
  Step.next?_none_iff s

/-- CR 512.1 / 505 / 506: Neither ending-phase step is a main phase or combat step. -/
theorem ending_not_main_not_combat :
    Step.end.isMainPhase = false ∧ Step.cleanup.isMainPhase = false ∧
    Step.end.isCombatPhase = false ∧ Step.cleanup.isCombatPhase = false := by
  decide

/-- CR 512.1 / 513.2: Players receive priority during the end step. -/
theorem end_playersReceivePriority : Step.end.playersReceivePriority = true := rfl

/-- CR 512.1 / 514.3: Players do not normally receive priority during the cleanup step. -/
theorem cleanup_playersReceivePriority : Step.cleanup.playersReceivePriority = false := rfl

end Step

namespace Game

/-- CR 512.1 / 500.1: `Step.end` is the first step of `Phase.ending`. -/
theorem isPhaseStartStep_end : Game.isPhaseStartStep .end = true := rfl

/-- CR 512.1 / 500.1: `Step.cleanup` is the second step of `Phase.ending`, not its
phase-start step. -/
theorem isPhaseStartStep_cleanup : Game.isPhaseStartStep .cleanup = false := rfl

/-- CR 512.1 / 500.1: Among the steps of `Phase.ending`, `isPhaseStartStep` holds
if and only if the step is `Step.end`. -/
theorem isPhaseStartStep_ending_iff (s : Step) (h : s.phase = .ending) :
    Game.isPhaseStartStep s = true ↔ s = .end := by
  rcases (Step.phase_eq_ending_iff s).mp h with rfl | rfl <;> decide

/-! ## Section 2: Ending-Phase Event Reducers, Priority, Sorcery-Speed & Extra-Combat Gates -/

/-- CR 512.1: `applyPhaseBeganEvent` on `Phase.ending` is a pure event marker
that leaves state fields unchanged. -/
theorem applyPhaseBeganEvent_ending (g : Game) :
    g.applyPhaseBeganEvent .ending = g := by
  unfold applyPhaseBeganEvent
  rfl

/-- CR 512.1: `applyTurnEvent` on `.phaseBegan .ending` leaves state fields unchanged. -/
theorem applyTurnEvent_phaseBegan_ending (g : Game) :
    g.applyTurnEvent (.phaseBegan .ending) = g := by
  unfold applyTurnEvent
  exact applyPhaseBeganEvent_ending g

/-- CR 512.1 / 513: `applyTurnEvent (.stepBegan .end ap)` sets `step = .end`
(whose phase is `Phase.ending`). -/
theorem applyTurnEvent_stepBegan_end (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .end ap)).step = .end ∧
    (g.applyTurnEvent (.stepBegan .end ap)).step.phase = .ending := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact ⟨rfl, rfl⟩

/-- CR 512.1 / 514: `applyTurnEvent (.stepBegan .cleanup ap)` sets `step = .cleanup`
(whose phase is `Phase.ending`). -/
theorem applyTurnEvent_stepBegan_cleanup (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .cleanup ap)).step = .cleanup ∧
    (g.applyTurnEvent (.stepBegan .cleanup ap)).step.phase = .ending := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact ⟨rfl, rfl⟩

/-- CR 512.1: Applying `TurnEvent.stepBegan st ap` lands in `Phase.ending` if and
only if `st = .end` or `st = .cleanup`. -/
theorem applyTurnEvent_stepBegan_in_ending_iff (g : Game) (st : Step) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan st ap)).step.phase = .ending ↔
      st = .end ∨ st = .cleanup := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact Step.phase_eq_ending_iff st

/-- CR 512.1: `applyTurnEvent (.stepEnded .end)` leaves state fields unchanged. -/
theorem applyTurnEvent_stepEnded_end (g : Game) :
    g.applyTurnEvent (.stepEnded .end) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-- CR 512.1: `applyTurnEvent (.stepEnded .cleanup)` leaves state fields unchanged. -/
theorem applyTurnEvent_stepEnded_cleanup (g : Game) :
    g.applyTurnEvent (.stepEnded .cleanup) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-- CR 512.1: `applyTurnEvent (.phaseEnded .ending)` leaves state fields unchanged. -/
theorem applyTurnEvent_phaseEnded_ending (g : Game) :
    g.applyTurnEvent (.phaseEnded .ending) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-- CR 512.1 / 513.2: During `Step.end`, players receive priority (`playersReceivePriority = true`). -/
theorem playersReceivePriority_of_end (g : Game) (h : g.step = .end) :
    g.playersReceivePriority = true := by
  unfold playersReceivePriority
  rw [h]
  rfl

/-- CR 512.1 / 514.3 / 514.3a: During `Step.cleanup`, players receive priority
if and only if `g.cleanupGivesPriority = true`. -/
theorem playersReceivePriority_of_cleanup (g : Game) (h : g.step = .cleanup) :
    g.playersReceivePriority = g.cleanupGivesPriority := by
  unfold playersReceivePriority
  rw [h]
  rfl

/-- CR 512.1 / 505 / 307.1: Sorcery-speed timing (`asSorcery?`) is always `false`
during either step of `Phase.ending`. -/
theorem asSorcery?_of_ending (g : Game) (p : PlayerId) (h : g.step.phase = .ending) :
    g.asSorcery? p = false := by
  unfold asSorcery?
  rcases (Step.phase_eq_ending_iff g.step).mp h with hEnd | hClean
  · rw [hEnd]; simp [Step.isMainPhase]
  · rw [hClean]; simp [Step.isMainPhase]

/-- CR 512.1 / 500.8: `nextStepIsExtraCombat` is unconditionally `false` during
either step of `Phase.ending`. -/
theorem nextStepIsExtraCombat_of_ending (g : Game) (h : g.step.phase = .ending) :
    g.nextStepIsExtraCombat = false := by
  unfold nextStepIsExtraCombat
  rcases (Step.phase_eq_ending_iff g.step).mp h with hEnd | hClean
  · rw [hEnd]; rfl
  · rw [hClean]; rfl

/-! ## Section 3: Core Ending-Phase Field Preservation Across Mana Emptying & Event Recording -/

/-- Projection of the game-state fields governing ending-phase transitions and
trampoline progression. -/
private structure EndingTurnFields where
  step : Step
  result : Option GameResult
  pending : Pending
  cleanupGivesPriority : Bool
  pendingExtraSteps : Array Step
  pendingAfterPhaseStack : Array ExtraAfterPhaseKind
  additionalCombatPhases : Nat
  pendingAfterCurrentMainCombats : Array QueuedMainExtraCombat
  regularCombatPending : Bool
  scheduledPostMainCombats : Array Bool
  pendingExtraMainAfterCombat : Nat
  firstPostcombatMainEnded : Bool
  pendingExtraBeginningPhases : Nat
  inExtraBeginningPhase : Bool
  inUpkeepOnlyBeginningPhase : Bool
  queuedLinkedExile : Array ObjectId
  activePlayer : PlayerId

private def endingTurnFields (g : Game) : EndingTurnFields :=
  { step := g.step
    result := g.result
    pending := g.pending
    cleanupGivesPriority := g.cleanupGivesPriority
    pendingExtraSteps := g.pendingExtraSteps
    pendingAfterPhaseStack := g.pendingAfterPhaseStack
    additionalCombatPhases := g.additionalCombatPhases
    pendingAfterCurrentMainCombats := g.pendingAfterCurrentMainCombats
    regularCombatPending := g.regularCombatPending
    scheduledPostMainCombats := g.scheduledPostMainCombats
    pendingExtraMainAfterCombat := g.pendingExtraMainAfterCombat
    firstPostcombatMainEnded := g.firstPostcombatMainEnded
    pendingExtraBeginningPhases := g.pendingExtraBeginningPhases
    inExtraBeginningPhase := g.inExtraBeginningPhase
    inUpkeepOnlyBeginningPhase := g.inUpkeepOnlyBeginningPhase
    queuedLinkedExile := g.queuedLinkedExile
    activePlayer := g.activePlayer }

private structure EndingFields where
  turn : EndingTurnFields
  tasks : Array TaskFrame
  taskInsertBase : Option Nat

private def endingFields (g : Game) : EndingFields :=
  { turn := endingTurnFields g
    tasks := g.tasks
    taskInsertBase := g.taskInsertBase }

private theorem etf_step {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.step = g₂.step := congrArg EndingTurnFields.step h

private theorem etf_result {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.result = g₂.result := congrArg EndingTurnFields.result h

private theorem etf_over {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.over = g₂.over := by
  unfold Game.over; rw [etf_result h]

private theorem etf_pending {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.pending = g₂.pending := congrArg EndingTurnFields.pending h

private theorem etf_cleanupGivesPriority {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.cleanupGivesPriority = g₂.cleanupGivesPriority := congrArg EndingTurnFields.cleanupGivesPriority h

private theorem etf_pendingExtraSteps {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.pendingExtraSteps = g₂.pendingExtraSteps := congrArg EndingTurnFields.pendingExtraSteps h

private theorem etf_pendingAfterPhaseStack {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.pendingAfterPhaseStack = g₂.pendingAfterPhaseStack := congrArg EndingTurnFields.pendingAfterPhaseStack h

private theorem etf_queuedLinkedExile {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.queuedLinkedExile = g₂.queuedLinkedExile := congrArg EndingTurnFields.queuedLinkedExile h

private theorem etf_activePlayer {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.activePlayer = g₂.activePlayer := congrArg EndingTurnFields.activePlayer h

private theorem etf_nextStepIsExtraCombat {g₁ g₂ : Game} (h : endingTurnFields g₁ = endingTurnFields g₂) :
    g₁.nextStepIsExtraCombat = g₂.nextStepIsExtraCombat := by
  have hstep : g₁.step = g₂.step := congrArg EndingTurnFields.step h
  have hadd : g₁.additionalCombatPhases = g₂.additionalCombatPhases :=
    congrArg EndingTurnFields.additionalCombatPhases h
  have hmain : g₁.pendingExtraMainAfterCombat = g₂.pendingExtraMainAfterCombat :=
    congrArg EndingTurnFields.pendingExtraMainAfterCombat h
  have hcur : g₁.pendingAfterCurrentMainCombats = g₂.pendingAfterCurrentMainCombats :=
    congrArg EndingTurnFields.pendingAfterCurrentMainCombats h
  have hreg : g₁.regularCombatPending = g₂.regularCombatPending :=
    congrArg EndingTurnFields.regularCombatPending h
  have hsched : g₁.scheduledPostMainCombats = g₂.scheduledPostMainCombats :=
    congrArg EndingTurnFields.scheduledPostMainCombats h
  unfold nextStepIsExtraCombat
  rw [hstep, hadd, hmain, hcur, hreg, hsched]

private theorem ef_turn {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    endingTurnFields g₁ = endingTurnFields g₂ := congrArg EndingFields.turn h

private theorem ef_step {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.step = g₂.step := etf_step (ef_turn h)

private theorem ef_over {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.over = g₂.over := etf_over (ef_turn h)

private theorem ef_pending {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.pending = g₂.pending := etf_pending (ef_turn h)

private theorem ef_tasks {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.tasks = g₂.tasks := congrArg EndingFields.tasks h

private theorem ef_taskInsertBase {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.taskInsertBase = g₂.taskInsertBase := congrArg EndingFields.taskInsertBase h

private theorem ef_cleanupGivesPriority {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.cleanupGivesPriority = g₂.cleanupGivesPriority := etf_cleanupGivesPriority (ef_turn h)

private theorem ef_pendingExtraSteps {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.pendingExtraSteps = g₂.pendingExtraSteps := etf_pendingExtraSteps (ef_turn h)

private theorem ef_activePlayer {g₁ g₂ : Game} (h : endingFields g₁ = endingFields g₂) :
    g₁.activePlayer = g₂.activePlayer := etf_activePlayer (ef_turn h)

private theorem pushEvent_endingFields (g : Game) (e : GameEvent) :
    endingFields (g.pushEvent e) = endingFields g := rfl

/-- Every post-processing pass in `Game.applyChange` (`capturedExilePerms?`,
`updatePhasedOutTracking`, and `syncBattlefieldControlChanges`) mutates `Game`
exclusively via `setObjectAt`, so any projection invariant under `setObjectAt`
reduces directly to the inner `applyRulesEvent` / `applyEngineChange`. -/
private theorem applyChange_proj_ep {α : Type} (proj : Game → α)
    (hset : ∀ (g : Game) (i : Nat) (o : GameObject) (hi : i < g.objects.size)
      (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone),
      proj (g.setObjectAt i o hi hid hzone) = proj g)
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
    · exact hset ..
    · rfl
  have hupd : ∀ (ga gb : Game) (ch : GameChange) (ev? : Option Nat),
      proj (updatePhasedOutTracking ga gb ch ev?) = proj gb := by
    intro ga gb ch ev?
    unfold updatePhasedOutTracking
    split
    · split
      · exact hph ..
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
      · rw [hph, hph]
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
          · exact hset ..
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
      · exact hset ..
      · rfl
  have hg2 : proj g2 = proj g1 := (hupd g g1' c evIdx?).trans hg1'
  split
  · exact hg2
  · exact (hsync g2 c preBf evIdx?).trans hg2

private theorem applyChange_engine_endingTurnFields (g : Game) (c : EngineChange) (evIdx? : Option Nat) :
    endingTurnFields (g.applyChange (.engine c) evIdx?) = endingTurnFields (g.applyEngineChange c evIdx?) :=
  applyChange_proj_ep endingTurnFields (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private theorem applyChange_engine_endingFields (g : Game) (c : EngineChange) (evIdx? : Option Nat) :
    endingFields (g.applyChange (.engine c) evIdx?) = endingFields (g.applyEngineChange c evIdx?) :=
  applyChange_proj_ep endingFields (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private theorem applyChange_rules_endingFields (g : Game) (r : RulesEvent) (evIdx? : Option Nat) :
    endingFields (g.applyChange (.rules r) evIdx?) = endingFields (g.applyRulesEvent r evIdx?) :=
  applyChange_proj_ep endingFields (fun _ _ _ _ _ _ => rfl) g (.rules r) evIdx?

private theorem applyChange_engine_players (g : Game) (c : EngineChange) (evIdx? : Option Nat) :
    (g.applyChange (.engine c) evIdx?).players = (g.applyEngineChange c evIdx?).players :=
  applyChange_proj_ep (·.players) (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private def isEndingSafeEngineChange : EngineChange → Bool
  | .logMsg _ | .waitingTriggers _ | .enqueueWaitingTriggers _
  | .logPlayFromExileExpired _ _ | .clearPfeCheck _
  | .setPausedBatchCause _ | .pauseBatch .. | .clearPausedBatch | .popContinuationFrame => true
  | _ => false

private def isEndingSafeRulesEvent : RulesEvent → Bool
  | .player (.manaEmptied ..)
  | .player (.gainedDesignation ..)
  | .permanent (.designation ..)
  | .combat (.removedFromCombat ..)
  | .delayedTrigger (.consumed ..)
  | .triggerQueue (.triggered ..) => true
  | _ => false

private theorem applyEngineChange_endingFields_of_safe (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) (hc : isEndingSafeEngineChange c = true) :
    endingFields (g.applyEngineChange c evIdx?) = endingFields g := by
  cases c <;> simp [isEndingSafeEngineChange] at hc <;>
    simp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange,
      applyQueueLogPfeChange, applyQueueLogChange, applyPfeChange, endingFields, endingTurnFields]
  · cases g.currentBatch <;> rfl
  · split <;> rfl
  · split <;> rfl

private theorem recordEngineInline_endingFields (g : Game) (c : EngineChange)
    (hc : isEndingSafeEngineChange c = true) :
    endingFields (recordEngineInline g c) = endingFields g := by
  unfold recordEngineInline
  dsimp only [GameEvent.change]
  rw [applyChange_engine_endingFields, applyEngineChange_endingFields_of_safe _ c _ hc,
      pushEvent_endingFields]

private theorem logMsg_endingFields (g : Game) (msg : String) :
    endingFields (g.logMsg msg) = endingFields g := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_engine_endingFields, applyEngineChange_endingFields_of_safe _ (.logMsg msg) _ rfl,
      pushEvent_endingFields]

private theorem modifyPlayer_endingFields (g : Game) (p : PlayerId) (f : Player → Player) :
    endingFields (g.modifyPlayer p f) = endingFields g := by
  unfold modifyPlayer
  split <;> rfl

private theorem applyRulesEvent_endingFields_of_safe (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) (hr : isEndingSafeRulesEvent r = true) :
    endingFields (g.applyRulesEvent r evIdx?) = endingFields g := by
  cases r with
  | player pe =>
    cases pe <;> simp [isEndingSafeRulesEvent] at hr
    · unfold applyRulesEvent applyPlayerEvent applyPlayerManaEvent
      dsimp only
      split <;> rfl
    · unfold applyRulesEvent applyPlayerEvent applyPlayerStatusEvent applyPlayerRingMonarchDesignationEvent
      dsimp only
      split <;> rfl
  | permanent pe =>
    cases pe <;> simp [isEndingSafeRulesEvent] at hr
    rename_i obj d val
    unfold applyRulesEvent applyPermanentEvent applyPermanentDesignationEvent
    dsimp only
    split
    · cases d
      · dsimp only
        split
        · cases val
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [↓reduceIte]; exact modifyPlayer_endingFields ..
        · cases val <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
      all_goals rfl
    · split <;> rfl
  | combat ce =>
    cases ce <;> simp [isEndingSafeRulesEvent] at hr
    rename_i obj
    unfold applyRulesEvent applyCombatEvent
    dsimp only
    split <;> rfl
  | delayedTrigger de =>
    cases de <;> simp [isEndingSafeRulesEvent] at hr
    unfold applyRulesEvent applyDelayedTriggerEvent
    dsimp only
    split <;> rfl
  | triggerQueue te =>
    cases te <;> simp [isEndingSafeRulesEvent] at hr
    rfl
  | _ => simp [isEndingSafeRulesEvent] at hr

private theorem recordTriggeredWithOrigin_endingFields (g : Game) (src : EventObject)
    (ctrl : PlayerId) (ab : TriggeredAbility) (origin : BatchId) :
    endingFields (g.recordTriggeredWithOrigin src ctrl ab origin) = endingFields g := by
  unfold recordTriggeredWithOrigin GameEvent.triggered GameEvent.withBatch
  dsimp only [GameEvent.change]
  rw [applyChange_rules_endingFields]
  rfl

private theorem applySingleRulesEventInBatch_endingFields_of_rules (g : Game)
    (batchId : BatchId) (t : Nat) (r : RulesEvent) (rawCause : EventCause)
    (b? : Option BatchId)
    (hnotZS : match r with | .zone _ | .stackObject _ => False | _ => True)
    (hr : ∀ (st : Game) (evIdx? : Option Nat), endingFields (st.applyRulesEvent r evIdx?) = endingFields st) :
    endingFields (g.applySingleRulesEventInBatch batchId (.rules t r rawCause b?)).1 =
      endingFields g := by
  unfold applySingleRulesEventInBatch
  dsimp only
  rcases g.resolveCauseInBatch ((g.currentBatch.map Prod.snd).join) rawCause with
    ⟨cause', bumpId?, nextBatchCause?⟩
  cases r with
  | zone _ | stackObject _ => exact False.elim hnotZS
  | _ =>
    simp only [GameEvent.change]
    cases bumpId?
    · dsimp only
      rw [applyChange_rules_endingFields, hr]
      rfl
    · dsimp only
      have hne : ∀ (x : Game) (n : Nat), endingFields { x with nextEffectId := n } = endingFields x :=
        fun _ _ => rfl
      rw [hne, applyChange_rules_endingFields, hr]
      rfl

private theorem applySingleRulesEventInBatch_endingFields_of_safe (g : Game)
    (batchId : BatchId) (t : Nat) (r : RulesEvent) (rawCause : EventCause)
    (b? : Option BatchId) (hr : isEndingSafeRulesEvent r = true) :
    endingFields (g.applySingleRulesEventInBatch batchId (.rules t r rawCause b?)).1 =
      endingFields g := by
  apply applySingleRulesEventInBatch_endingFields_of_rules
  · cases r <;> first | trivial | (simp [isEndingSafeRulesEvent] at hr)
  · intro st evIdx?; exact applyRulesEvent_endingFields_of_safe st r evIdx? hr

private theorem pushInBatch_endingFields_of_safe (batchId : BatchId) (g : Game) (e : GameEvent)
    (he : match e with
      | .engine _ c _ => isEndingSafeEngineChange c = true
      | .rules _ r _ _ => isEndingSafeRulesEvent r = true) :
    endingFields (pushInBatch batchId g e) = endingFields g := by
  unfold pushInBatch
  cases e with
  | engine t c b? =>
    dsimp only [GameEvent.change]
    rw [applyChange_engine_endingFields, applyEngineChange_endingFields_of_safe _ c _ he]
    rfl
  | rules t r cause b? =>
    dsimp only [GameEvent.withBatch, GameEvent.change]
    rw [applyChange_rules_endingFields, applyRulesEvent_endingFields_of_safe _ r _ he]
    rfl

private theorem array_foldl_endingFields {α : Type} (xs : Array α) (g : Game)
    (f : Game → α → Game)
    (hf : ∀ (st : Game) (x : α), endingFields (f st x) = endingFields st) :
    endingFields (xs.foldl f g) = endingFields g := by
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List α) (st : Game), endingFields (ls.foldl f st) = endingFields st := by
    intro ls
    induction ls with
    | nil => intro st; rfl
    | cons x rest ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih, hf]
  exact h xs.toList g

private theorem closeBatch_endingFields (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (batch : Array GameEvent) :
    endingFields (g.closeBatch pre batchId batch) = endingFields g := by
  unfold closeBatch
  dsimp only
  have h0 : ∀ (st : Game),
      endingFields (st.players.foldl (closeBatchPlayerDesignations batchId) st) = endingFields st := by
    intro st
    apply array_foldl_endingFields
    intro acc pl
    unfold closeBatchPlayerDesignations
    have hstep2 : ∀ (x : Game),
        endingFields (if !x.hasCitysBlessing pl.id && x.controlsAscend pl.id && x.permanentCount pl.id ≥ 10 then
          let g := pushInBatch batchId x (GameEvent.gainedDesignation x.turnNumber pl.id .citysBlessing
            (cause := some (.gameRule .staticAbility)))
          pushInBatch batchId g (GameEvent.engine g.turnNumber (.logMsg s!"{g.playerName pl.id} has the city's blessing"))
        else x) = endingFields x := by
      intro x; split
      · dsimp only
        rw [pushInBatch_endingFields_of_safe batchId _ _ rfl,
            pushInBatch_endingFields_of_safe batchId _ _ rfl]
      · rfl
    rw [hstep2]
    split
    · dsimp only
      rw [pushInBatch_endingFields_of_safe batchId _ _ rfl,
          pushInBatch_endingFields_of_safe batchId _ _ rfl]
    · rfl
  have h1 : ∀ (st : Game),
      endingFields (st.players.foldl (closeBatchRingBearer batchId) st) = endingFields st := by
    intro st
    apply array_foldl_endingFields
    intro acc pl
    unfold closeBatchRingBearer
    cases pl.ringBearerId with
    | none => rfl
    | some rid =>
      dsimp only
      cases acc.findObject? rid with
      | none => exact pushInBatch_endingFields_of_safe batchId acc _ rfl
      | some o =>
        dsimp only
        split
        · rfl
        · exact pushInBatch_endingFields_of_safe batchId acc _ rfl
  have h2 : ∀ (st : Game),
      endingFields (st.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) st) = endingFields st := by
    intro st
    apply array_foldl_endingFields
    intro acc o
    unfold closeBatchNonCreatureCombat
    split
    · exact pushInBatch_endingFields_of_safe batchId acc _ rfl
    · rfl
  have h3 : ∀ (xs : Array (PlayerId × DelayedTriggerKind × EventCause)) (st : Game),
      endingFields (xs.foldl (closeBatchConsumeDelayed batchId) st) = endingFields st := by
    intro xs st
    apply array_foldl_endingFields
    intro acc item
    unfold closeBatchConsumeDelayed
    dsimp only
    split
    · exact pushInBatch_endingFields_of_safe batchId acc _ rfl
    · rfl
  have h4 : ∀ (wts : Array WaitingTrigger) (preW : Array WaitingTrigger)
      (st : Game) (q : Array WaitingTrigger) (coal : Array (ObjectId × TriggeredAbility)),
      endingFields (wts.foldl (closeBatchEnqueueStep batchId preW) (st, q, coal)).1 = endingFields st := by
    intro wts preW st q coal
    rw [← Array.foldl_toList]
    have hloop : ∀ (ls : List WaitingTrigger)
        (acc : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
        endingFields (ls.foldl (closeBatchEnqueueStep batchId preW) acc).1 = endingFields acc.1 := by
      intro ls
      induction ls with
      | nil => intro acc; rfl
      | cons wt rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        rcases acc with ⟨s, q0, c0⟩
        unfold closeBatchEnqueueStep
        dsimp only
        split
        · split
          · rfl
          · exact pushInBatch_endingFields_of_safe batchId s _ rfl
        · exact recordTriggeredWithOrigin_endingFields s _ _ _ batchId
    exact hloop wts.toList (st, q, coal)
  have henq : ∀ (st : Game) (q : Array WaitingTrigger),
      endingFields (st.enqueueWaitingTriggers q) = endingFields st := by
    intro st q
    unfold enqueueWaitingTriggers
    dsimp only
    split
    · rfl
    · exact applyEngineChange_endingFields_of_safe _ (.enqueueWaitingTriggers _) none rfl
  by_cases hbe : batch.isEmpty
  · simp only [hbe, ↓reduceIte]
  · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
    let g2 := g1.players.foldl (closeBatchRingBearer batchId) g1
    let g3 := g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2
    let wts := (matchTriggers pre g3 batch).filter (fun wt => g3.stillInGame wt.controller)
    change endingFields (if wts.isEmpty then g3 else _) = endingFields g
    by_cases hw : wts.isEmpty
    · simp only [hw, ↓reduceIte]
      exact (h2 g2).trans ((h1 g1).trans (h0 g))
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      have htail : ∀ (st : Game) (q : Array WaitingTrigger),
          endingFields (if q.isEmpty then st else st.enqueueWaitingTriggers q) = endingFields st := by
        intro st q; split
        · rfl
        · exact henq st q
      rw [htail, h4, h3]
      exact (h2 g2).trans ((h1 g1).trans (h0 g))

private theorem flushPendingPfeCheck_endingFields (g : Game) (keepStillPlayable : Bool) :
    endingFields (g.flushPendingPfeCheck keepStillPlayable) = endingFields g := by
  unfold flushPendingPfeCheck
  split
  · rfl
  · dsimp only
    have hfold : ∀ (xs : List ObjectId) (acc : Game × Array ObjectId),
        endingFields (xs.foldl (flushPfeStep keepStillPlayable) acc).1 = endingFields acc.1 := by
      intro xs
      induction xs with
      | nil => intro acc; rfl
      | cons oid rest ih =>
        intro acc
        simp only [List.foldl_cons]
        rw [ih]
        rcases acc with ⟨s, cl⟩
        unfold flushPfeStep
        dsimp only
        cases s.findObject? oid with
        | none => rfl
        | some o =>
          dsimp only
          split
          · split
            · exact recordEngineInline_endingFields s _ rfl
            · split <;> rfl
          · rfl
    have hres : endingFields (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).1 =
        endingFields g := by
      rw [← Array.foldl_toList]
      exact hfold g.pendingPfeCheck.toList (g, #[])
    split
    · exact hres
    · rw [recordEngineInline_endingFields _ _ rfl, hres]

private theorem record_manaEmptied_endingFields (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (keptColorless : Bool) (cause : Option EventCause)
    (keptColor? : Option Color) :
    endingFields (g.record (GameEvent.manaEmptied g.turnNumber p units keptColorless cause keptColor?)) =
      endingFields g := by
  unfold record applyEvent GameEvent.manaEmptied
  dsimp only
  cases g.currentBatch with
  | some pair =>
    exact applySingleRulesEventInBatch_endingFields_of_safe g pair.1 g.turnNumber _ _ _ rfl
  | none =>
    dsimp only
    have hfl : ∀ (st : Game),
        endingFields (if st.suppressInteractiveReplay then st
          else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) =
          endingFields st := by
      intro st; split
      · rfl
      · exact flushPendingPfeCheck_endingFields st _
    rw [hfl, closeBatch_endingFields]
    let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
    have hcur : ∀ (x : Game), endingFields { x with currentBatch := none } = endingFields x :=
      fun _ => rfl
    have h1 := applySingleRulesEventInBatch_endingFields_of_safe g0 ⟨g.nextBatchId⟩ g.turnNumber
      (.player (.manaEmptied p units keptColorless keptColor?))
      (cause.getD (.turnBased .emptyManaPools)) none rfl
    exact (hcur _).trans h1

private theorem finishOpenBatchSync_endingFields (g : Game) (batchId : BatchId)
    (startIdx : Nat) (suppressInteractive : Bool) :
    endingFields (g.finishOpenBatchSync batchId startIdx suppressInteractive) = endingFields g := by
  unfold finishOpenBatchSync
  dsimp only
  have h1 : ∀ (st : Game),
      endingFields (if suppressInteractive || st.suppressInteractiveReplay then st
        else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) =
        endingFields st := by
    intro st; split
    · rfl
    · exact flushPendingPfeCheck_endingFields st _
  rw [h1]
  split
  · rfl
  · rw [closeBatch_endingFields]; rfl

private theorem pauseBatchWithSnapshot_endingFields (g : Game) (batchId : BatchId)
    (cause : Option EventCause) (snap : OpenBatchSnapshot) :
    endingFields (g.pauseBatchWithSnapshot batchId cause snap) = endingFields g := by
  unfold pauseBatchWithSnapshot
  cases snap.startIdx? with
  | some sIdx =>
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_endingFields,
        applyEngineChange_endingFields_of_safe _ (.pauseBatch batchId cause (some sIdx) none) _ rfl]
    rfl
  | none =>
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_endingFields,
        applyEngineChange_endingFields_of_safe _ (.pauseBatch batchId cause none (some snap)) _ rfl]
    rfl

private theorem chainTask_endingTurnFields (g : Game) (frame : TaskFrame) :
    endingTurnFields (g.chainTask frame) = endingTurnFields g := by
  unfold chainTask
  split <;> (dsimp only; split <;>
    (unfold change applyEngineEvent; dsimp only [GameEvent.change]
     rw [applyChange_engine_endingTurnFields]
     simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, endingTurnFields]; rfl))

private theorem withBatchCoreReturn_endingTurnFields {α : Type} (g : Game)
    (cause : Option EventCause) (f : Game → Game × α) (suppressInteractive : Bool := false)
    (hf : ∀ st : Game, endingTurnFields (f st).1 = endingTurnFields st) :
    endingTurnFields (g.withBatchCoreReturn cause f suppressInteractive).1 = endingTurnFields g := by
  unfold withBatchCoreReturn
  dsimp only
  cases g.currentBatch with
  | some pair =>
    dsimp only
    have hf1 : endingTurnFields (f { g with
        currentBatch := some (pair.1, pair.2.orElse (fun _ => cause)),
        openBatchSuppressInteractive :=
          suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }).1 =
        endingTurnFields g := by
      rw [hf]; rfl
    generalize f { g with
        currentBatch := some (pair.1, pair.2.orElse (fun _ => cause)),
        openBatchSuppressInteractive :=
          suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } = res at hf1 ⊢
    rcases res with ⟨g1, a⟩
    dsimp only at hf1 ⊢
    cases g1.currentBatch with
    | none => exact hf1
    | some _ =>
      dsimp only
      have hcore : ∀ (st : Game),
          endingTurnFields { st with openBatchSuppressInteractive := g.openBatchSuppressInteractive } =
            endingTurnFields st := fun _ => rfl
      rw [hcore]
      have hset : ∀ (t? : Option EventCause) (rp? : Option (BatchId × Option EventCause)),
          endingTurnFields (match rp? with
            | some (pBid, pCause?) =>
              if pBid == pair.1 && pCause? != t? then
                g1.change (.setPausedBatchCause t?)
              else
                { g1 with currentBatch := some (pair.1, t?) }
            | none =>
              { g1 with currentBatch := some (pair.1, t?) }) = endingTurnFields g1 := by
        intro t? rp?
        cases rp? with
        | none => rfl
        | some rp =>
          rcases rp with ⟨pBid, pCause?⟩
          dsimp only
          split
          · unfold change applyEngineEvent
            dsimp only [GameEvent.change]
            exact ef_turn ((applyChange_engine_endingFields _ _ _).trans
              (applyEngineChange_endingFields_of_safe _ (.setPausedBatchCause t?) _ rfl))
          · rfl
      exact (hset _ _).trans hf1
  | none =>
    dsimp only
    have hf1 : endingTurnFields (f { g with
        currentBatch := some (⟨g.nextBatchId⟩, cause),
        openBatch := g.captureOpenBatchSnapshot,
        openBatchSuppressInteractive :=
          suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }).1 =
        endingTurnFields g := by
      rw [hf]; rfl
    generalize f { g with
        currentBatch := some (⟨g.nextBatchId⟩, cause),
        openBatch := g.captureOpenBatchSnapshot,
        openBatchSuppressInteractive :=
          suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay } = res at hf1 ⊢
    rcases res with ⟨g1, a⟩
    dsimp only at hf1 ⊢
    split
    · unfold chainWork
      rw [chainTask_endingTurnFields, ef_turn (pauseBatchWithSnapshot_endingFields g1 _ _ _)]
      exact hf1
    · rw [ef_turn (finishOpenBatchSync_endingFields g1 _ _ _)]
      exact hf1

private theorem withBatch_endingTurnFields (g : Game) (cause : Option EventCause) (f : Game → Game)
    (hq : g.queuedLinkedExile = #[])
    (hf : ∀ st : Game, endingTurnFields (f st) = endingTurnFields st) :
    endingTurnFields (g.withBatch cause f) = endingTurnFields g := by
  unfold withBatch withBatchReturn
  dsimp only
  have hcore := withBatchCoreReturn_endingTurnFields g cause (fun s => (f s, ())) false (fun s => hf s)
  have hq' : (g.withBatchCoreReturn cause (fun s => (f s, ())) false).1.queuedLinkedExile = #[] :=
    (etf_queuedLinkedExile hcore).trans hq
  simp only [hq', Array.isEmpty_empty, Bool.or_true, ↓reduceIte]
  exact hcore

/-- CR 703.4q: When no living player has mana in their mana pool, `emptyManaPools`
is the identity function. -/
theorem emptyManaPools_eq_self_of_empty (g : Game) (endingCombat : Bool := false)
    (hemp : g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    g.emptyManaPools endingCombat = g := by
  unfold emptyManaPools
  simp [hemp]

private def forInStepVal {β : Type} : ForInStep β → β
  | .yield b => b
  | .done b => b

private theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) :
    (Bind.bind (m := Id) x f) = f x := rfl

private theorem id_pure_eq {α : Type} (x : α) :
    (Pure.pure (f := Id) x) = x := rfl

private theorem forIn_list_id_preserves {α β : Type} (ls : List α) (init : β)
    (body : α → β → Id (ForInStep β)) (P : β → Prop)
    (hinit : P init)
    (hbody : ∀ (x : α) (acc : β), P acc → P (forInStepVal (body x acc))) :
    P (forIn (m := Id) ls init body) := by
  induction ls generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.forIn_cons, Bind.bind, Pure.pure]
    have hx := hbody x init hinit
    cases hb : body x init with
    | yield acc' => rw [hb] at hx; exact ih acc' hx
    | done acc' => rw [hb] at hx; exact hx

private theorem forInStepVal_manaBranch (acc : Game) (pl : Player) (units : Array ManaUnit)
    (convCol? : Option Color) (convCl : Bool) :
    endingTurnFields (forInStepVal (
      if units.isEmpty then ForInStep.yield acc
      else if let some col := convCol? then
        ForInStep.yield ((acc.record (GameEvent.manaEmptied acc.turnNumber pl.id units false
          (cause := some (.turnBased .emptyManaPools)) (keptColor? := some col))).logMsg
          s!"{pl.name}'s unspent mana becomes {col.englishName.toLower}")
      else if convCl then
        ForInStep.yield ((acc.record (GameEvent.manaEmptied acc.turnNumber pl.id units true
          (cause := some (.turnBased .emptyManaPools)))).logMsg
          s!"{pl.name}'s unspent mana becomes colorless")
      else
        ForInStep.yield ((acc.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})").record
          (GameEvent.manaEmptied (acc.logMsg s!"{pl.name} empties mana pool ({pl.manaPool})").turnNumber
            pl.id units false (cause := some (.turnBased .emptyManaPools)))))) = endingTurnFields acc := by
  by_cases hu : units.isEmpty = true
  · simp only [hu, ↓reduceIte, forInStepVal]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases convCol? with
    | some col =>
      dsimp only [forInStepVal]
      exact (ef_turn (logMsg_endingFields _ _)).trans
        (ef_turn (record_manaEmptied_endingFields _ _ _ _ _ _))
    | none =>
      by_cases hcl : convCl = true
      · simp only [hcl, ↓reduceIte, forInStepVal]
        exact (ef_turn (logMsg_endingFields _ _)).trans
          (ef_turn (record_manaEmptied_endingFields _ _ _ _ _ _))
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte, forInStepVal]
        exact (ef_turn (record_manaEmptied_endingFields _ _ _ _ _ _)).trans
          (ef_turn (logMsg_endingFields _ _))

private theorem emptyManaPools_endingTurnFields_aux (g : Game) (endingCombat : Bool)
    (hq : g.queuedLinkedExile = #[]) :
    endingTurnFields (g.emptyManaPools endingCombat) = endingTurnFields g := by
  unfold emptyManaPools
  split
  · rfl
  · apply withBatch_endingTurnFields g _ _ hq
    intro st
    dsimp only [Id.run]
    rw [← Array.forIn_toList]
    apply forIn_list_id_preserves st.players.toList st _
      (fun acc => endingTurnFields acc = endingTurnFields st) rfl
    intro pl acc hacc
    by_cases h1 : (acc.stillInGame pl.id && !pl.manaPool.isEmpty) = true
    · simp only [h1, ↓reduceIte, id_bind_eq, id_pure_eq]
      refine Eq.trans ?_ hacc
      exact forInStepVal_manaBranch acc pl _ _ _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, forInStepVal]
      exact hacc

/-- CR 512.1 / 703.4q: Emptying mana pools (for arbitrary mana pools, whenever
no deferred linked-exile return is queued) preserves `step`, `over`,
`pendingExtraSteps`, `cleanupGivesPriority`, `nextStepIsExtraCombat`, and
`pendingAfterPhaseStack`. -/
theorem emptyManaPools_preserves_endingFields (g : Game) (endingCombat : Bool := false)
    (hq : g.queuedLinkedExile = #[]) :
    (g.emptyManaPools endingCombat).step = g.step ∧
    (g.emptyManaPools endingCombat).over = g.over ∧
    (g.emptyManaPools endingCombat).pendingExtraSteps = g.pendingExtraSteps ∧
    (g.emptyManaPools endingCombat).cleanupGivesPriority = g.cleanupGivesPriority ∧
    (g.emptyManaPools endingCombat).nextStepIsExtraCombat = g.nextStepIsExtraCombat ∧
    (g.emptyManaPools endingCombat).pendingAfterPhaseStack = g.pendingAfterPhaseStack := by
  have h := emptyManaPools_endingTurnFields_aux g endingCombat hq
  exact ⟨etf_step h, etf_over h, etf_pendingExtraSteps h, etf_cleanupGivesPriority h,
         etf_nextStepIsExtraCombat h, etf_pendingAfterPhaseStack h⟩

private theorem applyEngineChange_clearProposalScope_ending_fields (g : Game)
    (evIdx? : Option Nat) :
    (g.applyEngineChange .clearProposalScope evIdx?).step = g.step ∧
    (g.applyEngineChange .clearProposalScope evIdx?).over = g.over ∧
    (g.applyEngineChange .clearProposalScope evIdx?).activePlayer = g.activePlayer ∧
    (g.applyEngineChange .clearProposalScope evIdx?).pendingExtraSteps = g.pendingExtraSteps := by
  unfold applyEngineChange applyProposalOrScopeChange Game.over
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- CR 512.1: `clearProposalScopesFuel` preserves `step`, `over`, `activePlayer`,
and `pendingExtraSteps`. -/
theorem clearProposalScopesFuel_preserves_endingFields (g : Game) (fuel : Nat) :
    (g.clearProposalScopesFuel fuel).step = g.step ∧
    (g.clearProposalScopesFuel fuel).over = g.over ∧
    (g.clearProposalScopesFuel fuel).activePlayer = g.activePlayer ∧
    (g.clearProposalScopesFuel fuel).pendingExtraSteps = g.pendingExtraSteps := by
  induction fuel generalizing g with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ fuel ih =>
    unfold clearProposalScopesFuel
    split
    · have hp : endingFields (g.change .clearProposalScope) =
          endingFields ((g.pushEvent (GameEvent.engine g.turnNumber .clearProposalScope)).applyEngineChange
            .clearProposalScope (some g.events.size)) := by
        unfold change applyEngineEvent
        dsimp only [GameEvent.change]
        exact applyChange_engine_endingFields _ .clearProposalScope (some g.events.size)
      have hclear := applyEngineChange_clearProposalScope_ending_fields
        (g.pushEvent (GameEvent.engine g.turnNumber .clearProposalScope)) (some g.events.size)
      have hc : (g.change .clearProposalScope).step = g.step ∧
          (g.change .clearProposalScope).over = g.over ∧
          (g.change .clearProposalScope).activePlayer = g.activePlayer ∧
          (g.change .clearProposalScope).pendingExtraSteps = g.pendingExtraSteps :=
        ⟨(ef_step hp).trans hclear.1,
         (ef_over hp).trans hclear.2.1,
         (ef_activePlayer hp).trans hclear.2.2.1,
         (ef_pendingExtraSteps hp).trans hclear.2.2.2⟩
      have hrec := ih (g.change .clearProposalScope)
      exact ⟨hrec.1.trans hc.1, hrec.2.1.trans hc.2.1,
             hrec.2.2.1.trans hc.2.2.1, hrec.2.2.2.trans hc.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

/-- CR 512.1: Recording `GameEvent.phaseBegan g.turnNumber .ending` preserves
`step`, `over`, `tasks`, `pending`, and `cleanupGivesPriority`. -/
theorem record_phaseBegan_ending_preserves (g : Game) (cause : Option EventCause := some (.gameRule .stepAdvance)) :
    let g' := g.record (GameEvent.phaseBegan g.turnNumber .ending cause)
    g'.step = g.step ∧ g'.over = g.over ∧ g'.tasks = g.tasks ∧
    g'.pending = g.pending ∧ g'.cleanupGivesPriority = g.cleanupGivesPriority := by
  have h : endingFields (g.record (GameEvent.phaseBegan g.turnNumber .ending cause)) = endingFields g := by
    unfold record applyEvent GameEvent.phaseBegan
    dsimp only
    have hpb : ∀ (st : Game) (bid : BatchId) (c : EventCause) (b? : Option BatchId),
        endingFields (st.applySingleRulesEventInBatch bid (.rules g.turnNumber (.turn (.phaseBegan .ending)) c b?)).1 =
          endingFields st := by
      intro st bid c b?
      apply applySingleRulesEventInBatch_endingFields_of_rules st bid g.turnNumber
        (.turn (.phaseBegan .ending)) c b? trivial
      intro s evIdx?
      unfold applyRulesEvent
      dsimp only
      rw [applyTurnEvent_phaseBegan_ending]
    cases g.currentBatch with
    | some pair => exact hpb g pair.1 _ _
    | none =>
      dsimp only
      have hfl : ∀ (st : Game),
          endingFields (if st.suppressInteractiveReplay then st
            else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) =
            endingFields st := by
        intro st; split
        · rfl
        · exact flushPendingPfeCheck_endingFields st _
      rw [hfl, closeBatch_endingFields]
      let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
      have hcur : ∀ (x : Game), endingFields { x with currentBatch := none } = endingFields x :=
        fun _ => rfl
      exact (hcur _).trans (hpb g0 ⟨g.nextBatchId⟩ _ _)
  exact ⟨ef_step h, ef_over h, ef_tasks h, ef_pending h, ef_cleanupGivesPriority h⟩

private theorem record_stepped_step (g : Game) (st : Step) (ap : PlayerId) :
    (g.record (GameEvent.stepped g.turnNumber st ap)).step = st ∧
    (g.record (GameEvent.stepped g.turnNumber st ap)).over = g.over ∧
    (g.record (GameEvent.stepped g.turnNumber st ap)).tasks = g.tasks := by
  have hsingle : ∀ (s : Game) (bid : BatchId) (c : EventCause) (b? : Option BatchId),
      (s.applySingleRulesEventInBatch bid (.rules g.turnNumber (.turn (.stepBegan st ap)) c b?)).1.step = st ∧
      (s.applySingleRulesEventInBatch bid (.rules g.turnNumber (.turn (.stepBegan st ap)) c b?)).1.over = s.over ∧
      (s.applySingleRulesEventInBatch bid (.rules g.turnNumber (.turn (.stepBegan st ap)) c b?)).1.tasks = s.tasks := by
    intro s bid c b?
    unfold applySingleRulesEventInBatch
    dsimp only
    rcases s.resolveCauseInBatch ((s.currentBatch.map Prod.snd).join) c with
      ⟨cause', bumpId?, nextBatchCause?⟩
    simp only [GameEvent.change]
    let s2 : Game :=
      { s.pushEvent (.rules g.turnNumber (.turn (.stepBegan st ap)) cause' (some bid)) with
        nextBatchId := max s.nextBatchId (bid.raw + 1)
        currentBatch := s.currentBatch.map (fun (b, _) => (b, nextBatchCause?)) }
    have hchg : endingFields (s2.applyChange (.rules (.turn (.stepBegan st ap))) (some s.events.size)) =
        endingFields (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)) :=
      applyChange_rules_endingFields s2 (.turn (.stepBegan st ap)) (some s.events.size)
    have hrul : (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)).step = st ∧
        (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)).over = s.over ∧
        (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)).tasks = s.tasks := by
      unfold applyRulesEvent applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent Game.over
      exact ⟨rfl, rfl, rfl⟩
    cases bumpId?
    · exact ⟨(ef_step hchg).trans hrul.1,
             (ef_over hchg).trans hrul.2.1,
             (ef_tasks hchg).trans hrul.2.2⟩
    · exact ⟨(ef_step hchg).trans hrul.1,
             (ef_over hchg).trans hrul.2.1,
             (ef_tasks hchg).trans hrul.2.2⟩
  unfold record applyEvent GameEvent.stepped
  dsimp only
  cases g.currentBatch with
  | some pair => exact hsingle g pair.1 _ _
  | none =>
    dsimp only
    have hpost : ∀ (x : Game),
        endingFields (if x.suppressInteractiveReplay then x
          else x.flushPendingPfeCheck (keepStillPlayable := x.hasPendingPfeWork)) = endingFields x := by
      intro x; split
      · rfl
      · exact flushPendingPfeCheck_endingFields x _
    have hs := hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
      (.gameRule .stepAdvance) none
    refine ⟨?_, ?_, ?_⟩
    · rw [ef_step (hpost _), ef_step (closeBatch_endingFields _ _ _ _)]
      exact hs.1
    · rw [ef_over (hpost _), ef_over (closeBatch_endingFields _ _ _ _)]
      exact hs.2.1
    · rw [ef_tasks (hpost _), ef_tasks (closeBatch_endingFields _ _ _ _)]
      exact hs.2.2

/-- CR 512.1 / 513: Recording `GameEvent.stepped g.turnNumber .end ap` moves the
game into `Step.end` (`step.phase = .ending`) while preserving `over` and `tasks`. -/
theorem record_stepBegan_end_sets_step_and_phase (g : Game) (ap : PlayerId) :
    let g' := g.record (GameEvent.stepped g.turnNumber .end ap)
    g'.step = .end ∧ g'.step.phase = .ending ∧ g'.over = g.over ∧ g'.tasks = g.tasks := by
  have h := record_stepped_step g .end ap
  exact ⟨h.1, by rw [h.1]; rfl, h.2.1, h.2.2⟩

/-- CR 512.1 / 514: Recording `GameEvent.stepped g.turnNumber .cleanup ap` moves
the game into `Step.cleanup` (`step.phase = .ending`) while preserving `over`
and `tasks`. -/
theorem record_stepBegan_cleanup_sets_step_and_phase (g : Game) (ap : PlayerId) :
    let g' := g.record (GameEvent.stepped g.turnNumber .cleanup ap)
    g'.step = .cleanup ∧ g'.step.phase = .ending ∧ g'.over = g.over ∧ g'.tasks = g.tasks := by
  have h := record_stepped_step g .cleanup ap
  exact ⟨h.1, by rw [h.1]; rfl, h.2.1, h.2.2⟩

/-- CR 512.1: Recording `GameEvent.stepEnded g.turnNumber st` for either ending-phase
step (`st = .end` or `st = .cleanup`) preserves `step`, `over`, `tasks`, and
`cleanupGivesPriority`. -/
theorem record_stepEnded_ending_preserves (g : Game) (st : Step) (hst : st.phase = .ending)
    (cause : Option EventCause := some (.gameRule .stepAdvance)) :
    let g' := g.record (GameEvent.stepEnded g.turnNumber st cause)
    g'.step = g.step ∧ g'.over = g.over ∧ g'.tasks = g.tasks ∧
    g'.cleanupGivesPriority = g.cleanupGivesPriority := by
  have hse : ∀ (x : Game), x.applyTurnEvent (.stepEnded st) = x := by
    intro x
    rcases (Step.phase_eq_ending_iff st).mp hst with rfl | rfl
    · exact applyTurnEvent_stepEnded_end x
    · exact applyTurnEvent_stepEnded_cleanup x
  have h : endingFields (g.record (GameEvent.stepEnded g.turnNumber st cause)) = endingFields g := by
    unfold record applyEvent GameEvent.stepEnded
    dsimp only
    have hs : ∀ (s : Game) (bid : BatchId) (c : EventCause) (b? : Option BatchId),
        endingFields (s.applySingleRulesEventInBatch bid (.rules g.turnNumber (.turn (.stepEnded st)) c b?)).1 =
          endingFields s := by
      intro s bid c b?
      apply applySingleRulesEventInBatch_endingFields_of_rules s bid g.turnNumber
        (.turn (.stepEnded st)) c b? trivial
      intro x evIdx?
      unfold applyRulesEvent
      dsimp only
      rw [hse]
    cases g.currentBatch with
    | some pair => exact hs g pair.1 _ _
    | none =>
      dsimp only
      have hfl : ∀ (x : Game),
          endingFields (if x.suppressInteractiveReplay then x
            else x.flushPendingPfeCheck (keepStillPlayable := x.hasPendingPfeWork)) = endingFields x := by
        intro x; split
        · rfl
        · exact flushPendingPfeCheck_endingFields x _
      rw [hfl, closeBatch_endingFields]
      let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
      have hcur : ∀ (x : Game), endingFields { x with currentBatch := none } = endingFields x :=
        fun _ => rfl
      exact (hcur _).trans (hs g0 ⟨g.nextBatchId⟩ _ _)
  exact ⟨ef_step h, ef_over h, ef_tasks h, ef_cleanupGivesPriority h⟩

/-- CR 512.1: Recording `GameEvent.phaseEnded g.turnNumber .ending` preserves
`step`, `over`, and `tasks`. -/
theorem record_phaseEnded_ending_preserves (g : Game)
    (cause : Option EventCause := some (.gameRule .stepAdvance)) :
    let g' := g.record (GameEvent.phaseEnded g.turnNumber .ending cause)
    g'.step = g.step ∧ g'.over = g.over ∧ g'.tasks = g.tasks := by
  have h : endingFields (g.record (GameEvent.phaseEnded g.turnNumber .ending cause)) = endingFields g := by
    unfold record applyEvent GameEvent.phaseEnded
    dsimp only
    have hs : ∀ (s : Game) (bid : BatchId) (c : EventCause) (b? : Option BatchId),
        endingFields (s.applySingleRulesEventInBatch bid (.rules g.turnNumber (.turn (.phaseEnded .ending)) c b?)).1 =
          endingFields s := by
      intro s bid c b?
      apply applySingleRulesEventInBatch_endingFields_of_rules s bid g.turnNumber
        (.turn (.phaseEnded .ending)) c b? trivial
      intro x evIdx?
      unfold applyRulesEvent
      dsimp only
      rw [applyTurnEvent_phaseEnded_ending]
    cases g.currentBatch with
    | some pair => exact hs g pair.1 _ _
    | none =>
      dsimp only
      have hfl : ∀ (x : Game),
          endingFields (if x.suppressInteractiveReplay then x
            else x.flushPendingPfeCheck (keepStillPlayable := x.hasPendingPfeWork)) = endingFields x := by
        intro x; split
        · rfl
        · exact flushPendingPfeCheck_endingFields x _
      rw [hfl, closeBatch_endingFields]
      let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
      have hcur : ∀ (x : Game), endingFields { x with currentBatch := none } = endingFields x :=
        fun _ => rfl
      exact (hcur _).trans (hs g0 ⟨g.nextBatchId⟩ _ _)
  exact ⟨ef_step h, ef_over h, ef_tasks h⟩

/-! ## Section 4: Turn-Machine Entry into `Phase.ending` (`Step.end`) -/

/-- CR 500.1 / 512.1: Advancing from `.postcombatMain` (when no extra step or
extra combat is pending and `queuedLinkedExile = #[]`) empties mana pools,
records `stepEnded .postcombatMain`, and chains `.advanceAfterStepEnded`
(because `.postcombatMain` and `.end` belong to different phases). -/
theorem stepTurnMachineWith_advanceStep_postcombatMain_to_advanceAfterStepEnded
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .postcombatMain)
    (hextra : g.pendingExtraSteps = #[])
    (hnoCombat : g.nextStepIsExtraCombat = false)
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .postcombatMain
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep .advanceAfterStepEnded)) := by
  have he := emptyManaPools_preserves_endingFields g false hq
  have hstep1 : g.emptyManaPools.step = .postcombatMain := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps = #[] := he.2.2.1.trans hextra
  have hnc1 : g.emptyManaPools.nextStepIsExtraCombat = false := he.2.2.2.2.1.trans hnoCombat
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.postcombatMain_next?]
  simp only [step_beq_eq_decide, hextra1, Array.back?_empty, hnc1]
  rfl

/-- CR 500.1 / 512.1: Completing `.postcombatMain` (`advanceAfterStepEnded`) with
no pending extra steps, extra combats, or extra beginning phases records
`phaseEnded .postcombatMain` and chains `.beginStepCont .end` to enter
`Phase.ending` at its first step (`Step.end`). -/
theorem stepTurnMachineWith_advanceAfterStepEnded_postcombatMain_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .postcombatMain)
    (hextra : g.pendingExtraSteps = #[])
    (hnoCombat : g.nextStepIsExtraCombat = false)
    (hnoBeg : g.pendingExtraBeginningPhases = 0) :
    let g1 := g.recordPhaseEnded .postcombatMain
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .end))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, step_beq_eq_decide, hnoCombat, hnoBeg, Step.postcombatMain_next?, Step.phase]
  simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_or,
    Nat.lt_irrefl, Bool.and_false, ↓reduceIte]

/-- CR 500.8 / 512.1: Completing a postcombat extra combat phase
(`g.step = .endOfCombat`, `firstPostcombatMainEnded = true`,
`pendingExtraMainAfterCombat = 0`, no further queued extra steps/phases/combats)
records `phaseEnded .combat` and chains `.beginStepCont .end`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_postcombatExtraCombat_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .endOfCombat)
    (hextra : g.pendingExtraSteps = #[])
    (hstk : g.pendingAfterPhaseStack = #[])
    (hnoCombat : g.nextStepIsExtraCombat = false)
    (hnoMain : g.pendingExtraMainAfterCombat = 0)
    (hpmEnded : g.firstPostcombatMainEnded = true) :
    let g1 := g.recordPhaseEnded .combat
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .end))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hstk, step_beq_eq_decide, hnoCombat, hnoMain, hpmEnded, Step.phase]
  simp only [reduceCtorEq, decide_false, decide_true, Bool.false_and,
    Bool.true_and, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 500.8 / 512.1: Completing an upkeep-only additional beginning phase after
postcombat main (`g.step = .upkeep`, `inUpkeepOnlyBeginningPhase = true`,
no further queued extra steps/phases, and after `recordPhaseEnded .beginning`
`pendingExtraMainAfterCombat = 0` and `firstPostcombatMainEnded = true`) records
`phaseEnded .beginning` and chains `.beginStepCont .end`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_upkeepOnlyBeginning_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hinUpk : g.inUpkeepOnlyBeginningPhase = true)
    (hextra : g.pendingExtraSteps = #[])
    (hstk : g.pendingAfterPhaseStack = #[])
    (hnoMain : (g.recordPhaseEnded .beginning).pendingExtraMainAfterCombat = 0)
    (hpmEnded : (g.recordPhaseEnded .beginning).firstPostcombatMainEnded = true) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .end))) := by
  have hns1 : ((none : Option ExtraAfterPhaseKind) == some .combat) = false := rfl
  have hns2 : ((none : Option ExtraAfterPhaseKind) == some .upkeepOnlyBeginning) = false := rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinUpk, hstk, step_beq_eq_decide, hns1, hns2, hnoMain, hpmEnded]
  simp only [reduceCtorEq, decide_false, decide_true, Bool.false_or,
    Bool.and_false, beq_self_eq_true, Bool.and_self, ↓reduceIte]

/-- CR 500.8 / 512.1: Completing an additional beginning phase after postcombat
main (`g.step = .draw`, `inExtraBeginningPhase = true`, no extra steps or extra
combats, and `(g.recordPhaseEnded .beginning).pendingExtraBeginningPhases = 0`)
records `phaseEnded .beginning` and chains `.beginStepCont .end`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_extraBeginningDraw_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .draw)
    (hinBeg : g.inExtraBeginningPhase = true)
    (hnoMoreBeg : (g.recordPhaseEnded .beginning).pendingExtraBeginningPhases = 0)
    (hextra : g.pendingExtraSteps = #[])
    (hnoCombat : g.nextStepIsExtraCombat = false) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .end))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinBeg, step_beq_eq_decide, hnoCombat, Step.phase, hnoMoreBeg]
  simp only [reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.false_or,
    Bool.and_self, Nat.lt_irrefl, ↓reduceIte]

/-- CR 500.8 / 500.11 / 512.1: Completing an additional beginning phase whose
draw step is skipped (`inExtraBeginningPhase = true`, `(g0.skipsFirstDraw ||
g0.skipsStepByRule .draw) = true`, and no further `pendingExtraBeginningPhases`
remaining after `recordPhaseEnded .beginning`) records `phaseEnded .beginning`
and chains `.beginStepCont .end`. -/
theorem stepTurnMachineWith_beginStepBody_skippedExtraBeginningDraw_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      (g0.skipsFirstDraw || g0.skipsStepByRule .draw) = true)
    (hinBeg : g.inExtraBeginningPhase = true)
    (hnoMoreBeg :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      let msg :=
        if g0.skipsFirstDraw then
          let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
          s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
        else
          s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
      ((g0.logMsg msg).recordPhaseEnded .beginning).pendingExtraBeginningPhases = 0) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
    let msg :=
      if g0.skipsFirstDraw then
        let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
        s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
      else
        s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
    let g1 := (g0.logMsg msg).recordPhaseEnded .beginning
    g.stepTurnMachineWith drain (.beginStepBody .draw) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .end))) := by
  let hdr := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
  let g0 := g.logMsg hdr
  let msg :=
    if g0.skipsFirstDraw then
      let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
      s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
    else
      s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
  have hin0 : g0.inExtraBeginningPhase = true :=
    (congrArg EndingTurnFields.inExtraBeginningPhase (ef_turn (logMsg_endingFields g hdr))).trans hinBeg
  have hin1 : (g0.logMsg msg).inExtraBeginningPhase = true :=
    (congrArg EndingTurnFields.inExtraBeginningPhase (ef_turn (logMsg_endingFields g0 msg))).trans hin0
  dsimp only [g0, msg, hdr] at hin1
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hskip, hin1, hnoMoreBeg, Nat.lt_irrefl]

/-- CR 512.1: `beginStepCont .end` from any non-`endOfCombat` step directly
chains `.beginStep .end`. -/
theorem stepTurnMachineWith_beginStepCont_end_from_nonCombat
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step ≠ .endOfCombat) :
    g.stepTurnMachineWith drain (.beginStepCont .end) =
      g.chainTask (.driver (.turnStep (.beginStep .end))) := by
  have hne : (g.step == .endOfCombat) = false := beq_false_of_ne hstep
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]

/-- CR 512.1 / 511.3: `beginStepCont .end` from `.endOfCombat` clears combat
state before chaining `.beginStep .end`. -/
theorem stepTurnMachineWith_beginStepCont_end_from_endOfCombat
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .endOfCombat) :
    let g1 := g.clearCombat
    g.stepTurnMachineWith drain (.beginStepCont .end) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStep .end))) := by
  have hne : (Step.end != Step.endOfCombat) = true := rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hstep, step_beq_eq_decide,
    reduceCtorEq, decide_false, decide_true, Bool.true_and, Bool.false_and, hne]

/-- CR 512.1: `beginStep .end` clears proposal scopes and transient state,
records `Phase.ending` beginning (`recordPhaseBegan .ending`, since
`isPhaseStartStep .end = true`), and chains `.beginStepAfterPhaseBegan .end`. -/
theorem stepTurnMachineWith_beginStep_end_records_phaseBegan_ending
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
    let g1 := g0.recordPhaseBegan .ending
    g.stepTurnMachineWith drain (.beginStep .end) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .end))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide, reduceCtorEq,
    decide_false, Bool.false_and, isPhaseStartStep_end, Step.phase]

/-- CR 512.1: Among all twelve turn steps, `isPhaseStartStep step = true ∧
step.phase = .ending` holds if and only if `step = .end`—only entering `Step.end`
records `phaseBegan .ending`. -/
theorem stepTurnMachineWith_beginStep_records_phaseBegan_ending_iff (step : Step) :
    (Game.isPhaseStartStep step = true ∧ step.phase = .ending) ↔ step = .end := by
  cases step <;> decide

/-- CR 512.1 / 513: `beginStepAfterPhaseBegan .end` records `stepBegan .end`
(`recordStepBegan .end`) and chains `.beginStepBody .end`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g1 := g.recordStepBegan .end
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .end) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .end))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide, reduceCtorEq,
    decide_false, Bool.false_and]

/-- CR 512.1 / 513.2: `beginStepBody .end` logs the end-step header and chains
`.receivePriority g.activePlayer`. -/
theorem stepTurnMachineWith_beginStepBody_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let msg := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.end} —"
    g.stepTurnMachineWith drain (.beginStepBody .end) =
      (g.logMsg msg).chainTask (.driver (.receivePriority (g.logMsg msg).activePlayer)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-! ## Section 5: Progression Within `Phase.ending`: `Step.end` → `Step.cleanup` -/

private structure PassFields where
  consecutivePasses : Nat
  players : Array Player
  stack : Array StackEntry

private def passFields (g : Game) : PassFields :=
  { consecutivePasses := g.consecutivePasses, players := g.players, stack := g.stack }

private theorem pf_consecutivePasses {g₁ g₂ : Game} (h : passFields g₁ = passFields g₂) :
    g₁.consecutivePasses = g₂.consecutivePasses := congrArg PassFields.consecutivePasses h

private theorem pf_players {g₁ g₂ : Game} (h : passFields g₁ = passFields g₂) :
    g₁.players = g₂.players := congrArg PassFields.players h

private theorem pf_stack {g₁ g₂ : Game} (h : passFields g₁ = passFields g₂) :
    g₁.stack = g₂.stack := congrArg PassFields.stack h

private theorem applyChange_engine_passFields (g : Game) (c : EngineChange) (evIdx? : Option Nat) :
    passFields (g.applyChange (.engine c) evIdx?) = passFields (g.applyEngineChange c evIdx?) :=
  applyChange_proj_ep passFields (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private theorem logMsg_passFields (g : Game) (msg : String) :
    (g.logMsg msg).consecutivePasses = g.consecutivePasses ∧
    (g.logMsg msg).livingPlayers = g.livingPlayers ∧
    (g.logMsg msg).stack = g.stack := by
  have h : passFields (g.logMsg msg) = passFields g := by
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_passFields]
    rfl
  exact ⟨pf_consecutivePasses h,
         by unfold livingPlayers; rw [pf_players h],
         pf_stack h⟩

private theorem change_consecutivePasses_passFields (g : Game) (n : Nat) :
    (g.change (.consecutivePasses n)).consecutivePasses = n ∧
    (g.change (.consecutivePasses n)).livingPlayers = g.livingPlayers ∧
    (g.change (.consecutivePasses n)).stack = g.stack := by
  have h : passFields (g.change (.consecutivePasses n)) =
      { consecutivePasses := n, players := g.players, stack := g.stack } := by
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_passFields]
    rfl
  exact ⟨congrArg PassFields.consecutivePasses h,
         by unfold livingPlayers; rw [show (g.change (.consecutivePasses n)).players = g.players from
           congrArg PassFields.players h],
         congrArg PassFields.stack h⟩

/-- CR 512.1 / 513.2 / 117.4: When the stack is empty during `Step.end` and the
final living player passes priority, `Game.pass` resets `consecutivePasses` and
executes `advanceStep`. -/
theorem pass_end_all_passed_calls_advanceStep
    (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hstep : g.step = .end)
    (hprio : g.priority = p)
    (hstk : g.stack = #[])
    (hlast : g.consecutivePasses + 1 ≥ g.livingPlayers.size) :
    let g1 := (g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))
    g.pass p = Except.ok (g1.change (.consecutivePasses 0)).advanceStep := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hpr : g.playersReceivePriority = true := playersReceivePriority_of_end g hstep
  have hprne : (g.priority != p) = false := by rw [hprio]; exact bne_self_eq_false p
  have hlog := logMsg_passFields g s!"{g.playerName p} passes priority"
  have hchg1 := change_consecutivePasses_passFields
    (g.logMsg s!"{g.playerName p} passes priority") (g.consecutivePasses + 1)
  have hchg2 := change_consecutivePasses_passFields
    ((g.logMsg s!"{g.playerName p} passes priority").change (.consecutivePasses (g.consecutivePasses + 1))) 0
  unfold Game.pass
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hpr, Bool.not_true, hprne]
  have hge : ((g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))).consecutivePasses ≥
      ((g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))).livingPlayers.size := by
    rw [hchg1.1, hchg1.2.1, hlog.2.1]; exact hlast
  have hstk2 : (((g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))).change (.consecutivePasses 0)).stack = #[] :=
    hchg2.2.2.trans (hchg1.2.2.trans (hlog.2.2.trans hstk))
  simp only [hlog.1, hge, ↓reduceIte, hstk2, Array.isEmpty_empty, Bool.not_true]
  rfl

/-- CR 512.1: Advancing from `Step.end` (with no pending extra steps and
`queuedLinkedExile = #[]`, for arbitrary mana pools) empties mana pools, records
`stepEnded .end`, and chains `.beginStepCont .cleanup` directly—staying inside
`Phase.ending` without calling `.advanceAfterStepEnded` or recording
`phaseEnded .ending`. -/
theorem stepTurnMachineWith_advanceStep_end_chains_cleanup
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .end)
    (hextra : g.pendingExtraSteps = #[])
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .end
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .cleanup))) := by
  have he := emptyManaPools_preserves_endingFields g false hq
  have hstep1 : g.emptyManaPools.step = .end := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps = #[] := he.2.2.1.trans hextra
  have hnc1 : g.emptyManaPools.nextStepIsExtraCombat = false :=
    nextStepIsExtraCombat_of_ending g.emptyManaPools (by rw [hstep1]; rfl)
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.end_next?]
  simp only [hextra1, Array.back?_empty, hnc1]
  rfl

/-- CR 512.1 / 500.9: If an extra step `extraSt` is queued on `pendingExtraSteps`
during `Step.end` and `extraSt.phase = .ending` (so `extraSt` is `.end` or
`.cleanup`), `advanceStep` stays inside `Phase.ending` and chains
`.beginStepCont extraSt` without ending `Phase.ending`. -/
theorem stepTurnMachineWith_advanceStep_end_extraStep_same_phase
    (g : Game) (drain : TrampolineDrain) (extraSt : Step)
    (hover : g.over = false)
    (hstep : g.step = .end)
    (hextra : g.pendingExtraSteps.back? = some extraSt)
    (hsame : extraSt.phase = .ending)
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .end
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont extraSt))) := by
  have he := emptyManaPools_preserves_endingFields g false hq
  have hstep1 : g.emptyManaPools.step = .end := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps.back? = some extraSt := by
    rw [he.2.2.1]; exact hextra
  have hbe : (Phase.ending != Phase.ending) = false := rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.end_next?]
  simp only [step_beq_eq_decide, reduceCtorEq, decide_false, Bool.false_and, ↓reduceIte,
    hextra1, Step.end_phase, hsame, hbe]

/-- CR 512.1 / 500.9: Conversely, if a queued `pendingExtraSteps` entry `extraSt`
during `Step.end` belongs to a different phase (`extraSt.phase ≠ .ending`),
`advanceStep` chains `.advanceAfterStepEnded` so `phaseEnded .ending` is recorded
before entering `extraSt`. -/
theorem stepTurnMachineWith_advanceStep_end_extraStep_other_phase
    (g : Game) (drain : TrampolineDrain) (extraSt : Step)
    (hover : g.over = false)
    (hstep : g.step = .end)
    (hextra : g.pendingExtraSteps.back? = some extraSt)
    (hdiff : extraSt.phase ≠ .ending)
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .end
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep .advanceAfterStepEnded)) := by
  have he := emptyManaPools_preserves_endingFields g false hq
  have hstep1 : g.emptyManaPools.step = .end := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps.back? = some extraSt := by
    rw [he.2.2.1]; exact hextra
  have hbne : (Phase.ending != extraSt.phase) = true := bne_iff_ne.mpr (Ne.symm hdiff)
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.end_next?]
  simp only [step_beq_eq_decide, reduceCtorEq, decide_false, Bool.false_and, ↓reduceIte,
    hextra1, Step.end_phase, hbne]

/-- CR 512.1 / 514: `beginStepCont .cleanup` from any step inside `Phase.ending`
(either `.end` or a repeated CR 514.3a `.cleanup`) directly chains
`.beginStep .cleanup`. -/
theorem stepTurnMachineWith_beginStepCont_cleanup
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step ≠ .endOfCombat) :
    g.stepTurnMachineWith drain (.beginStepCont .cleanup) =
      g.chainTask (.driver (.turnStep (.beginStep .cleanup))) := by
  have hne : (g.step == .endOfCombat) = false := beq_false_of_ne hstep
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]

/-- CR 512.1 / 514: `beginStep .cleanup` clears proposal scopes and transient
state (including resetting `cleanupGivesPriority := false`) WITHOUT recording
`phaseBegan .ending` (since `isPhaseStartStep .cleanup = false` and the game is
already in `Phase.ending`), and chains `.beginStepAfterPhaseBegan .cleanup`. -/
theorem stepTurnMachineWith_beginStep_cleanup_no_phaseBegan
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
    g.stepTurnMachineWith drain (.beginStep .cleanup) =
      if g0.over then g0
      else g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .cleanup))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide, reduceCtorEq,
    decide_false, Bool.false_and, isPhaseStartStep_cleanup]

/-- CR 512.1 / 514: `beginStepAfterPhaseBegan .cleanup` records `stepBegan .cleanup`
(`recordStepBegan .cleanup`) and chains `.beginStepBody .cleanup`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_cleanup
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g1 := g.recordStepBegan .cleanup
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .cleanup) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .cleanup))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide, reduceCtorEq,
    decide_false, Bool.false_and]

/-- CR 512.1 / 514.1: `beginStepBody .cleanup` runs `discardToMaxHandSize` and
chains `.cleanupAfterDiscard`. -/
theorem stepTurnMachineWith_beginStepBody_cleanup
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let msg := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.cleanup} —"
    let g1 := (g.logMsg msg).discardToMaxHandSize
    g.stepTurnMachineWith drain (.beginStepBody .cleanup) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep .cleanupAfterDiscard)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 512.1 / 514.2: `cleanupAfterDiscard` runs `clearEOT` and chains
`.cleanupAfterClearEot`. -/
theorem stepTurnMachineWith_cleanupAfterDiscard
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g1 := g.clearEOT
    g.stepTurnMachineWith drain .cleanupAfterDiscard =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep .cleanupAfterClearEot)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 512.1 / 514.3 / 704.3: `cleanupAfterClearEot` chains
`.sbaFixpoint { forCleanup := true }`. -/
theorem stepTurnMachineWith_cleanupAfterClearEot
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    g.stepTurnMachineWith drain .cleanupAfterClearEot =
      g.chainTask (.sbaFixpoint { forCleanup := true }) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 512.1 / 514.3 / 514.3a: When `stepSbaFixpointWith` finishes a cleanup SBA
fixpoint (`done = true`, `stOut.forCleanup = true`, non-over), it chains
`.driver (.turnStep (.postSbaCleanup stOut.didSba))`. -/
theorem stepSbaFixpointWith_forCleanup_chains_postSbaCleanup
    (g g' : Game) (drain : TrampolineDrain) (st stOut : SbaFixpointState)
    (hcore : g.runSbaFixpointCoreWith drain st = (g', stOut, true))
    (hover : g'.over = false)
    (hfc : stOut.forCleanup = true)
    (hdef : stOut.deferRestore = true) :
    g.stepSbaFixpointWith drain st =
      g'.chainTask (.driver (.turnStep (.postSbaCleanup stOut.didSba))) := by
  unfold stepSbaFixpointWith
  rw [hcore]
  simp only [hover, Bool.false_eq_true, ↓reduceIte, Bool.not_true, hfc, hdef]

/-! ## Section 6: Exiting `Phase.ending`, CR 514.3a Extra Cleanup & CR 725.1d End-the-Turn -/

/-- CR 512.1 / 514.3: When neither SBAs nor waiting triggers occur during cleanup
(`sba = false`, `g.hasWaitingTriggers = false`), `postSbaCleanup false` empties
mana pools, records `stepEnded .cleanup`, and chains `.endTurnAfterCleanupStepEnded`
to close `Phase.ending`. -/
theorem stepTurnMachineWith_postSbaCleanup_clean_ends_cleanup
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hwt : g.hasWaitingTriggers = false) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .cleanup
    g.stepTurnMachineWith drain (.postSbaCleanup false) =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep .endTurnAfterCleanupStepEnded)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, Bool.false_or, hwt]

/-- CR 512.1 / 514.3a: When an SBA fired or triggers await stacking during cleanup
(`sba = true ∨ g.hasWaitingTriggers = true`), `postSbaCleanup` sets
`cleanupGivesPriority := true` and chains `.receivePriority g.activePlayer`—staying
in `Step.cleanup` inside `Phase.ending` without ending the cleanup step or
`Phase.ending`. -/
theorem stepTurnMachineWith_postSbaCleanup_priority_stays_in_cleanup
    (g : Game) (drain : TrampolineDrain) (sba : Bool)
    (hover : g.over = false)
    (hact : sba = true ∨ g.hasWaitingTriggers = true) :
    let g1 := (g.change (.cleanupGivesPriority true)).logMsg
      "Players receive priority during cleanup (CR 514.3a)"
    g.stepTurnMachineWith drain (.postSbaCleanup sba) =
      g1.chainTask (.driver (.receivePriority g1.activePlayer)) ∧
    g1.step = g.step ∧
    g1.cleanupGivesPriority = true := by
  have hor : (sba || g.hasWaitingTriggers) = true := by
    rcases hact with rfl | hwt
    · rfl
    · rw [hwt]; exact Bool.or_true sba
  have hchgEf : endingTurnFields (g.change (.cleanupGivesPriority true)) =
      { endingTurnFields g with cleanupGivesPriority := true } := by
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_endingTurnFields]
    rfl
  have hlog := ef_turn (logMsg_endingFields (g.change (.cleanupGivesPriority true))
    "Players receive priority during cleanup (CR 514.3a)")
  refine ⟨?_, (etf_step hlog).trans (congrArg EndingTurnFields.step hchgEf),
          (etf_cleanupGivesPriority hlog).trans
            (congrArg EndingTurnFields.cleanupGivesPriority hchgEf)⟩
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hor]

/-- CR 512.1 / 514.3: When `g.step = .cleanup` and `g.cleanupGivesPriority = false`,
passing priority is rejected because no player receives priority during a normal
cleanup step. -/
theorem pass_cleanup_no_priority_rejected
    (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hstep : g.step = .cleanup)
    (hnoPrio : g.cleanupGivesPriority = false) :
    (g.pass p).isOk = false := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hpr : g.playersReceivePriority = false :=
    (playersReceivePriority_of_cleanup g hstep).trans hnoPrio
  unfold Game.pass
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hpr, Bool.not_false]
  rfl

/-- CR 512.1 / 514.3a / 117.4: When `g.step = .cleanup`,
`g.cleanupGivesPriority = true`, the stack is empty, and the final living player
passes priority, `Game.pass` calls `advanceStep`. -/
theorem pass_cleanup_priority_all_passed_calls_advanceStep
    (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hstep : g.step = .cleanup)
    (hcgp : g.cleanupGivesPriority = true)
    (hprio : g.priority = p)
    (hstk : g.stack = #[])
    (hlast : g.consecutivePasses + 1 ≥ g.livingPlayers.size) :
    let g1 := (g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))
    g.pass p = Except.ok (g1.change (.consecutivePasses 0)).advanceStep := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hpr : g.playersReceivePriority = true :=
    (playersReceivePriority_of_cleanup g hstep).trans hcgp
  have hprne : (g.priority != p) = false := by rw [hprio]; exact bne_self_eq_false p
  have hlog := logMsg_passFields g s!"{g.playerName p} passes priority"
  have hchg1 := change_consecutivePasses_passFields
    (g.logMsg s!"{g.playerName p} passes priority") (g.consecutivePasses + 1)
  have hchg2 := change_consecutivePasses_passFields
    ((g.logMsg s!"{g.playerName p} passes priority").change (.consecutivePasses (g.consecutivePasses + 1))) 0
  unfold Game.pass
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hpr, Bool.not_true, hprne]
  have hge : ((g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))).consecutivePasses ≥
      ((g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))).livingPlayers.size := by
    rw [hchg1.1, hchg1.2.1, hlog.2.1]; exact hlast
  have hstk2 : (((g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))).change (.consecutivePasses 0)).stack = #[] :=
    hchg2.2.2.trans (hchg1.2.2.trans (hlog.2.2.trans hstk))
  simp only [hlog.1, hge, ↓reduceIte, hstk2, Array.isEmpty_empty, Bool.not_true]
  rfl

/-- CR 512.1 / 514.3a: Advancing from a cleanup step empties mana pools, records
`stepEnded .cleanup`, and either chains another `.beginStepCont .cleanup` STILL
inside `Phase.ending` (when `cleanupGivesPriority = true`) or chains
`.endTurnAfterCleanupStepEnded` (when `cleanupGivesPriority = false`). -/
theorem stepTurnMachineWith_advanceStep_cleanup_extra_cleanup
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .cleanup)
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .cleanup
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else if g2.cleanupGivesPriority then
        g2.chainTask (.driver (.turnStep (.beginStepCont .cleanup)))
      else
        g2.chainTask (.driver (.turnStep .endTurnAfterCleanupStepEnded)) := by
  have he := emptyManaPools_preserves_endingFields g false hq
  have hstep1 : g.emptyManaPools.step = .cleanup := he.1.trans hstep
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.cleanup_next?]

/-- CR 512.1 / 514.3a: Specialization of `stepTurnMachineWith_advanceStep_cleanup_extra_cleanup`
when `g2.cleanupGivesPriority = true` (repeated cleanup within `Phase.ending`). -/
theorem stepTurnMachineWith_advanceStep_cleanup_repeats_when_priority_granted
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .cleanup)
    (hq : g.queuedLinkedExile = #[])
    (hnotOver : (g.emptyManaPools.recordStepEnded .cleanup).over = false)
    (hcgp : (g.emptyManaPools.recordStepEnded .cleanup).cleanupGivesPriority = true) :
    g.stepTurnMachineWith drain .advanceStep =
      (g.emptyManaPools.recordStepEnded .cleanup).chainTask
        (.driver (.turnStep (.beginStepCont .cleanup))) := by
  rw [stepTurnMachineWith_advanceStep_cleanup_extra_cleanup g drain hover hstep hq]
  simp only [hnotOver, Bool.false_eq_true, ↓reduceIte, hcgp]

/-- CR 512.1 / 514.3: Specialization of `stepTurnMachineWith_advanceStep_cleanup_extra_cleanup`
when `g2.cleanupGivesPriority = false` (advancing directly to `.endTurnAfterCleanupStepEnded`). -/
theorem stepTurnMachineWith_advanceStep_cleanup_normal_ends_phase
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .cleanup)
    (hq : g.queuedLinkedExile = #[])
    (hnotOver : (g.emptyManaPools.recordStepEnded .cleanup).over = false)
    (hcgp : (g.emptyManaPools.recordStepEnded .cleanup).cleanupGivesPriority = false) :
    g.stepTurnMachineWith drain .advanceStep =
      (g.emptyManaPools.recordStepEnded .cleanup).chainTask
        (.driver (.turnStep .endTurnAfterCleanupStepEnded)) := by
  rw [stepTurnMachineWith_advanceStep_cleanup_extra_cleanup g drain hover hstep hq]
  simp only [hnotOver, Bool.false_eq_true, ↓reduceIte, hcgp]

/-- CR 512.1 / 500.3: `endTurnAfterCleanupStepEnded` records `phaseEnded .ending`
and (if not over) chains `.startNextTurn true` to leave `Phase.ending` and begin
the next turn. -/
theorem stepTurnMachineWith_endTurnAfterCleanupStepEnded
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g1 := g.recordPhaseEnded .ending
    g.stepTurnMachineWith drain .endTurnAfterCleanupStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.startNextTurn true))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 512.1 / 725.1d: Ending the turn from any non-ending phase (`g.step.phase ≠ .ending`)
via `endTurnContinue ... .afterCombatExpiry` empties mana pools, ends `g.step`
and `g.step.phase`, begins `Phase.ending`, clears transient priority/combat/cleanup
flags, and chains `.beginStepAfterPhaseBegan .cleanup`—skipping the end step
directly to the cleanup step of `Phase.ending`. -/
theorem endTurnContinue_afterCombatExpiry_from_nonEnding
    (g : Game) (actor : PlayerId) (cause : EventCause)
    (hover : g.over = false)
    (hpaused : g.sbaPaused = false)
    (hnonEnd : g.step.phase ≠ .ending) :
    let curStep := g.step
    let curPhase := curStep.phase
    let g1 := g.emptyManaPools (endingCombat := true)
    let g2 := g1.record (GameEvent.stepEnded g1.turnNumber curStep (cause := some cause))
    let g3 := g2.record (GameEvent.phaseEnded g2.turnNumber curPhase (cause := some cause))
    let g4 := g3.record (GameEvent.phaseBegan g2.turnNumber .ending (cause := some cause))
    let g5 := (g4.changes #[.consecutivePasses 0, .blockersQueue #[], .cleanupGivesPriority false]).logMsg
      "The turn ends (CR 725.1)"
    g.endTurnContinue #[] actor cause .afterCombatExpiry =
      g5.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .cleanup))) := by
  have hbne : (g.step.phase != .ending) = true := bne_iff_ne.mpr hnonEnd
  unfold endTurnContinue endTurnAfterCombatExpiry
  simp only [Id.run, Pure.pure, hover, hpaused, Bool.false_eq_true, ↓reduceIte, hbne]

/-- CR 512.1 / 725.1d: Ending the turn while already inside `Phase.ending`
(`g.step.phase = .ending`, e.g., during `Step.end`) via
`endTurnContinue ... .afterCombatExpiry` empties mana pools, ends `g.step`,
stays inside `Phase.ending` WITHOUT ending or re-beginning `Phase.ending`, clears
transient flags, and chains `.beginStepAfterPhaseBegan .cleanup`. -/
theorem endTurnContinue_afterCombatExpiry_from_ending
    (g : Game) (actor : PlayerId) (cause : EventCause)
    (hover : g.over = false)
    (hpaused : g.sbaPaused = false)
    (hinEnd : g.step.phase = .ending) :
    let curStep := g.step
    let g1 := g.emptyManaPools (endingCombat := true)
    let g2 := g1.record (GameEvent.stepEnded g1.turnNumber curStep (cause := some cause))
    let g3 := (g2.changes #[.consecutivePasses 0, .blockersQueue #[], .cleanupGivesPriority false]).logMsg
      "The turn ends (CR 725.1)"
    g.endTurnContinue #[] actor cause .afterCombatExpiry =
      g3.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .cleanup))) := by
  have hbne : (g.step.phase != .ending) = false := by rw [hinEnd]; rfl
  unfold endTurnContinue endTurnAfterCombatExpiry
  simp only [Id.run, Pure.pure, hover, hpaused, Bool.false_eq_true, ↓reduceIte, hbne]

/-! ## Section 7: Single-Step Trampoline Progression & Concrete End-to-End Witnesses -/

private theorem applyChange_engine_hasWaitingTriggers (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) :
    (g.applyChange (.engine c) evIdx?).hasWaitingTriggers =
      (g.applyEngineChange c evIdx?).hasWaitingTriggers :=
  applyChange_proj_ep Game.hasWaitingTriggers (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private theorem popEmptyTopContinuationFrames_endingFields_and_players (g : Game) :
    endingFields g.popEmptyTopContinuationFrames = endingFields g ∧
    g.popEmptyTopContinuationFrames.players = g.players ∧
    g.popEmptyTopContinuationFrames.hasWaitingTriggers = g.hasWaitingTriggers := by
  unfold popEmptyTopContinuationFrames
  suffices ∀ (k fuel : Nat) (st : Game),
      endingFields (popEmptyTopContinuationFramesAux k st fuel) = endingFields st ∧
      (popEmptyTopContinuationFramesAux k st fuel).players = st.players ∧
      (popEmptyTopContinuationFramesAux k st fuel).hasWaitingTriggers = st.hasWaitingTriggers from
    this _ _ g
  intro k fuel
  induction fuel with
  | zero => intro st; exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro st
    unfold popEmptyTopContinuationFramesAux
    split
    · have hchg1 : endingFields (st.change .popContinuationFrame) = endingFields st := by
        unfold change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_engine_endingFields,
            applyEngineChange_endingFields_of_safe _ .popContinuationFrame _ rfl,
            pushEvent_endingFields]
      have hchg2 : (st.change .popContinuationFrame).players = st.players := by
        unfold change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_engine_players]
        rfl
      have hchg3 : (st.change .popContinuationFrame).hasWaitingTriggers = st.hasWaitingTriggers := by
        unfold change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_engine_hasWaitingTriggers]
        rfl
      have hrec := ih (st.change .popContinuationFrame)
      exact ⟨hrec.1.trans hchg1, hrec.2.1.trans hchg2, hrec.2.2.trans hchg3⟩
    · exact ⟨rfl, rfl, rfl⟩

private theorem change_popTask_endingFields (g : Game) :
    (g.change .popTask).tasks = g.tasks.pop ∧
    (g.change .popTask).step = g.step ∧
    (g.change .popTask).over = g.over ∧
    (g.change .popTask).pending = g.pending ∧
    (g.change .popTask).activePlayer = g.activePlayer ∧
    (g.change .popTask).players = g.players ∧
    (g.change .popTask).hasWaitingTriggers = g.hasWaitingTriggers ∧
    (g.change .popTask).cleanupGivesPriority = g.cleanupGivesPriority := by
  have hetf : endingTurnFields (g.change .popTask) = endingTurnFields g := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_endingTurnFields]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, endingTurnFields]
    rfl
  have htasks : (g.change .popTask).tasks = g.tasks.pop := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have h := applyChange_engine_endingFields (g.pushEvent (GameEvent.engine g.turnNumber .popTask)) .popTask (some g.events.size)
    rw [ef_tasks h]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent]
  have hpl : (g.change .popTask).players = g.players := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players]; rfl
  have hwt : (g.change .popTask).hasWaitingTriggers = g.hasWaitingTriggers := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_hasWaitingTriggers]; rfl
  exact ⟨htasks, etf_step hetf, etf_over hetf, etf_pending hetf,
         etf_activePlayer hetf, hpl, hwt, etf_cleanupGivesPriority hetf⟩

private theorem change_pushTask_tasks_and_players (g : Game) (frame : TaskFrame) :
    (g.change (.pushTask frame)).tasks = g.tasks.push frame ∧
    (g.change (.pushTask frame)).players = g.players ∧
    (g.change (.pushTask frame)).step = g.step ∧
    (g.change (.pushTask frame)).cleanupGivesPriority = g.cleanupGivesPriority := by
  have hetf : endingTurnFields (g.change (.pushTask frame)) = endingTurnFields g := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_endingTurnFields]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, endingTurnFields]
    rfl
  have htasks : (g.change (.pushTask frame)).tasks = g.tasks.push frame := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have h := applyChange_engine_endingFields (g.pushEvent (GameEvent.engine g.turnNumber (.pushTask frame))) (.pushTask frame) (some g.events.size)
    rw [ef_tasks h]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent]
  have hpl : (g.change (.pushTask frame)).players = g.players := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players]; rfl
  exact ⟨htasks, hpl, etf_step hetf, etf_cleanupGivesPriority hetf⟩

private theorem chainTask_in_fresh_scope (g : Game) (frame : TaskFrame)
    (hbase : g.taskInsertBase = some g.tasks.size) :
    (g.chainTask frame).tasks = g.tasks.push frame ∧
    (g.chainTask frame).players = g.players ∧
    (g.chainTask frame).step = g.step ∧
    (g.chainTask frame).cleanupGivesPriority = g.cleanupGivesPriority := by
  unfold chainTask
  rw [hbase]
  dsimp only
  simp only [Nat.min_self, Nat.lt_irrefl, ↓reduceIte]
  exact change_pushTask_tasks_and_players g frame

private theorem logMsg_players_ep (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_engine_players]
  rfl

private theorem newlyDeparted_empty_of_same_players_ep {gBefore g2 : Game}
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
      unfold Game.HasPlayer; rw [hidIdx]; exact hi
    have hplEq : gBefore.playerOf (gBefore.players[i]'hi).id hhp = gBefore.players[i]'hi := by
      unfold Game.playerOf; simp only [hidIdx]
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

private theorem withFreshTaskScope_unit_eq_ep {gPop gStep : Game} {f : Game → Game}
    (h : f { gPop with taskInsertBase := some gPop.tasks.size } = gStep) :
    gPop.withFreshTaskScope (fun g => (f g, ())) =
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) }, ()) := by
  unfold withFreshTaskScope
  dsimp only
  rw [h]

private theorem stepTrampolineOnceWith_turnStep_core
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (st : TurnMachineState)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep st)))
    (gStep : Game)
    (hstepEq :
      let gPop := g.popEmptyTopContinuationFrames.change .popTask
      ({ gPop with taskInsertBase := some gPop.tasks.size } : Game).stepTurnMachineWith drain st = gStep)
    (hplEq : gStep.players = g.players) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = gStep.tasks ∧
    res.1.step = gStep.step ∧
    res.1.cleanupGivesPriority = gStep.cleanupGivesPriority := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hrne : (g.afterRandom != .none) = false := by rw [hrand]; rfl
  have hle : ¬(g.tasks.size ≤ g.activeStopDepth) := Nat.not_le.mpr hstop
  have hback : g.tasks.back? = some (.driver (.turnStep st)) := by
    rw [htasks, Array.back?_push]
  unfold stepTrampolineOnceWith
  dsimp only
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hrne, Bool.false_and,
    Bool.false_or, hle, decide_false, hback]
  generalize g.popEmptyTopContinuationFrames.change .popTask = gPop at hstepEq ⊢
  have hTaskEq : ({ gPop with taskInsertBase := some gPop.tasks.size } : Game).stepTaskFrameWith drain
      (.driver (.turnStep st)) = gStep := by
    unfold stepTaskFrameWith; exact hstepEq
  rw [withFreshTaskScope_unit_eq_ep hTaskEq]
  dsimp only
  have hDep :
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players_ep haligned hplEq
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- CR 512.1: One trampoline step popping `.beginStepCont .end` (from a
non-`endOfCombat` step) schedules `.beginStep .end` on top of `baseTasks`. -/
theorem stepTrampolineOnceWith_beginStepCont_end
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstep : g.step ≠ .endOfCombat)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepCont .end)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStep .end))) := by
  have hPopCont := popEmptyTopContinuationFrames_endingFields_and_players g
  have hPopTask := change_popTask_endingFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [ef_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((ef_over hPopCont.1).trans hover)
  have hPopStep : gPop.step ≠ .endOfCombat := by
    rw [show gPop.step = g.step from hPopTask.2.1.trans (ef_step hPopCont.1)]
    exact hstep
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2.1
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStepCont .end) =
      gScoped.chainTask (.driver (.turnStep (.beginStep .end))) :=
    stepTurnMachineWith_beginStepCont_end_from_nonCombat gScoped drain hPopOver hPopStep
  have hch := chainTask_in_fresh_scope gScoped (.driver (.turnStep (.beginStep .end))) rfl
  have hcore := stepTrampolineOnceWith_turnStep_core g drain baseTasks (.beginStepCont .end)
    haligned hover hpend hrand hstop htasks _ hstepEq (hch.2.1.trans hPopPl)
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 512.1 / 513.2: One trampoline step popping `.beginStepBody .end`
schedules `.receivePriority g.activePlayer` on top of `baseTasks`. -/
theorem stepTrampolineOnceWith_beginStepBody_end
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .end)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.receivePriority g.activePlayer)) := by
  have hPopCont := popEmptyTopContinuationFrames_endingFields_and_players g
  have hPopTask := change_popTask_endingFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [ef_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((ef_over hPopCont.1).trans hover)
  have hPopAp : gPop.activePlayer = g.activePlayer :=
    hPopTask.2.2.2.2.1.trans (ef_activePlayer hPopCont.1)
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2.1
  let msg := s!"— Turn {gScoped.turnNumber}, {gScoped.playerName gScoped.activePlayer}: {Step.end} —"
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStepBody .end) =
      (gScoped.logMsg msg).chainTask (.driver (.receivePriority (gScoped.logMsg msg).activePlayer)) :=
    stepTurnMachineWith_beginStepBody_end gScoped drain hPopOver
  have hLogEf := logMsg_endingFields gScoped msg
  have hLogTasks : (gScoped.logMsg msg).tasks = gScoped.tasks := ef_tasks hLogEf
  have hLogBase : (gScoped.logMsg msg).taskInsertBase = some (gScoped.logMsg msg).tasks.size := by
    rw [ef_taskInsertBase hLogEf, hLogTasks]
  have hch := chainTask_in_fresh_scope (gScoped.logMsg msg)
    (.driver (.receivePriority (gScoped.logMsg msg).activePlayer)) hLogBase
  have hLogAp : (gScoped.logMsg msg).activePlayer = g.activePlayer :=
    (ef_activePlayer hLogEf).trans hPopAp
  have hcore := stepTrampolineOnceWith_turnStep_core g drain baseTasks (.beginStepBody .end)
    haligned hover hpend hrand hstop htasks _ hstepEq
    (hch.2.1.trans ((logMsg_players_ep gScoped msg).trans hPopPl))
  refine ⟨hcore.1, ?_⟩
  rw [hcore.2.1, hch.1, hLogTasks, hLogAp]
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 512.1 / 514: One trampoline step popping `.beginStepCont .cleanup` (from
`Step.end` or a repeated cleanup step) schedules `.beginStep .cleanup` on top of
`baseTasks`. -/
theorem stepTrampolineOnceWith_beginStepCont_cleanup
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstep : g.step ≠ .endOfCombat)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepCont .cleanup)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStep .cleanup))) := by
  have hPopCont := popEmptyTopContinuationFrames_endingFields_and_players g
  have hPopTask := change_popTask_endingFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [ef_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((ef_over hPopCont.1).trans hover)
  have hPopStep : gPop.step ≠ .endOfCombat := by
    rw [show gPop.step = g.step from hPopTask.2.1.trans (ef_step hPopCont.1)]
    exact hstep
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2.1
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStepCont .cleanup) =
      gScoped.chainTask (.driver (.turnStep (.beginStep .cleanup))) :=
    stepTurnMachineWith_beginStepCont_cleanup gScoped drain hPopOver hPopStep
  have hch := chainTask_in_fresh_scope gScoped (.driver (.turnStep (.beginStep .cleanup))) rfl
  have hcore := stepTrampolineOnceWith_turnStep_core g drain baseTasks (.beginStepCont .cleanup)
    haligned hover hpend hrand hstop htasks _ hstepEq (hch.2.1.trans hPopPl)
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 512.1 / 514.3: One trampoline step popping `.cleanupAfterClearEot`
schedules `.sbaFixpoint { forCleanup := true }` on top of `baseTasks`. -/
theorem stepTrampolineOnceWith_cleanupAfterClearEot
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep .cleanupAfterClearEot))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.sbaFixpoint { forCleanup := true }) := by
  have hPopCont := popEmptyTopContinuationFrames_endingFields_and_players g
  have hPopTask := change_popTask_endingFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [ef_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((ef_over hPopCont.1).trans hover)
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2.1
  have hstepEq : gScoped.stepTurnMachineWith drain .cleanupAfterClearEot =
      gScoped.chainTask (.sbaFixpoint { forCleanup := true }) :=
    stepTurnMachineWith_cleanupAfterClearEot gScoped drain hPopOver
  have hch := chainTask_in_fresh_scope gScoped (.sbaFixpoint { forCleanup := true }) rfl
  have hcore := stepTrampolineOnceWith_turnStep_core g drain baseTasks .cleanupAfterClearEot
    haligned hover hpend hrand hstop htasks _ hstepEq (hch.2.1.trans hPopPl)
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 512.1 / 514.3a: One trampoline step popping `.postSbaCleanup sba` when an
SBA fired or waiting triggers exist sets `cleanupGivesPriority = true`, stays on
`g.step`, and schedules `.receivePriority g.activePlayer` on top of `baseTasks`. -/
theorem stepTrampolineOnceWith_postSbaCleanup_priority
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame) (sba : Bool)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hact : sba = true ∨ g.hasWaitingTriggers = true)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.postSbaCleanup sba)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.receivePriority g.activePlayer)) ∧
    res.1.step = g.step ∧
    res.1.cleanupGivesPriority = true := by
  have hPopCont := popEmptyTopContinuationFrames_endingFields_and_players g
  have hPopTask := change_popTask_endingFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [ef_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((ef_over hPopCont.1).trans hover)
  have hPopStep : gPop.step = g.step := hPopTask.2.1.trans (ef_step hPopCont.1)
  have hPopAp : gPop.activePlayer = g.activePlayer :=
    hPopTask.2.2.2.2.1.trans (ef_activePlayer hPopCont.1)
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2.1
  have hPopAct : sba = true ∨ gScoped.hasWaitingTriggers = true := by
    rcases hact with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (hPopTask.2.2.2.2.2.2.1.trans (hPopCont.2.2.trans h2))
  have hStep := stepTurnMachineWith_postSbaCleanup_priority_stays_in_cleanup gScoped drain sba hPopOver hPopAct
  let g1 := (gScoped.change (.cleanupGivesPriority true)).logMsg
    "Players receive priority during cleanup (CR 514.3a)"
  have hChgEf :
      g1.tasks = gPop.tasks ∧ g1.taskInsertBase = some gPop.tasks.size ∧
      g1.activePlayer = g.activePlayer ∧ g1.players = g.players := by
    have hlog := logMsg_endingFields (gScoped.change (.cleanupGivesPriority true))
      "Players receive priority during cleanup (CR 514.3a)"
    have hcgEf : endingFields (gScoped.change (.cleanupGivesPriority true)) =
        { endingFields gScoped with turn := { endingTurnFields gScoped with cleanupGivesPriority := true } } := by
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_engine_endingFields]; rfl
    have hcgPl : (gScoped.change (.cleanupGivesPriority true)).players = gPop.players := by
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_engine_players]; rfl
    exact ⟨(ef_tasks hlog).trans (congrArg EndingFields.tasks hcgEf),
           (ef_taskInsertBase hlog).trans (congrArg EndingFields.taskInsertBase hcgEf),
           (ef_activePlayer hlog).trans ((congrArg EndingTurnFields.activePlayer (congrArg EndingFields.turn hcgEf)).trans hPopAp),
           (logMsg_players_ep _ _).trans (hcgPl.trans hPopPl)⟩
  have hBase1 : g1.taskInsertBase = some g1.tasks.size := by
    rw [hChgEf.2.1, hChgEf.1]
  have hch := chainTask_in_fresh_scope g1 (.driver (.receivePriority g1.activePlayer)) hBase1
  have hcore := stepTrampolineOnceWith_turnStep_core g drain baseTasks (.postSbaCleanup sba)
    haligned hover hpend hrand hstop htasks _ hStep.1 (hch.2.1.trans hChgEf.2.2.2)
  refine ⟨hcore.1, ?_, hcore.2.2.1.trans (hch.2.2.1.trans (hStep.2.1.trans hPopStep)),
          hcore.2.2.2.trans (hch.2.2.2.trans hStep.2.2)⟩
  rw [hcore.2.1, hch.1, hChgEf.1, hPopTasks, hChgEf.2.2.1]

/-! ### Concrete Two-Player Non-Vacuity Witnesses (CR 512.1 / 513 / 514 / 725.1d) -/

/-- Minimal clean two-player game positioned at `st` for concrete CR 512.1
ending-phase witnesses. -/
private def endingWitnessGame (st : Step) (cleanupPrio : Bool := false) : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice", life := 20 },
                 { id := ⟨1⟩, name := "Bob", life := 20 }]
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    startingPlayer := ⟨0⟩
    turnNumber := 1
    step := st
    cleanupGivesPriority := cleanupPrio
    regularCombatPending := false }

private theorem endingWitnessGame_aligned (st : Step) (cp : Bool) :
    PlayerSeatsAligned (endingWitnessGame st cp).players := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      have hsz : (endingWitnessGame st cp).players.size = 2 := rfl
      omega

private theorem endingWitnessGame_emptyMana_end :
    (endingWitnessGame .end).emptyManaPools false = endingWitnessGame .end := by
  apply emptyManaPools_eq_self_of_empty
  decide +kernel

private theorem endingWitnessGame_emptyMana_precombatMain :
    (endingWitnessGame .precombatMain).emptyManaPools true = endingWitnessGame .precombatMain := by
  apply emptyManaPools_eq_self_of_empty
  decide +kernel

/-- CR 512.1 Concrete Witness 1 (End → Cleanup): On `endingWitnessGame .end`,
advancing from `Step.end` records `stepEnded .end` and chains
`.beginStepCont .cleanup` directly (staying inside `Phase.ending`); stepping
`.beginStepCont .cleanup` chains `.beginStep .cleanup` without re-beginning
`Phase.ending`; and recording `stepBegan .cleanup` lands in `Step.cleanup`
(`step.phase = .ending`). -/
theorem concrete_ending_phase_end_to_cleanup (drain : TrampolineDrain) :
    let g0 := endingWitnessGame .end
    g0.step.phase = .ending ∧
    g0.stepTurnMachineWith drain .advanceStep =
      (if (g0.recordStepEnded .end).over then g0.recordStepEnded .end
       else (g0.recordStepEnded .end).chainTask (.driver (.turnStep (.beginStepCont .cleanup)))) ∧
    g0.stepTurnMachineWith drain (.beginStepCont .cleanup) =
      g0.chainTask (.driver (.turnStep (.beginStep .cleanup))) ∧
    (g0.record (GameEvent.stepped g0.turnNumber .cleanup g0.activePlayer)).step = .cleanup ∧
    (g0.record (GameEvent.stepped g0.turnNumber .cleanup g0.activePlayer)).step.phase = .ending := by
  dsimp only
  have hadv := stepTurnMachineWith_advanceStep_end_chains_cleanup
    (endingWitnessGame .end) drain rfl rfl rfl rfl
  dsimp only at hadv
  rw [endingWitnessGame_emptyMana_end] at hadv
  have hcont := stepTurnMachineWith_beginStepCont_cleanup
    (endingWitnessGame .end) drain rfl (by decide)
  have hrec := record_stepBegan_cleanup_sets_step_and_phase (endingWitnessGame .end) ⟨0⟩
  exact ⟨rfl, hadv, hcont, hrec.1, hrec.2.1⟩

/-- CR 512.1 / 514.3a Concrete Witness 2 (Repeated Cleanup Stays in `Phase.ending`):
On `endingWitnessGame .cleanup true`, `postSbaCleanup true` keeps the game in
`Step.cleanup` with `cleanupGivesPriority = true` and schedules priority on the
trampoline. -/
theorem concrete_ending_phase_extra_cleanup_stays_in_ending (drain : TrampolineDrain) :
    let g0 := endingWitnessGame .cleanup true
    let gTask := { g0 with tasks := #[.driver (.turnStep (.postSbaCleanup true))] }
    let res := gTask.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = #[.driver (.receivePriority ⟨0⟩)] ∧
    res.1.step = .cleanup ∧
    res.1.step.phase = .ending ∧
    res.1.cleanupGivesPriority = true := by
  dsimp only
  have h := stepTrampolineOnceWith_postSbaCleanup_priority
    { endingWitnessGame .cleanup true with tasks := #[.driver (.turnStep (.postSbaCleanup true))] }
    drain #[] true (endingWitnessGame_aligned .cleanup true)
    rfl rfl rfl (Or.inl rfl) (by decide) rfl
  exact ⟨h.1, h.2.1, h.2.2.1, by rw [h.2.2.1]; rfl, h.2.2.2⟩

/-- CR 512.1 / 725.1d Concrete Witness 3 (End-the-Turn Shortcut into `Phase.ending`
Cleanup): Executing `endTurnContinue #[] ⟨0⟩ (.gameRule .spellCast) .afterCombatExpiry`
from `Step.precombatMain` records `stepEnded .precombatMain`, `phaseEnded .precombatMain`,
and `phaseBegan .ending`, and chains `.beginStepAfterPhaseBegan .cleanup` directly. -/
theorem concrete_endTurn_enters_ending_cleanup :
    let g0 := endingWitnessGame .precombatMain
    let cause := EventCause.gameRule .spellCast
    let g1 := g0.endTurnContinue #[] ⟨0⟩ cause .afterCombatExpiry
    (g1.tasks == #[.driver (.turnStep (.beginStepAfterPhaseBegan .cleanup))]) = true ∧
    g1.events.any (fun ev => match ev.change with
      | .rules (.turn (.phaseBegan .ending)) => true
      | _ => false) = true := by
  dsimp only
  have h := endTurnContinue_afterCombatExpiry_from_nonEnding
    (endingWitnessGame .precombatMain) ⟨0⟩ (.gameRule .spellCast) rfl rfl (by decide)
  dsimp only at h
  rw [h, endingWitnessGame_emptyMana_precombatMain]
  exact ⟨by decide +kernel, by decide +kernel⟩

end Game
end Mtg.Engine
