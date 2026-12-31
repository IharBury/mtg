import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesCoreActions

/-!
# CR 501.1 Beginning Phase Formal Proofs (`Mtg.Engine.Proofs.RulesBeginningPhase`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every clause
and runtime interaction of **CR 501.1** (6 November 2026 Comprehensive Rules):

> **501. Beginning Phase**
> **501.1.** The beginning phase consists of three steps, in this order: untap,
> upkeep, and draw.

The suite is organized into seven sections:

1. **Turn-Structure, Exact Step Membership, Cardinality, Ordering & Phase
   Metadata (`Turn.lean`, `Turns.lean`, CR 501.1 / 500.1 / 502 / 503 / 504)**:
   - `Phase.beginning_englishName`, `Step.untap_englishName`,
     `Step.upkeep_englishName`, `Step.draw_englishName`,
     `Step.draw_phase`, `Step.beginning_steps_phase`,
     `Step.phase_eq_beginning_iff` (exact three-step membership: `untap`,
     `upkeep`, and `draw`, and no other step),
     `Step.beginning_steps_pairwise_ne`,
     `Step.all_filter_beginning` (exact canonical order `[.untap, .upkeep, .draw]`),
     `Step.beginning_step_count` (exact cardinality `3`),
     `Step.upkeep_orderIndex`, `Step.draw_orderIndex`,
     `Step.beginning_step_order` (`untap < upkeep = untap + 1 < draw = upkeep + 1`),
     `Step.beginning_is_first_phase` (first phase of the turn),
     `Step.upkeep_next?`, `Step.draw_next?`,
     `Step.next?_eq_some_untap_false`, `Step.next?_eq_some_upkeep_iff`,
     `Step.next?_eq_some_draw_iff`, `Step.next?_eq_some_precombatMain_iff`,
     `Step.beginning_not_main_not_combat`, `Step.draw_playersReceivePriority`,
     `Game.isPhaseStartStep_untap`, `Game.isPhaseStartStep_upkeep`,
     `Game.isPhaseStartStep_draw`, `Game.isPhaseStartStep_beginning_iff`.

2. **Beginning-Phase Event Reducers, Priority, Sorcery-Speed & Extra-Combat
   Gates (`Layers/ApplyChange.lean`, `Timing.lean`, `Layers/CombatQueries.lean`,
   CR 501.1 / 103.8 / 500.8 / 500.10 / 500.11 / 502.4 / 503.1 / 504.2)**:
   - `Game.applyPhaseBeganEvent_beginning_normal`,
     `Game.applyPhaseBeganEvent_beginning_extra`,
     `Game.applyPhaseBeganEvent_beginning_upkeepOnly`,
     `Game.applyTurnEvent_phaseBegan_beginning_normal`,
     `Game.applyTurnEvent_phaseBegan_beginning_extra`,
     `Game.applyTurnEvent_phaseBegan_beginning_upkeepOnly`,
     `Game.applyTurnEvent_stepBegan_untap`,
     `Game.applyTurnEvent_stepBegan_upkeep`,
     `Game.applyTurnEvent_stepBegan_draw`,
     `Game.applyTurnEvent_stepBegan_in_beginning_iff`,
     `Game.applyTurnEvent_stepEnded_upkeep`,
     `Game.applyTurnEvent_stepEnded_draw`,
     `Game.applyTurnEvent_phaseEnded_beginning_normal`,
     `Game.applyTurnEvent_phaseEnded_beginning_extra_last`,
     `Game.applyTurnEvent_phaseEnded_beginning_extra_more`,
     `Game.applyTurnEvent_phaseEnded_beginning_upkeepOnly`,
     `Game.playersReceivePriority_of_upkeep`,
     `Game.playersReceivePriority_of_draw`,
     `Game.asSorcery?_of_beginning`,
     `Game.nextStepIsExtraCombat_of_beginning` (unconditionally `false` in
     `.untap`, `.upkeep`, and `.draw`).

3. **Core Beginning-Phase Field Preservation Across Mana Emptying, Proposal
   Cleanup & Event Recording (`Leaving/Permanent.lean`, `TriggerMatch/Batch.lean`,
   `Turns.lean`, CR 501.1 / 500.4–500.5 / 703.4q)**:
   - `Game.emptyManaPools_preserves_beginningFields` (arbitrary mana pools
     whenever `g.queuedLinkedExile = #[]`),
     `Game.clearProposalScopesFuel_preserves_beginningFields`,
     `Game.record_phaseBegan_beginning_normal_preserves`,
     `Game.record_stepBegan_untap_sets_step_and_phase`,
     `Game.record_stepBegan_upkeep_sets_step_and_phase`,
     `Game.record_stepBegan_draw_sets_step_and_phase`,
     `Game.record_stepEnded_beginning_preserves`,
     `Game.record_phaseEnded_beginning_normal_preserves`.

4. **Turn-Machine Entry into `Phase.beginning` & Untap → Upkeep Pipeline
   (`Turns.lean`, CR 501.1 / 500.1 / 500.8 / 500.11 / 502.4)**:
   - Every normal and extra-beginning-phase entry route:
     `Game.stepTurnMachineWith_beginTurn_chains_afterStartExpiry`,
     `Game.stepTurnMachineWith_beginTurnAfterStartExpiry_enters_beginning`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_postcombatMain_enters_extraBeginning`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_extraBeginningDraw_chains_nextBeginning`,
     `Game.stepTurnMachineWith_beginStepBody_skippedExtraBeginningDraw_chains_nextBeginning`,
     `Game.stepTurnMachineWith_beginStep_records_phaseBegan_beginning_iff`,
     `Game.stepTurnMachineWith_beginStep_untap_records_phaseBegan_beginning`,
     `Game.stepTurnMachineWith_beginStep_untap_skipped_still_records_phaseBegan_beginning`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_untap_records_stepBegan`,
     `Game.stepTurnMachineWith_beginStepBody_untap_chains_afterPhaseIn`,
     `Game.stepTurnMachineWith_untapStepAfterPhaseIn_chains_recordUntapStepEnded`,
     `Game.stepTurnMachineWith_recordUntapStepEnded_ends_untap_only`,
     `Game.stepTurnMachineWith_beginStepCont_upkeep_from_nonCombat`,
     `Game.stepTurnMachineWith_beginStep_upkeep_no_phaseBegan`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_upkeep_records_stepBegan`,
     `Game.stepTurnMachineWith_beginStepBody_upkeep_grants_priority`.

5. **Progression Within `Phase.beginning`: `Step.upkeep` → `Step.draw`
   (`Turns.lean`, `PriorityActions.lean`, CR 501.1 / 500.9 / 503.1 / 504.1–504.2 /
   103.8 / 500.11)**:
   - `Game.pass_upkeep_all_passed_calls_advanceStep`,
     `Game.stepTurnMachineWith_advanceStep_upkeep_chains_draw` (direct
     intra-phase transition `.upkeep` → `.beginStepCont .draw` with no
     `phaseEnded .beginning`, for arbitrary mana pools),
     `Game.stepTurnMachineWith_advanceStep_upkeep_extraStep_same_phase`,
     `Game.stepTurnMachineWith_advanceStep_upkeep_extraStep_other_phase`,
     `Game.stepTurnMachineWith_beginStepCont_draw_from_nonCombat`,
     `Game.stepTurnMachineWith_beginStep_draw_no_phaseBegan`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_draw_normal`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_draw_skipped`,
     `Game.stepTurnMachineWith_beginStepBody_draw_normal`.

6. **Exiting `Phase.beginning` (Normal → `Phase.precombatMain`, Additional
   Beginning → Next Additional Beginning or `Phase.ending`, & CR 500.8 / 500.10
   Upkeep-Only Beginning → Queued After-Phase, `Phase.postcombatMain`, or
   `Phase.ending`) (`Turns.lean`, `PriorityActions.lean`, CR 501.1 / 500.1 /
   500.8 / 500.10 / 103.8)**:
   - `Game.pass_draw_all_passed_calls_advanceStep`,
     `Game.pass_draw_skipped_rejected`,
     `Game.stepTurnMachineWith_advanceStep_draw_to_advanceAfterStepEnded`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_draw_normal_enters_precombatMain`,
     `Game.stepTurnMachineWith_beginStepBody_draw_skipped_normal_exits_to_precombatMain`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_extraBeginningDraw_last_enters_end`,
     `Game.stepTurnMachineWith_beginStepBody_skippedExtraBeginningDraw_last_enters_end`,
     `Game.stepTurnMachineWith_beginStep_upkeepOnly_records_phaseBegan_beginning`,
     `Game.stepTurnMachineWith_advanceStep_upkeepOnly_to_advanceAfterStepEnded`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_chains_nextUpkeepOnly`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_chains_extraCombat`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_enters_postcombatMain`,
     `Game.stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_enters_end`.

7. **Trampoline Progression & Concrete Two-Player Non-Vacuity Witnesses
   (`Trampoline.lean`, CR 501.1 / 502.4 / 503 / 504 / 103.8)**:
   - Single-step trampoline theorems:
     `Game.stepTrampolineOnceWith_beginTurnAfterStartExpiry_enters_beginning`,
     `Game.stepTrampolineOnceWith_beginStepCont_upkeep`,
     `Game.stepTrampolineOnceWith_beginStep_upkeep_no_phaseBegan`,
     `Game.stepTrampolineOnceWith_beginStepCont_draw`,
     `Game.stepTrampolineOnceWith_beginStep_draw_no_phaseBegan`,
     `Game.stepTrampolineOnceWith_beginStepAfterPhaseBegan_draw_skipped`.
   - Concrete non-vacuous two-player witnesses verifying the full
     `untap → upkeep → draw → precombatMain` lifecycle and CR 103.8a first-turn
     draw skip:
     `Game.concrete_beginning_phase_turnStart_schedules_untap_then_upkeep`,
     `Game.concrete_beginning_phase_untap_to_upkeep`,
     `Game.concrete_beginning_phase_upkeep_to_draw`,
     `Game.concrete_beginning_phase_draw_to_precombatMain`,
     `Game.concrete_beginning_phase_firstTurn_skips_draw_to_precombatMain`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqStepBP : LawfulBEq Step where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqPhaseBP : LawfulBEq Phase where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private local instance instLawfulBEqPlayerIdBP : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private theorem step_beq_eq_decide_bp (a b : Step) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

private theorem phase_beq_eq_decide_bp (a b : Phase) : (a == b) = decide (a = b) := by
  cases a <;> cases b <;> rfl

/-! ## Section 1: Turn-Structure, Exact Step Membership, Cardinality, Ordering & Metadata -/

namespace Phase

/-- CR 501.1: Canonical English name of `Phase.beginning`. -/
theorem beginning_englishName : Phase.beginning.englishName = "beginning phase" := rfl

end Phase

namespace Step

/-- CR 501.1 / 502: Canonical English name of `Step.untap`. -/
theorem untap_englishName : Step.untap.englishName = "untap step" := rfl

/-- CR 501.1 / 503: Canonical English name of `Step.upkeep`. -/
theorem upkeep_englishName : Step.upkeep.englishName = "upkeep step" := rfl

/-- CR 501.1 / 504: Canonical English name of `Step.draw`. -/
theorem draw_englishName : Step.draw.englishName = "draw step" := rfl

/-- CR 501.1: The draw step belongs to the beginning phase. -/
theorem draw_phase : Step.draw.phase = .beginning := rfl

/-- CR 501.1: Untap, upkeep, and draw all belong to `Phase.beginning`. -/
theorem beginning_steps_phase :
    Step.untap.phase = .beginning ∧
    Step.upkeep.phase = .beginning ∧
    Step.draw.phase = .beginning :=
  ⟨rfl, rfl, rfl⟩

/-- CR 501.1: The beginning phase consists of exactly three steps: untap,
upkeep, and draw. No other step belongs to `Phase.beginning`. -/
theorem phase_eq_beginning_iff (s : Step) :
    s.phase = .beginning ↔ s = .untap ∨ s = .upkeep ∨ s = .draw := by
  cases s <;> decide

/-- CR 501.1: The three steps of the beginning phase are pairwise distinct. -/
theorem beginning_steps_pairwise_ne :
    Step.untap ≠ Step.upkeep ∧ Step.untap ≠ Step.draw ∧ Step.upkeep ≠ Step.draw := by
  decide

/-- CR 501.1: Filtering the canonical turn step list `Step.all` to
`Phase.beginning` yields exactly `[.untap, .upkeep, .draw]` in order. -/
theorem all_filter_beginning :
    Step.all.filter (fun s => s.phase == .beginning) = [.untap, .upkeep, .draw] := rfl

/-- CR 501.1: Exactly three steps belong to `Phase.beginning`. -/
theorem beginning_step_count :
    (Step.all.filter (fun s => s.phase == .beginning)).length = 3 := rfl

/-- CR 501.1 / 500.1: `Step.upkeep` has canonical order index `1`. -/
theorem upkeep_orderIndex : Step.upkeep.orderIndex = 1 := rfl

/-- CR 501.1 / 500.1: `Step.draw` has canonical order index `2`. -/
theorem draw_orderIndex : Step.draw.orderIndex = 2 := rfl

/-- CR 501.1: Within the beginning phase, untap immediately precedes upkeep,
which immediately precedes draw. -/
theorem beginning_step_order :
    Step.untap.orderIndex < Step.upkeep.orderIndex ∧
    Step.upkeep.orderIndex = Step.untap.orderIndex + 1 ∧
    Step.upkeep.orderIndex < Step.draw.orderIndex ∧
    Step.draw.orderIndex = Step.upkeep.orderIndex + 1 := by
  decide

/-- CR 501.1 / 500.1: The beginning phase is the first phase of a turn—every
non-beginning step has a strictly larger `orderIndex` than all three steps of
`Phase.beginning`. -/
theorem beginning_is_first_phase (s : Step) (h : s.phase ≠ .beginning) :
    Step.untap.orderIndex < s.orderIndex ∧
    Step.upkeep.orderIndex < s.orderIndex ∧
    Step.draw.orderIndex < s.orderIndex := by
  cases s <;> simp [phase] at h <;> decide

/-- CR 501.1: The step immediately following `Step.upkeep` is `Step.draw`. -/
theorem upkeep_next? : Step.upkeep.next? = some .draw := rfl

/-- CR 501.1 / 500.1: In a normal turn, `Step.draw` transitions to
`Step.precombatMain`. -/
theorem draw_next? : Step.draw.next? = some .precombatMain := rfl

/-- CR 501.1 / 500.1: `Step.untap` is the first step of a turn; no step's
canonical successor `next?` is `Step.untap`. -/
theorem next?_eq_some_untap_false (s : Step) : s.next? ≠ some .untap := by
  cases s <;> decide

/-- CR 501.1: `Step.untap` is the unique step whose canonical successor `next?`
is `Step.upkeep`. -/
theorem next?_eq_some_upkeep_iff (s : Step) :
    s.next? = some .upkeep ↔ s = .untap := by
  cases s <;> decide

/-- CR 501.1: `Step.upkeep` is the unique step whose canonical successor `next?`
is `Step.draw`. -/
theorem next?_eq_some_draw_iff (s : Step) :
    s.next? = some .draw ↔ s = .upkeep := by
  cases s <;> decide

/-- CR 501.1 / 500.1: `Step.draw` is the unique step whose canonical successor
`next?` is `Step.precombatMain`. -/
theorem next?_eq_some_precombatMain_iff (s : Step) :
    s.next? = some .precombatMain ↔ s = .draw := by
  cases s <;> decide

/-- CR 501.1 / 505 / 506: None of the three beginning-phase steps is a main
phase or combat step. -/
theorem beginning_not_main_not_combat :
    Step.untap.isMainPhase = false ∧ Step.upkeep.isMainPhase = false ∧
    Step.draw.isMainPhase = false ∧ Step.untap.isCombatPhase = false ∧
    Step.upkeep.isCombatPhase = false ∧ Step.draw.isCombatPhase = false := by
  decide

/-- CR 501.1 / 504.2: Players normally receive priority during the draw step. -/
theorem draw_playersReceivePriority : Step.draw.playersReceivePriority = true := rfl

end Step

namespace Game

/-- CR 501.1 / 500.1: `Step.untap` is the first step of `Phase.beginning`. -/
theorem isPhaseStartStep_untap : Game.isPhaseStartStep .untap = true := rfl

/-- CR 501.1 / 500.1: `Step.upkeep` is the second step of `Phase.beginning`, not
its phase-start step. -/
theorem isPhaseStartStep_upkeep : Game.isPhaseStartStep .upkeep = false := rfl

/-- CR 501.1 / 500.1: `Step.draw` is the third step of `Phase.beginning`, not
its phase-start step. -/
theorem isPhaseStartStep_draw : Game.isPhaseStartStep .draw = false := rfl

/-- CR 501.1 / 500.1: Among the steps of `Phase.beginning`, `isPhaseStartStep`
holds if and only if the step is `Step.untap`. -/
theorem isPhaseStartStep_beginning_iff (s : Step) (h : s.phase = .beginning) :
    Game.isPhaseStartStep s = true ↔ s = .untap := by
  rcases (Step.phase_eq_beginning_iff s).mp h with rfl | rfl | rfl <;> decide

/-! ## Section 2: Beginning-Phase Event Reducers, Priority, Sorcery-Speed & Extra-Combat Gates -/

/-- CR 501.1: In a normal beginning phase (no upkeep-only extra phase on top of
`pendingAfterPhaseStack` and `pendingExtraBeginningPhases = 0`),
`applyPhaseBeganEvent g .beginning` leaves state fields unchanged. -/
theorem applyPhaseBeganEvent_beginning_normal (g : Game)
    (hnoUpk : g.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning)
    (hnoFull : g.pendingAfterPhaseStack.back? ≠ some .fullBeginning)
    (hnoExtra : g.pendingExtraBeginningPhases = 0) :
    g.applyPhaseBeganEvent .beginning = g := by
  have hupk : (g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning) = false := by
    cases hb : g.pendingAfterPhaseStack.back? with
    | none => rfl
    | some k =>
      cases k with
      | combat => rfl
      | upkeepOnlyBeginning => exact absurd hb hnoUpk
      | fullBeginning => rfl
  have hfull : (g.pendingAfterPhaseStack.back? == some .fullBeginning) = false := by
    cases hb : g.pendingAfterPhaseStack.back? with
    | none => rfl
    | some k =>
      cases k with
      | combat => rfl
      | upkeepOnlyBeginning => rfl
      | fullBeginning => exact absurd hb hnoFull
  unfold applyPhaseBeganEvent
  simp only [hupk, hfull, hnoExtra, beq_self_eq_true, Bool.true_and, Bool.false_eq_true,
    Nat.lt_irrefl, decide_false, Bool.false_and, ↓reduceIte]
  rfl

/-- CR 501.1 / 500.8: Beginning an additional full beginning phase (e.g.,
*Shadow of the Second Sun*) when `pendingExtraBeginningPhases > 0` and
`g.step ≠ .untap ∨ g.inExtraBeginningPhase = true` (with no upkeep-only or
combat-after full-beginning phase on top of `pendingAfterPhaseStack`) decrements
`pendingExtraBeginningPhases` and sets `inExtraBeginningPhase := true`. -/
theorem applyPhaseBeganEvent_beginning_extra (g : Game)
    (hnoUpk : g.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning)
    (hnoFull : g.pendingAfterPhaseStack.back? ≠ some .fullBeginning)
    (hpos : 0 < g.pendingExtraBeginningPhases)
    (hguard : g.step ≠ .untap ∨ g.inExtraBeginningPhase = true) :
    g.applyPhaseBeganEvent .beginning =
      { g with
        pendingExtraBeginningPhases := g.pendingExtraBeginningPhases - 1
        inExtraBeginningPhase := true } := by
  have hupk : (g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning) = false := by
    cases hb : g.pendingAfterPhaseStack.back? with
    | none => rfl
    | some k =>
      cases k with
      | combat => rfl
      | upkeepOnlyBeginning => exact absurd hb hnoUpk
      | fullBeginning => rfl
  have hfull : (g.pendingAfterPhaseStack.back? == some .fullBeginning) = false := by
    cases hb : g.pendingAfterPhaseStack.back? with
    | none => rfl
    | some k =>
      cases k with
      | combat => rfl
      | upkeepOnlyBeginning => rfl
      | fullBeginning => exact absurd hb hnoFull
  have hg : ((g.step != .untap) || g.inExtraBeginningPhase) = true := by
    rcases hguard with hne | hin
    · have hb : (g.step != .untap) = true := by
        simp only [bne, step_beq_eq_decide_bp, Bool.not_eq_true', decide_eq_false_iff_not]
        exact hne
      simp [hb]
    · simp [hin]
  unfold applyPhaseBeganEvent
  simp only [hupk, hfull, hpos, hg, beq_self_eq_true, Bool.true_and, Bool.false_eq_true,
    decide_true, Bool.and_self, ↓reduceIte]

/-- CR 501.1 / 500.8 / 500.10: Beginning an upkeep-only additional beginning
phase pops `.upkeepOnlyBeginning` from `pendingAfterPhaseStack` and sets
`inUpkeepOnlyBeginningPhase := true`. -/
theorem applyPhaseBeganEvent_beginning_upkeepOnly (g : Game)
    (hupk : g.pendingAfterPhaseStack.back? = some .upkeepOnlyBeginning) :
    g.applyPhaseBeganEvent .beginning =
      { g with
        pendingAfterPhaseStack := g.pendingAfterPhaseStack.pop
        inUpkeepOnlyBeginningPhase := true } := by
  have hb : (g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning) = true := by
    rw [hupk]; rfl
  unfold applyPhaseBeganEvent
  simp only [hb, beq_self_eq_true, Bool.and_self, ↓reduceIte]

/-- CR 501.1: `applyTurnEvent` on `.phaseBegan .beginning` in a normal beginning
phase leaves state fields unchanged. -/
theorem applyTurnEvent_phaseBegan_beginning_normal (g : Game)
    (hnoUpk : g.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning)
    (hnoFull : g.pendingAfterPhaseStack.back? ≠ some .fullBeginning)
    (hnoExtra : g.pendingExtraBeginningPhases = 0) :
    g.applyTurnEvent (.phaseBegan .beginning) = g := by
  unfold applyTurnEvent
  exact applyPhaseBeganEvent_beginning_normal g hnoUpk hnoFull hnoExtra

/-- CR 501.1 / 500.8: `applyTurnEvent` on `.phaseBegan .beginning` for an
additional full beginning phase delegates to `applyPhaseBeganEvent`. -/
theorem applyTurnEvent_phaseBegan_beginning_extra (g : Game)
    (hnoUpk : g.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning)
    (hnoFull : g.pendingAfterPhaseStack.back? ≠ some .fullBeginning)
    (hpos : 0 < g.pendingExtraBeginningPhases)
    (hguard : g.step ≠ .untap ∨ g.inExtraBeginningPhase = true) :
    g.applyTurnEvent (.phaseBegan .beginning) =
      { g with
        pendingExtraBeginningPhases := g.pendingExtraBeginningPhases - 1
        inExtraBeginningPhase := true } := by
  unfold applyTurnEvent
  exact applyPhaseBeganEvent_beginning_extra g hnoUpk hnoFull hpos hguard

/-- CR 501.1 / 500.8 / 500.10: `applyTurnEvent` on `.phaseBegan .beginning`
for an upkeep-only additional beginning phase pops `.upkeepOnlyBeginning` and
sets `inUpkeepOnlyBeginningPhase := true`. -/
theorem applyTurnEvent_phaseBegan_beginning_upkeepOnly (g : Game)
    (hupk : g.pendingAfterPhaseStack.back? = some .upkeepOnlyBeginning) :
    g.applyTurnEvent (.phaseBegan .beginning) =
      { g with
        pendingAfterPhaseStack := g.pendingAfterPhaseStack.pop
        inUpkeepOnlyBeginningPhase := true } := by
  unfold applyTurnEvent
  exact applyPhaseBeganEvent_beginning_upkeepOnly g hupk

/-- CR 501.1 / 502: `applyTurnEvent (.stepBegan .untap ap)` sets `step = .untap`
(whose phase is `Phase.beginning`). -/
theorem applyTurnEvent_stepBegan_untap (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .untap ap)).step = .untap ∧
    (g.applyTurnEvent (.stepBegan .untap ap)).step.phase = .beginning := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact ⟨rfl, rfl⟩

/-- CR 501.1 / 503: `applyTurnEvent (.stepBegan .upkeep ap)` sets
`step = .upkeep` (whose phase is `Phase.beginning`). -/
theorem applyTurnEvent_stepBegan_upkeep (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .upkeep ap)).step = .upkeep ∧
    (g.applyTurnEvent (.stepBegan .upkeep ap)).step.phase = .beginning := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact ⟨rfl, rfl⟩

/-- CR 501.1 / 504: `applyTurnEvent (.stepBegan .draw ap)` sets `step = .draw`
(whose phase is `Phase.beginning`). -/
theorem applyTurnEvent_stepBegan_draw (g : Game) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan .draw ap)).step = .draw ∧
    (g.applyTurnEvent (.stepBegan .draw ap)).step.phase = .beginning := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact ⟨rfl, rfl⟩

/-- CR 501.1: Applying `TurnEvent.stepBegan st ap` lands in `Phase.beginning`
if and only if `st` is `.untap`, `.upkeep`, or `.draw`. -/
theorem applyTurnEvent_stepBegan_in_beginning_iff (g : Game) (st : Step) (ap : PlayerId) :
    (g.applyTurnEvent (.stepBegan st ap)).step.phase = .beginning ↔
      st = .untap ∨ st = .upkeep ∨ st = .draw := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  exact Step.phase_eq_beginning_iff st

/-- CR 501.1: `applyTurnEvent (.stepEnded .upkeep)` leaves state fields unchanged. -/
theorem applyTurnEvent_stepEnded_upkeep (g : Game) :
    g.applyTurnEvent (.stepEnded .upkeep) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-- CR 501.1: `applyTurnEvent (.stepEnded .draw)` leaves state fields unchanged. -/
theorem applyTurnEvent_stepEnded_draw (g : Game) :
    g.applyTurnEvent (.stepEnded .draw) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  rfl

/-- CR 501.1: `applyTurnEvent (.phaseEnded .beginning)` leaves state fields
unchanged during a normal beginning phase (`inUpkeepOnlyBeginningPhase = false`,
`inExtraBeginningPhase = false`). -/
theorem applyTurnEvent_phaseEnded_beginning_normal (g : Game)
    (hnoUpk : g.inUpkeepOnlyBeginningPhase = false)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hnoExtra : g.inExtraBeginningPhase = false) :
    g.applyTurnEvent (.phaseEnded .beginning) = g := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  simp only [phase_beq_eq_decide_bp, reduceCtorEq, decide_false, decide_true,
    Bool.false_and, Bool.true_and, hnoUpk, hnoCombatBeg, hnoExtra, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 500.8: Ending the last additional full beginning phase
(`inExtraBeginningPhase = true`, `pendingExtraBeginningPhases = 0`, not
upkeep-only or combat-extra) clears `inExtraBeginningPhase := false`. -/
theorem applyTurnEvent_phaseEnded_beginning_extra_last (g : Game)
    (hnoUpk : g.inUpkeepOnlyBeginningPhase = false)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hinExtra : g.inExtraBeginningPhase = true)
    (hzero : g.pendingExtraBeginningPhases = 0) :
    g.applyTurnEvent (.phaseEnded .beginning) =
      { g with inExtraBeginningPhase := false } := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  simp only [phase_beq_eq_decide_bp, reduceCtorEq, decide_false,
    Bool.false_and, Bool.true_and, hnoUpk, hnoCombatBeg, hinExtra, hzero, beq_self_eq_true,
    Bool.and_self, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 500.8: Ending an additional full beginning phase while more
`pendingExtraBeginningPhases` remain (`> 0`) leaves `inExtraBeginningPhase`
unchanged (`true`) for the next chained beginning phase. -/
theorem applyTurnEvent_phaseEnded_beginning_extra_more (g : Game)
    (hnoUpk : g.inUpkeepOnlyBeginningPhase = false)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hinExtra : g.inExtraBeginningPhase = true)
    (hpos : 0 < g.pendingExtraBeginningPhases) :
    g.applyTurnEvent (.phaseEnded .beginning) = g := by
  have hne : (g.pendingExtraBeginningPhases == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hpos)
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  simp only [phase_beq_eq_decide_bp, reduceCtorEq, decide_false, decide_true,
    Bool.false_and, Bool.true_and, hnoUpk, hnoCombatBeg, hinExtra, hne, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 500.8 / 500.10: Ending an upkeep-only additional beginning phase
clears `inUpkeepOnlyBeginningPhase := false`. -/
theorem applyTurnEvent_phaseEnded_beginning_upkeepOnly (g : Game)
    (hinUpk : g.inUpkeepOnlyBeginningPhase = true) :
    g.applyTurnEvent (.phaseEnded .beginning) =
      { g with inUpkeepOnlyBeginningPhase := false } := by
  unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent
  simp only [phase_beq_eq_decide_bp, reduceCtorEq, decide_false, decide_true,
    Bool.false_and, Bool.true_and, hinUpk, ↓reduceIte]

/-- CR 501.1 / 503.1: During `Step.upkeep`, players always receive priority. -/
theorem playersReceivePriority_of_upkeep (g : Game) (h : g.step = .upkeep) :
    g.playersReceivePriority = true := by
  unfold playersReceivePriority
  rw [h]
  rfl

/-- CR 501.1 / 504.2 / 103.8 / 500.11: During `Step.draw`, players receive
priority if and only if the draw step is not skipped (`!(g.skipsFirstDraw ||
g.skipsStepByRule .draw)`). -/
theorem playersReceivePriority_of_draw (g : Game) (h : g.step = .draw) :
    g.playersReceivePriority = !(g.skipsFirstDraw || g.skipsStepByRule .draw) := by
  unfold playersReceivePriority
  rw [h]
  cases hsk : (g.skipsFirstDraw || g.skipsStepByRule .draw) <;> rfl

/-- CR 501.1 / 505 / 307.1: Sorcery-speed timing (`asSorcery?`) is always
`false` during all three steps of `Phase.beginning`. -/
theorem asSorcery?_of_beginning (g : Game) (p : PlayerId) (h : g.step.phase = .beginning) :
    g.asSorcery? p = false := by
  unfold asSorcery?
  rcases (Step.phase_eq_beginning_iff g.step).mp h with hU | hUp | hD
  · rw [hU]; simp [Step.isMainPhase]
  · rw [hUp]; simp [Step.isMainPhase]
  · rw [hD]; simp [Step.isMainPhase]

/-- CR 501.1 / 500.8: `nextStepIsExtraCombat` is unconditionally `false` during
all three steps of `Phase.beginning`. -/
theorem nextStepIsExtraCombat_of_beginning (g : Game) (h : g.step.phase = .beginning) :
    g.nextStepIsExtraCombat = false := by
  unfold nextStepIsExtraCombat
  rcases (Step.phase_eq_beginning_iff g.step).mp h with hU | hUp | hD
  · rw [hU]; rfl
  · rw [hUp]; rfl
  · rw [hD]; rfl

/-! ## Section 3: Core Beginning-Phase Field Preservation Across Mana Emptying & Event Recording -/

/-- Projection of the game-state fields governing beginning-phase transitions
and trampoline progression. -/
private structure BeginningTurnFields where
  step : Step
  result : Option GameResult
  pending : Pending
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
  inCombatExtraBeginningPhase : Bool
  queuedLinkedExile : Array ObjectId
  activePlayer : PlayerId

private def beginningTurnFields (g : Game) : BeginningTurnFields :=
  { step := g.step
    result := g.result
    pending := g.pending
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
    inCombatExtraBeginningPhase := g.inCombatExtraBeginningPhase
    queuedLinkedExile := g.queuedLinkedExile
    activePlayer := g.activePlayer }

private structure BeginningFields where
  turn : BeginningTurnFields
  tasks : Array TaskFrame
  taskInsertBase : Option Nat

private def beginningFields (g : Game) : BeginningFields :=
  { turn := beginningTurnFields g
    tasks := g.tasks
    taskInsertBase := g.taskInsertBase }

private theorem btf_step {g₁ g₂ : Game} (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.step = g₂.step := congrArg BeginningTurnFields.step h

private theorem btf_result {g₁ g₂ : Game} (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.result = g₂.result := congrArg BeginningTurnFields.result h

private theorem btf_over {g₁ g₂ : Game} (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.over = g₂.over := by
  unfold Game.over; rw [btf_result h]

private theorem btf_pending {g₁ g₂ : Game} (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.pending = g₂.pending := congrArg BeginningTurnFields.pending h

private theorem btf_pendingExtraSteps {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.pendingExtraSteps = g₂.pendingExtraSteps :=
  congrArg BeginningTurnFields.pendingExtraSteps h

private theorem btf_pendingAfterPhaseStack {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.pendingAfterPhaseStack = g₂.pendingAfterPhaseStack :=
  congrArg BeginningTurnFields.pendingAfterPhaseStack h

private theorem btf_pendingExtraBeginningPhases {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.pendingExtraBeginningPhases = g₂.pendingExtraBeginningPhases :=
  congrArg BeginningTurnFields.pendingExtraBeginningPhases h

private theorem btf_inExtraBeginningPhase {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.inExtraBeginningPhase = g₂.inExtraBeginningPhase :=
  congrArg BeginningTurnFields.inExtraBeginningPhase h

private theorem btf_inUpkeepOnlyBeginningPhase {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.inUpkeepOnlyBeginningPhase = g₂.inUpkeepOnlyBeginningPhase :=
  congrArg BeginningTurnFields.inUpkeepOnlyBeginningPhase h

private theorem btf_queuedLinkedExile {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.queuedLinkedExile = g₂.queuedLinkedExile :=
  congrArg BeginningTurnFields.queuedLinkedExile h

private theorem btf_activePlayer {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.activePlayer = g₂.activePlayer :=
  congrArg BeginningTurnFields.activePlayer h

private theorem btf_nextStepIsExtraCombat {g₁ g₂ : Game}
    (h : beginningTurnFields g₁ = beginningTurnFields g₂) :
    g₁.nextStepIsExtraCombat = g₂.nextStepIsExtraCombat := by
  have hstep : g₁.step = g₂.step := congrArg BeginningTurnFields.step h
  have hadd : g₁.additionalCombatPhases = g₂.additionalCombatPhases :=
    congrArg BeginningTurnFields.additionalCombatPhases h
  have hmain : g₁.pendingExtraMainAfterCombat = g₂.pendingExtraMainAfterCombat :=
    congrArg BeginningTurnFields.pendingExtraMainAfterCombat h
  have hcur : g₁.pendingAfterCurrentMainCombats = g₂.pendingAfterCurrentMainCombats :=
    congrArg BeginningTurnFields.pendingAfterCurrentMainCombats h
  have hreg : g₁.regularCombatPending = g₂.regularCombatPending :=
    congrArg BeginningTurnFields.regularCombatPending h
  have hsched : g₁.scheduledPostMainCombats = g₂.scheduledPostMainCombats :=
    congrArg BeginningTurnFields.scheduledPostMainCombats h
  unfold nextStepIsExtraCombat
  rw [hstep, hadd, hmain, hcur, hreg, hsched]

private theorem bf_turn {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    beginningTurnFields g₁ = beginningTurnFields g₂ := congrArg BeginningFields.turn h

private theorem bf_step {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    g₁.step = g₂.step := btf_step (bf_turn h)

private theorem bf_over {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    g₁.over = g₂.over := btf_over (bf_turn h)

private theorem bf_pending {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    g₁.pending = g₂.pending := btf_pending (bf_turn h)

private theorem bf_tasks {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    g₁.tasks = g₂.tasks := congrArg BeginningFields.tasks h

private theorem bf_taskInsertBase {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    g₁.taskInsertBase = g₂.taskInsertBase := congrArg BeginningFields.taskInsertBase h

private theorem bf_pendingExtraSteps {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    g₁.pendingExtraSteps = g₂.pendingExtraSteps := btf_pendingExtraSteps (bf_turn h)

private theorem bf_pendingAfterPhaseStack {g₁ g₂ : Game}
    (h : beginningFields g₁ = beginningFields g₂) :
    g₁.pendingAfterPhaseStack = g₂.pendingAfterPhaseStack :=
  btf_pendingAfterPhaseStack (bf_turn h)

private theorem bf_pendingExtraBeginningPhases {g₁ g₂ : Game}
    (h : beginningFields g₁ = beginningFields g₂) :
    g₁.pendingExtraBeginningPhases = g₂.pendingExtraBeginningPhases :=
  btf_pendingExtraBeginningPhases (bf_turn h)

private theorem bf_inExtraBeginningPhase {g₁ g₂ : Game}
    (h : beginningFields g₁ = beginningFields g₂) :
    g₁.inExtraBeginningPhase = g₂.inExtraBeginningPhase :=
  btf_inExtraBeginningPhase (bf_turn h)

private theorem bf_inUpkeepOnlyBeginningPhase {g₁ g₂ : Game}
    (h : beginningFields g₁ = beginningFields g₂) :
    g₁.inUpkeepOnlyBeginningPhase = g₂.inUpkeepOnlyBeginningPhase :=
  btf_inUpkeepOnlyBeginningPhase (bf_turn h)

private theorem bf_inCombatExtraBeginningPhase {g₁ g₂ : Game}
    (h : beginningFields g₁ = beginningFields g₂) :
    g₁.inCombatExtraBeginningPhase = g₂.inCombatExtraBeginningPhase :=
  congrArg BeginningTurnFields.inCombatExtraBeginningPhase (bf_turn h)

private theorem bf_activePlayer {g₁ g₂ : Game} (h : beginningFields g₁ = beginningFields g₂) :
    g₁.activePlayer = g₂.activePlayer := btf_activePlayer (bf_turn h)

private theorem pushEvent_beginningFields (g : Game) (e : GameEvent) :
    beginningFields (g.pushEvent e) = beginningFields g := rfl

/-- Every post-processing pass in `Game.applyChange` (`capturedExilePerms?`,
`updatePhasedOutTracking`, and `syncBattlefieldControlChanges`) mutates `Game`
exclusively via `setObjectAt`, so any projection invariant under `setObjectAt`
reduces directly to the inner `applyRulesEvent` / `applyEngineChange`. -/
private theorem applyChange_proj_bp {α : Type} (proj : Game → α)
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

private theorem applyChange_engine_beginningTurnFields (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) :
    beginningTurnFields (g.applyChange (.engine c) evIdx?) =
      beginningTurnFields (g.applyEngineChange c evIdx?) :=
  applyChange_proj_bp beginningTurnFields (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private theorem applyChange_engine_beginningFields (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) :
    beginningFields (g.applyChange (.engine c) evIdx?) =
      beginningFields (g.applyEngineChange c evIdx?) :=
  applyChange_proj_bp beginningFields (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private theorem applyChange_rules_beginningFields (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) :
    beginningFields (g.applyChange (.rules r) evIdx?) =
      beginningFields (g.applyRulesEvent r evIdx?) :=
  applyChange_proj_bp beginningFields (fun _ _ _ _ _ _ => rfl) g (.rules r) evIdx?

private theorem applyChange_engine_players_bp (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) :
    (g.applyChange (.engine c) evIdx?).players = (g.applyEngineChange c evIdx?).players :=
  applyChange_proj_bp (·.players) (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private def isBeginningSafeEngineChange : EngineChange → Bool
  | .logMsg _ | .waitingTriggers _ | .enqueueWaitingTriggers _
  | .logPlayFromExileExpired _ _ | .clearPfeCheck _
  | .setPausedBatchCause _ | .pauseBatch .. | .clearPausedBatch | .popContinuationFrame => true
  | _ => false

private def isBeginningSafeRulesEvent : RulesEvent → Bool
  | .player (.manaEmptied ..)
  | .player (.gainedDesignation ..)
  | .permanent (.designation ..)
  | .combat (.removedFromCombat ..)
  | .delayedTrigger (.consumed ..)
  | .triggerQueue (.triggered ..) => true
  | _ => false

private theorem applyEngineChange_beginningFields_of_safe (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) (hc : isBeginningSafeEngineChange c = true) :
    beginningFields (g.applyEngineChange c evIdx?) = beginningFields g := by
  cases c <;> simp [isBeginningSafeEngineChange] at hc <;>
    simp only [applyEngineChange, applyTaskOrBatchChange, applyBatchOrContChange,
      applyQueueLogPfeChange, applyQueueLogChange, applyPfeChange, beginningFields,
      beginningTurnFields]
  · cases g.currentBatch <;> rfl
  · split <;> rfl
  · split <;> rfl

private theorem recordEngineInline_beginningFields (g : Game) (c : EngineChange)
    (hc : isBeginningSafeEngineChange c = true) :
    beginningFields (recordEngineInline g c) = beginningFields g := by
  unfold recordEngineInline
  dsimp only [GameEvent.change]
  rw [applyChange_engine_beginningFields, applyEngineChange_beginningFields_of_safe _ c _ hc,
      pushEvent_beginningFields]

private theorem logMsg_beginningFields (g : Game) (msg : String) :
    beginningFields (g.logMsg msg) = beginningFields g := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_engine_beginningFields,
      applyEngineChange_beginningFields_of_safe _ (.logMsg msg) _ rfl,
      pushEvent_beginningFields]

private theorem modifyPlayer_beginningFields (g : Game) (p : PlayerId) (f : Player → Player) :
    beginningFields (g.modifyPlayer p f) = beginningFields g := by
  unfold modifyPlayer
  split <;> rfl

private theorem applyRulesEvent_beginningFields_of_safe (g : Game) (r : RulesEvent)
    (evIdx? : Option Nat) (hr : isBeginningSafeRulesEvent r = true) :
    beginningFields (g.applyRulesEvent r evIdx?) = beginningFields g := by
  cases r with
  | player pe =>
    cases pe <;> simp [isBeginningSafeRulesEvent] at hr
    · unfold applyRulesEvent applyPlayerEvent applyPlayerManaEvent
      dsimp only
      split <;> rfl
    · unfold applyRulesEvent applyPlayerEvent applyPlayerStatusEvent
        applyPlayerRingMonarchDesignationEvent
      dsimp only
      split <;> rfl
  | permanent pe =>
    cases pe <;> simp [isBeginningSafeRulesEvent] at hr
    rename_i obj d val
    unfold applyRulesEvent applyPermanentEvent applyPermanentDesignationEvent
    dsimp only
    split
    · cases d
      · dsimp only
        split
        · cases val
          · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [↓reduceIte]; exact modifyPlayer_beginningFields ..
        · cases val <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rfl
      all_goals rfl
    · split <;> rfl
  | combat ce =>
    cases ce <;> simp [isBeginningSafeRulesEvent] at hr
    rename_i obj
    unfold applyRulesEvent applyCombatEvent
    dsimp only
    split <;> rfl
  | delayedTrigger de =>
    cases de <;> simp [isBeginningSafeRulesEvent] at hr
    unfold applyRulesEvent applyDelayedTriggerEvent
    dsimp only
    split <;> rfl
  | triggerQueue te =>
    cases te <;> simp [isBeginningSafeRulesEvent] at hr
    rfl
  | _ => simp [isBeginningSafeRulesEvent] at hr

private theorem recordTriggeredWithOrigin_beginningFields (g : Game) (src : EventObject)
    (ctrl : PlayerId) (ab : TriggeredAbility) (origin : BatchId)
    (grantorId? : Option ObjectId := none) :
    beginningFields (g.recordTriggeredWithOrigin src ctrl ab origin grantorId?) = beginningFields g := by
  unfold recordTriggeredWithOrigin GameEvent.triggered GameEvent.withBatch
  dsimp only [GameEvent.change]
  rw [applyChange_rules_beginningFields]
  rfl

private theorem applySingleRulesEventInBatch_beginningFields_of_rules (g : Game)
    (batchId : BatchId) (t : Nat) (r : RulesEvent) (rawCause : EventCause)
    (b? : Option BatchId)
    (hnotZS : match r with | .zone _ | .stackObject _ => False | _ => True)
    (hr : ∀ (st : Game) (evIdx? : Option Nat),
      beginningFields (st.applyRulesEvent r evIdx?) = beginningFields st) :
    beginningFields (g.applySingleRulesEventInBatch batchId (.rules t r rawCause b?)).1 =
      beginningFields g := by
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
      rw [applyChange_rules_beginningFields, hr]
      rfl
    · dsimp only
      have hne : ∀ (x : Game) (n : Nat),
          beginningFields { x with nextEffectId := n } = beginningFields x := fun _ _ => rfl
      rw [hne, applyChange_rules_beginningFields, hr]
      rfl

private theorem applySingleRulesEventInBatch_beginningFields_of_safe (g : Game)
    (batchId : BatchId) (t : Nat) (r : RulesEvent) (rawCause : EventCause)
    (b? : Option BatchId) (hr : isBeginningSafeRulesEvent r = true) :
    beginningFields (g.applySingleRulesEventInBatch batchId (.rules t r rawCause b?)).1 =
      beginningFields g := by
  apply applySingleRulesEventInBatch_beginningFields_of_rules
  · cases r <;> first | trivial | (simp [isBeginningSafeRulesEvent] at hr)
  · intro st evIdx?; exact applyRulesEvent_beginningFields_of_safe st r evIdx? hr

private theorem pushInBatch_beginningFields_of_safe (batchId : BatchId) (g : Game) (e : GameEvent)
    (he : match e with
      | .engine _ c _ => isBeginningSafeEngineChange c = true
      | .rules _ r _ _ => isBeginningSafeRulesEvent r = true) :
    beginningFields (pushInBatch batchId g e) = beginningFields g := by
  unfold pushInBatch
  cases e with
  | engine t c b? =>
    dsimp only [GameEvent.change]
    rw [applyChange_engine_beginningFields, applyEngineChange_beginningFields_of_safe _ c _ he]
    rfl
  | rules t r cause b? =>
    dsimp only [GameEvent.withBatch, GameEvent.change]
    rw [applyChange_rules_beginningFields, applyRulesEvent_beginningFields_of_safe _ r _ he]
    rfl

private theorem array_foldl_beginningFields {α : Type} (xs : Array α) (g : Game)
    (f : Game → α → Game)
    (hf : ∀ (st : Game) (x : α), beginningFields (f st x) = beginningFields st) :
    beginningFields (xs.foldl f g) = beginningFields g := by
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List α) (st : Game), beginningFields (ls.foldl f st) = beginningFields st := by
    intro ls
    induction ls with
    | nil => intro st; rfl
    | cons x rest ih =>
      intro st
      simp only [List.foldl_cons]
      rw [ih, hf]
  exact h xs.toList g

private theorem closeBatch_beginningFields (g : Game) (pre : GameSnapshot)
    (batchId : BatchId) (batch : Array GameEvent) :
    beginningFields (g.closeBatch pre batchId batch) = beginningFields g := by
  unfold closeBatch
  dsimp only
  have h0 : ∀ (st : Game),
      beginningFields (st.players.foldl (closeBatchPlayerDesignations batchId) st) =
        beginningFields st := by
    intro st
    apply array_foldl_beginningFields
    intro acc pl
    unfold closeBatchPlayerDesignations
    have hstep2 : ∀ (x : Game),
        beginningFields (if !x.hasCitysBlessing pl.id && x.controlsAscend pl.id && x.permanentCount pl.id ≥ 10 then
          let g := pushInBatch batchId x (GameEvent.gainedDesignation x.turnNumber pl.id .citysBlessing
            (cause := some (.gameRule .staticAbility)))
          pushInBatch batchId g (GameEvent.engine g.turnNumber (.logMsg s!"{g.playerName pl.id} has the city's blessing"))
        else x) = beginningFields x := by
      intro x; split
      · dsimp only
        rw [pushInBatch_beginningFields_of_safe batchId _ _ rfl,
            pushInBatch_beginningFields_of_safe batchId _ _ rfl]
      · rfl
    rw [hstep2]
    split
    · dsimp only
      rw [pushInBatch_beginningFields_of_safe batchId _ _ rfl,
          pushInBatch_beginningFields_of_safe batchId _ _ rfl]
    · rfl
  have h1 : ∀ (st : Game),
      beginningFields (st.players.foldl (closeBatchRingBearer batchId) st) =
        beginningFields st := by
    intro st
    apply array_foldl_beginningFields
    intro acc pl
    unfold closeBatchRingBearer
    cases pl.ringBearerId with
    | none => rfl
    | some rid =>
      dsimp only
      cases acc.findObject? rid with
      | none => exact pushInBatch_beginningFields_of_safe batchId acc _ rfl
      | some o =>
        dsimp only
        split
        · rfl
        · exact pushInBatch_beginningFields_of_safe batchId acc _ rfl
  have h2 : ∀ (st : Game),
      beginningFields (st.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) st) =
        beginningFields st := by
    intro st
    apply array_foldl_beginningFields
    intro acc o
    exact closeBatchNonCreatureCombat_proj beginningFields pre batchId acc o (fun s _ =>
      pushInBatch_beginningFields_of_safe batchId s _ rfl)
  have h3 : ∀ (xs : Array (PlayerId × DelayedTriggerKind × EventCause)) (st : Game),
      beginningFields (xs.foldl (closeBatchConsumeDelayed batchId) st) = beginningFields st := by
    intro xs st
    apply array_foldl_beginningFields
    intro acc item
    unfold closeBatchConsumeDelayed
    dsimp only
    split
    · exact pushInBatch_beginningFields_of_safe batchId acc _ rfl
    · rfl
  have h4 : ∀ (wts : Array WaitingTrigger) (preW : Array WaitingTrigger)
      (st : Game) (q : Array WaitingTrigger) (coal : Array (ObjectId × TriggeredAbility)),
      beginningFields (wts.foldl (closeBatchEnqueueStep batchId preW) (st, q, coal)).1 =
        beginningFields st := by
    intro wts preW st q coal
    rw [← Array.foldl_toList]
    have hloop : ∀ (ls : List WaitingTrigger)
        (acc : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)),
        beginningFields (ls.foldl (closeBatchEnqueueStep batchId preW) acc).1 =
          beginningFields acc.1 := by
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
          · exact pushInBatch_beginningFields_of_safe batchId s _ rfl
        · exact recordTriggeredWithOrigin_beginningFields s _ _ _ batchId wt.grantorId?
    exact hloop wts.toList (st, q, coal)
  have henq : ∀ (st : Game) (q : Array WaitingTrigger),
      beginningFields (st.enqueueWaitingTriggers q) = beginningFields st := by
    intro st q
    unfold enqueueWaitingTriggers
    dsimp only
    split
    · rfl
    · exact applyEngineChange_beginningFields_of_safe _ (.enqueueWaitingTriggers _) none rfl
  by_cases hbe : batch.isEmpty
  · simp only [hbe, ↓reduceIte]
  · simp only [hbe, Bool.false_eq_true, ↓reduceIte]
    let g1 := g.players.foldl (closeBatchPlayerDesignations batchId) g
    let g2 := g1.players.foldl (closeBatchRingBearer batchId) g1
    let g3 := g2.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) g2
    let wts := (matchTriggers pre g3 batch).filter (fun wt => g3.stillInGame wt.controller)
    have hworld : ∀ (st : Game),
        beginningFields (closeBatchWorldSupertypes pre batchId batch st) = beginningFields st := by
      intro st
      have hobj : ∀ (x : Game) (oid : ObjectId) (oc : ObjectChange),
          beginningFields (pushInBatch batchId x (GameEvent.engine x.turnNumber (.object oid oc))) = beginningFields x := by
        intro x oid oc
        unfold pushInBatch
        dsimp only [GameEvent.engine, GameEvent.change]
        rw [applyChange_engine_beginningFields]
        unfold applyEngineChange applyObjectOrStackChange
        dsimp only
        split <;> rfl
      unfold closeBatchWorldSupertypes
      dsimp only
      have hw1 : beginningFields (st.battlefield.foldl (closeBatchWorldSupertype pre batchId) st) = beginningFields st := by
        apply array_foldl_beginningFields
        intro acc o
        unfold closeBatchWorldSupertype
        split
        · rfl
        · rfl
        · exact hobj ..
        · exact hobj ..
      split
      · refine (array_foldl_beginningFields _ _ _ (fun acc prev => by
          unfold closeBatchWorldSupertypePhasedOut
          split
          · rfl
          · split
            · split
              · exact hobj ..
              · rfl
            · rfl)).trans hw1
      · exact hw1
    change beginningFields (closeBatchWorldSupertypes pre batchId batch (if wts.isEmpty then g3 else _)) = beginningFields g
    rw [hworld]
    by_cases hw : wts.isEmpty
    · simp only [hw, ↓reduceIte]
      exact (h2 g2).trans ((h1 g1).trans (h0 g))
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      have htail : ∀ (st : Game) (q : Array WaitingTrigger),
          beginningFields (if q.isEmpty then st else st.enqueueWaitingTriggers q) =
            beginningFields st := by
        intro st q; split
        · rfl
        · exact henq st q
      rw [htail, h4, h3]
      exact (h2 g2).trans ((h1 g1).trans (h0 g))

private theorem flushPendingPfeCheck_beginningFields (g : Game) (keepStillPlayable : Bool) :
    beginningFields (g.flushPendingPfeCheck keepStillPlayable) = beginningFields g := by
  unfold flushPendingPfeCheck
  split
  · rfl
  · dsimp only
    have hfold : ∀ (xs : List ObjectId) (acc : Game × Array ObjectId),
        beginningFields (xs.foldl (flushPfeStep keepStillPlayable) acc).1 =
          beginningFields acc.1 := by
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
            · exact recordEngineInline_beginningFields s _ rfl
            · split <;> rfl
          · rfl
    have hres : beginningFields (g.pendingPfeCheck.foldl (flushPfeStep keepStillPlayable) (g, #[])).1 =
        beginningFields g := by
      rw [← Array.foldl_toList]
      exact hfold g.pendingPfeCheck.toList (g, #[])
    split
    · exact hres
    · rw [recordEngineInline_beginningFields _ _ rfl, hres]

private theorem record_manaEmptied_beginningFields (g : Game) (p : PlayerId)
    (units : Array ManaUnit) (keptColorless : Bool) (cause : Option EventCause)
    (keptColor? : Option Color) :
    beginningFields (g.record (GameEvent.manaEmptied g.turnNumber p units keptColorless cause keptColor?)) =
      beginningFields g := by
  unfold record applyEvent GameEvent.manaEmptied
  dsimp only
  cases g.currentBatch with
  | some pair =>
    exact applySingleRulesEventInBatch_beginningFields_of_safe g pair.1 g.turnNumber _ _ _ rfl
  | none =>
    dsimp only
    have hfl : ∀ (st : Game),
        beginningFields (if st.suppressInteractiveReplay then st
          else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) =
          beginningFields st := by
      intro st; split
      · rfl
      · exact flushPendingPfeCheck_beginningFields st _
    rw [hfl, closeBatch_beginningFields]
    let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
    have hcur : ∀ (x : Game), beginningFields { x with currentBatch := none } = beginningFields x :=
      fun _ => rfl
    have h1 := applySingleRulesEventInBatch_beginningFields_of_safe g0 ⟨g.nextBatchId⟩ g.turnNumber
      (.player (.manaEmptied p units keptColorless keptColor?))
      (cause.getD (.turnBased .emptyManaPools)) none rfl
    exact (hcur _).trans h1

private theorem finishOpenBatchSync_beginningFields (g : Game) (batchId : BatchId)
    (startIdx : Nat) (suppressInteractive : Bool) :
    beginningFields (g.finishOpenBatchSync batchId startIdx suppressInteractive) =
      beginningFields g := by
  unfold finishOpenBatchSync
  dsimp only
  have h1 : ∀ (st : Game),
      beginningFields (if suppressInteractive || st.suppressInteractiveReplay then st
        else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) =
        beginningFields st := by
    intro st; split
    · rfl
    · exact flushPendingPfeCheck_beginningFields st _
  rw [h1]
  split
  · rfl
  · rw [closeBatch_beginningFields]; rfl

private theorem pauseBatchWithSnapshot_beginningFields (g : Game) (batchId : BatchId)
    (cause : Option EventCause) (snap : OpenBatchSnapshot) :
    beginningFields (g.pauseBatchWithSnapshot batchId cause snap) = beginningFields g := by
  unfold pauseBatchWithSnapshot
  cases snap.startIdx? with
  | some sIdx =>
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_beginningFields,
        applyEngineChange_beginningFields_of_safe _ (.pauseBatch batchId cause (some sIdx) none) _ rfl]
    rfl
  | none =>
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_beginningFields,
        applyEngineChange_beginningFields_of_safe _ (.pauseBatch batchId cause none (some snap)) _ rfl]
    rfl

private theorem chainTask_beginningTurnFields (g : Game) (frame : TaskFrame) :
    beginningTurnFields (g.chainTask frame) = beginningTurnFields g := by
  unfold chainTask
  split <;> (dsimp only; split <;>
    (unfold change applyEngineEvent; dsimp only [GameEvent.change]
     rw [applyChange_engine_beginningTurnFields]
     simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, beginningTurnFields]; rfl))

private theorem withBatchCoreReturn_beginningTurnFields {α : Type} (g : Game)
    (cause : Option EventCause) (f : Game → Game × α) (suppressInteractive : Bool := false)
    (hf : ∀ st : Game, beginningTurnFields (f st).1 = beginningTurnFields st) :
    beginningTurnFields (g.withBatchCoreReturn cause f suppressInteractive).1 =
      beginningTurnFields g := by
  unfold withBatchCoreReturn
  dsimp only
  cases g.currentBatch with
  | some pair =>
    dsimp only
    have hf1 : beginningTurnFields (f { g with
        currentBatch := some (pair.1, pair.2.orElse (fun _ => cause)),
        openBatchSuppressInteractive :=
          suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }).1 =
        beginningTurnFields g := by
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
          beginningTurnFields { st with openBatchSuppressInteractive := g.openBatchSuppressInteractive } =
            beginningTurnFields st := fun _ => rfl
      rw [hcore]
      have hset : ∀ (t? : Option EventCause) (rp? : Option (BatchId × Option EventCause)),
          beginningTurnFields (match rp? with
            | some (pBid, pCause?) =>
              if pBid == pair.1 && pCause? != t? then
                g1.change (.setPausedBatchCause t?)
              else
                { g1 with currentBatch := some (pair.1, t?) }
            | none =>
              { g1 with currentBatch := some (pair.1, t?) }) = beginningTurnFields g1 := by
        intro t? rp?
        cases rp? with
        | none => rfl
        | some rp =>
          rcases rp with ⟨pBid, pCause?⟩
          dsimp only
          split
          · unfold change applyEngineEvent
            dsimp only [GameEvent.change]
            exact bf_turn ((applyChange_engine_beginningFields _ _ _).trans
              (applyEngineChange_beginningFields_of_safe _ (.setPausedBatchCause t?) _ rfl))
          · rfl
      exact (hset _ _).trans hf1
  | none =>
    dsimp only
    have hf1 : beginningTurnFields (f { g with
        currentBatch := some (⟨g.nextBatchId⟩, cause),
        openBatch := g.captureOpenBatchSnapshot,
        openBatchSuppressInteractive :=
          suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay }).1 =
        beginningTurnFields g := by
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
      rw [chainTask_beginningTurnFields, bf_turn (pauseBatchWithSnapshot_beginningFields g1 _ _ _)]
      exact hf1
    · rw [bf_turn (finishOpenBatchSync_beginningFields g1 _ _ _)]
      exact hf1

private theorem withBatch_beginningTurnFields (g : Game) (cause : Option EventCause)
    (f : Game → Game) (hq : g.queuedLinkedExile = #[])
    (hf : ∀ st : Game, beginningTurnFields (f st) = beginningTurnFields st) :
    beginningTurnFields (g.withBatch cause f) = beginningTurnFields g := by
  unfold withBatch withBatchReturn
  dsimp only
  have hcore := withBatchCoreReturn_beginningTurnFields g cause (fun s => (f s, ())) false (fun s => hf s)
  have hq' : (g.withBatchCoreReturn cause (fun s => (f s, ())) false).1.queuedLinkedExile = #[] :=
    (btf_queuedLinkedExile hcore).trans hq
  simp only [hq', Array.isEmpty_empty, Bool.or_true, ↓reduceIte]
  exact hcore

private def forInStepValBP {β : Type} : ForInStep β → β
  | .yield b => b
  | .done b => b

private theorem id_bind_eq_bp {α β : Type} (x : Id α) (f : α → Id β) :
    (Bind.bind (m := Id) x f) = f x := rfl

private theorem id_pure_eq_bp {α : Type} (x : α) :
    (Pure.pure (f := Id) x) = x := rfl

private theorem forIn_list_id_preserves_bp {α β : Type} (ls : List α) (init : β)
    (body : α → β → Id (ForInStep β)) (P : β → Prop)
    (hinit : P init)
    (hbody : ∀ (x : α) (acc : β), P acc → P (forInStepValBP (body x acc))) :
    P (forIn (m := Id) ls init body) := by
  induction ls generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.forIn_cons, Bind.bind, Pure.pure]
    have hx := hbody x init hinit
    cases hb : body x init with
    | yield acc' => rw [hb] at hx; exact ih acc' hx
    | done acc' => rw [hb] at hx; exact hx

private theorem forInStepVal_manaBranch_bp (acc : Game) (pl : Player) (units : Array ManaUnit)
    (convCol? : Option Color) (convCl : Bool) :
    beginningTurnFields (forInStepValBP (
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
            pl.id units false (cause := some (.turnBased .emptyManaPools)))))) =
      beginningTurnFields acc := by
  by_cases hu : units.isEmpty = true
  · simp only [hu, ↓reduceIte, forInStepValBP]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases convCol? with
    | some col =>
      dsimp only [forInStepValBP]
      exact (bf_turn (logMsg_beginningFields _ _)).trans
        (bf_turn (record_manaEmptied_beginningFields _ _ _ _ _ _))
    | none =>
      by_cases hcl : convCl = true
      · simp only [hcl, ↓reduceIte, forInStepValBP]
        exact (bf_turn (logMsg_beginningFields _ _)).trans
          (bf_turn (record_manaEmptied_beginningFields _ _ _ _ _ _))
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte, forInStepValBP]
        exact (bf_turn (record_manaEmptied_beginningFields _ _ _ _ _ _)).trans
          (bf_turn (logMsg_beginningFields _ _))

private theorem emptyManaPools_beginningTurnFields_aux (g : Game) (endingCombat : Bool)
    (hq : g.queuedLinkedExile = #[]) :
    beginningTurnFields (g.emptyManaPools endingCombat) = beginningTurnFields g := by
  unfold emptyManaPools
  split
  · rfl
  · apply withBatch_beginningTurnFields g _ _ hq
    intro st
    dsimp only [Id.run]
    rw [← Array.forIn_toList]
    apply forIn_list_id_preserves_bp st.players.toList st _
      (fun acc => beginningTurnFields acc = beginningTurnFields st) rfl
    intro pl acc hacc
    by_cases h1 : (acc.stillInGame pl.id && !pl.manaPool.isEmpty) = true
    · simp only [h1, ↓reduceIte, id_bind_eq_bp, id_pure_eq_bp]
      refine Eq.trans ?_ hacc
      exact forInStepVal_manaBranch_bp acc pl _ _ _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, forInStepValBP]
      exact hacc

/-- CR 501.1 / 703.4q: Emptying mana pools (for arbitrary mana pools, whenever
no deferred linked-exile return is queued) preserves `step`, `over`,
`pendingExtraSteps`, `nextStepIsExtraCombat`, `pendingAfterPhaseStack`,
`pendingExtraBeginningPhases`, `inExtraBeginningPhase`,
`inUpkeepOnlyBeginningPhase`, and `activePlayer`. -/
theorem emptyManaPools_preserves_beginningFields (g : Game) (endingCombat : Bool := false)
    (hq : g.queuedLinkedExile = #[]) :
    (g.emptyManaPools endingCombat).step = g.step ∧
    (g.emptyManaPools endingCombat).over = g.over ∧
    (g.emptyManaPools endingCombat).pendingExtraSteps = g.pendingExtraSteps ∧
    (g.emptyManaPools endingCombat).nextStepIsExtraCombat = g.nextStepIsExtraCombat ∧
    (g.emptyManaPools endingCombat).pendingAfterPhaseStack = g.pendingAfterPhaseStack ∧
    (g.emptyManaPools endingCombat).pendingExtraBeginningPhases = g.pendingExtraBeginningPhases ∧
    (g.emptyManaPools endingCombat).inExtraBeginningPhase = g.inExtraBeginningPhase ∧
    (g.emptyManaPools endingCombat).inUpkeepOnlyBeginningPhase = g.inUpkeepOnlyBeginningPhase ∧
    (g.emptyManaPools endingCombat).activePlayer = g.activePlayer := by
  have h := emptyManaPools_beginningTurnFields_aux g endingCombat hq
  exact ⟨btf_step h, btf_over h, btf_pendingExtraSteps h, btf_nextStepIsExtraCombat h,
         btf_pendingAfterPhaseStack h, btf_pendingExtraBeginningPhases h,
         btf_inExtraBeginningPhase h, btf_inUpkeepOnlyBeginningPhase h, btf_activePlayer h⟩

private theorem applyEngineChange_clearProposalScope_beginning_fields (g : Game)
    (evIdx? : Option Nat) :
    beginningTurnFields (g.applyEngineChange .clearProposalScope evIdx?) =
      beginningTurnFields g := by
  unfold applyEngineChange applyProposalOrScopeChange
  dsimp only
  split <;> rfl

/-- CR 501.1: `clearProposalScopesFuel` preserves all beginning-phase turn
fields (`step`, `over`, `activePlayer`, `pendingExtraSteps`,
`pendingAfterPhaseStack`, `pendingExtraBeginningPhases`,
`inExtraBeginningPhase`, and `inUpkeepOnlyBeginningPhase`). -/
theorem clearProposalScopesFuel_preserves_beginningFields (g : Game) (fuel : Nat) :
    (g.clearProposalScopesFuel fuel).step = g.step ∧
    (g.clearProposalScopesFuel fuel).over = g.over ∧
    (g.clearProposalScopesFuel fuel).activePlayer = g.activePlayer ∧
    (g.clearProposalScopesFuel fuel).pendingExtraSteps = g.pendingExtraSteps ∧
    (g.clearProposalScopesFuel fuel).pendingAfterPhaseStack = g.pendingAfterPhaseStack ∧
    (g.clearProposalScopesFuel fuel).pendingExtraBeginningPhases = g.pendingExtraBeginningPhases ∧
    (g.clearProposalScopesFuel fuel).inExtraBeginningPhase = g.inExtraBeginningPhase ∧
    (g.clearProposalScopesFuel fuel).inUpkeepOnlyBeginningPhase = g.inUpkeepOnlyBeginningPhase := by
  have hmain : ∀ (st : Game) (n : Nat),
      beginningTurnFields (st.clearProposalScopesFuel n) = beginningTurnFields st := by
    intro st n
    induction n generalizing st with
    | zero => rfl
    | succ n ih =>
      unfold clearProposalScopesFuel
      split
      · have hp : beginningTurnFields (st.change .clearProposalScope) =
            beginningTurnFields ((st.pushEvent (GameEvent.engine st.turnNumber .clearProposalScope)).applyEngineChange
              .clearProposalScope (some st.events.size)) := by
          unfold change applyEngineEvent
          dsimp only [GameEvent.change]
          exact applyChange_engine_beginningTurnFields _ .clearProposalScope (some st.events.size)
        have hstep : beginningTurnFields (st.change .clearProposalScope) = beginningTurnFields st :=
          hp.trans (applyEngineChange_clearProposalScope_beginning_fields _ _)
        exact (ih (st.change .clearProposalScope)).trans hstep
      · rfl
  have h := hmain g fuel
  exact ⟨btf_step h, btf_over h, btf_activePlayer h, btf_pendingExtraSteps h,
         btf_pendingAfterPhaseStack h, btf_pendingExtraBeginningPhases h,
         btf_inExtraBeginningPhase h, btf_inUpkeepOnlyBeginningPhase h⟩

/-- CR 501.1: Recording `GameEvent.phaseBegan g.turnNumber .beginning` in a
normal beginning phase (`pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning`
and `pendingExtraBeginningPhases = 0`) preserves `step`, `over`, `tasks`,
`pending`, `inExtraBeginningPhase`, and `inUpkeepOnlyBeginningPhase`. -/
theorem record_phaseBegan_beginning_normal_preserves (g : Game)
    (hnoUpk : g.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning)
    (hnoFull : g.pendingAfterPhaseStack.back? ≠ some .fullBeginning)
    (hnoExtra : g.pendingExtraBeginningPhases = 0)
    (cause : Option EventCause := some (.gameRule .stepAdvance)) :
    let g' := g.record (GameEvent.phaseBegan g.turnNumber .beginning cause)
    g'.step = g.step ∧ g'.over = g.over ∧ g'.tasks = g.tasks ∧
    g'.pending = g.pending ∧ g'.inExtraBeginningPhase = g.inExtraBeginningPhase ∧
    g'.inUpkeepOnlyBeginningPhase = g.inUpkeepOnlyBeginningPhase := by
  have hsingle : ∀ (st : Game) (bid : BatchId) (c : EventCause) (b? : Option BatchId),
      st.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning →
      st.pendingAfterPhaseStack.back? ≠ some .fullBeginning →
      st.pendingExtraBeginningPhases = 0 →
      beginningFields (st.applySingleRulesEventInBatch bid
        (.rules g.turnNumber (.turn (.phaseBegan .beginning)) c b?)).1 = beginningFields st := by
    intro st bid c b? hsu hsf hse
    unfold applySingleRulesEventInBatch
    dsimp only
    rcases st.resolveCauseInBatch ((st.currentBatch.map Prod.snd).join) c with
      ⟨cause', bumpId?, nextBatchCause?⟩
    simp only [GameEvent.change]
    let s2 : Game :=
      { st.pushEvent (.rules g.turnNumber (.turn (.phaseBegan .beginning)) cause' (some bid)) with
        nextBatchId := max st.nextBatchId (bid.raw + 1)
        currentBatch := st.currentBatch.map (fun (b, _) => (b, nextBatchCause?)) }
    have hchg : beginningFields (s2.applyChange (.rules (.turn (.phaseBegan .beginning))) (some st.events.size)) =
        beginningFields (s2.applyRulesEvent (.turn (.phaseBegan .beginning)) (some st.events.size)) :=
      applyChange_rules_beginningFields s2 (.turn (.phaseBegan .beginning)) (some st.events.size)
    have hrul : s2.applyRulesEvent (.turn (.phaseBegan .beginning)) (some st.events.size) = s2 := by
      unfold applyRulesEvent
      exact applyTurnEvent_phaseBegan_beginning_normal s2 hsu hsf hse
    have hbf : beginningFields (s2.applyChange (.rules (.turn (.phaseBegan .beginning))) (some st.events.size)) =
        beginningFields st := by
      rw [hchg, hrul]; rfl
    cases bumpId?
    · exact hbf
    · exact hbf
  have h : beginningFields (g.record (GameEvent.phaseBegan g.turnNumber .beginning cause)) =
      beginningFields g := by
    unfold record applyEvent GameEvent.phaseBegan
    dsimp only
    cases g.currentBatch with
    | some pair => exact hsingle g pair.1 _ _ hnoUpk hnoFull hnoExtra
    | none =>
      dsimp only
      have hfl : ∀ (st : Game),
          beginningFields (if st.suppressInteractiveReplay then st
            else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)) =
            beginningFields st := by
        intro st; split
        · rfl
        · exact flushPendingPfeCheck_beginningFields st _
      rw [hfl, closeBatch_beginningFields]
      let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
      have hcur : ∀ (x : Game), beginningFields { x with currentBatch := none } = beginningFields x :=
        fun _ => rfl
      exact (hcur _).trans (hsingle g0 ⟨g.nextBatchId⟩ _ _ hnoUpk hnoFull hnoExtra)
  exact ⟨bf_step h, bf_over h, bf_tasks h, bf_pending h,
         bf_inExtraBeginningPhase h, bf_inUpkeepOnlyBeginningPhase h⟩

private theorem record_stepped_step_bp (g : Game) (st : Step) (ap : PlayerId) :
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
    have hchg : beginningFields (s2.applyChange (.rules (.turn (.stepBegan st ap))) (some s.events.size)) =
        beginningFields (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)) :=
      applyChange_rules_beginningFields s2 (.turn (.stepBegan st ap)) (some s.events.size)
    have hrul : (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)).step = st ∧
        (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)).over = s.over ∧
        (s2.applyRulesEvent (.turn (.stepBegan st ap)) (some s.events.size)).tasks = s.tasks := by
      unfold applyRulesEvent applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent Game.over
      exact ⟨rfl, rfl, rfl⟩
    cases bumpId?
    · exact ⟨(bf_step hchg).trans hrul.1,
             (bf_over hchg).trans hrul.2.1,
             (bf_tasks hchg).trans hrul.2.2⟩
    · exact ⟨(bf_step hchg).trans hrul.1,
             (bf_over hchg).trans hrul.2.1,
             (bf_tasks hchg).trans hrul.2.2⟩
  unfold record applyEvent GameEvent.stepped
  dsimp only
  cases g.currentBatch with
  | some pair => exact hsingle g pair.1 _ _
  | none =>
    dsimp only
    have hpost : ∀ (x : Game),
        beginningFields (if x.suppressInteractiveReplay then x
          else x.flushPendingPfeCheck (keepStillPlayable := x.hasPendingPfeWork)) =
          beginningFields x := by
      intro x; split
      · rfl
      · exact flushPendingPfeCheck_beginningFields x _
    have hs := hsingle { g with currentBatch := some (⟨g.nextBatchId⟩, none) } ⟨g.nextBatchId⟩
      (.gameRule .stepAdvance) none
    refine ⟨?_, ?_, ?_⟩
    · rw [bf_step (hpost _), bf_step (closeBatch_beginningFields _ _ _ _)]
      exact hs.1
    · rw [bf_over (hpost _), bf_over (closeBatch_beginningFields _ _ _ _)]
      exact hs.2.1
    · rw [bf_tasks (hpost _), bf_tasks (closeBatch_beginningFields _ _ _ _)]
      exact hs.2.2

/-- CR 501.1 / 502: Recording `GameEvent.stepped g.turnNumber .untap ap` moves
the game into `Step.untap` (`step.phase = .beginning`) while preserving `over`
and `tasks`. -/
theorem record_stepBegan_untap_sets_step_and_phase (g : Game) (ap : PlayerId) :
    let g' := g.record (GameEvent.stepped g.turnNumber .untap ap)
    g'.step = .untap ∧ g'.step.phase = .beginning ∧ g'.over = g.over ∧ g'.tasks = g.tasks := by
  have h := record_stepped_step_bp g .untap ap
  exact ⟨h.1, by rw [h.1]; rfl, h.2.1, h.2.2⟩

/-- CR 501.1 / 503: Recording `GameEvent.stepped g.turnNumber .upkeep ap` moves
the game into `Step.upkeep` (`step.phase = .beginning`) while preserving `over`
and `tasks`. -/
theorem record_stepBegan_upkeep_sets_step_and_phase (g : Game) (ap : PlayerId) :
    let g' := g.record (GameEvent.stepped g.turnNumber .upkeep ap)
    g'.step = .upkeep ∧ g'.step.phase = .beginning ∧ g'.over = g.over ∧ g'.tasks = g.tasks := by
  have h := record_stepped_step_bp g .upkeep ap
  exact ⟨h.1, by rw [h.1]; rfl, h.2.1, h.2.2⟩

/-- CR 501.1 / 504: Recording `GameEvent.stepped g.turnNumber .draw ap` moves
the game into `Step.draw` (`step.phase = .beginning`) while preserving `over`
and `tasks`. -/
theorem record_stepBegan_draw_sets_step_and_phase (g : Game) (ap : PlayerId) :
    let g' := g.record (GameEvent.stepped g.turnNumber .draw ap)
    g'.step = .draw ∧ g'.step.phase = .beginning ∧ g'.over = g.over ∧ g'.tasks = g.tasks := by
  have h := record_stepped_step_bp g .draw ap
  exact ⟨h.1, by rw [h.1]; rfl, h.2.1, h.2.2⟩

/-- CR 501.1: Recording `GameEvent.stepEnded g.turnNumber st` for any of the
three beginning-phase steps (`untap`, `upkeep`, or `draw`) preserves `step`,
`over`, `tasks`, `inExtraBeginningPhase`, and `inUpkeepOnlyBeginningPhase`. -/
theorem record_stepEnded_beginning_preserves (g : Game) (st : Step) (hst : st.phase = .beginning)
    (cause : Option EventCause := some (.gameRule .stepAdvance)) :
    let g' := g.record (GameEvent.stepEnded g.turnNumber st cause)
    g'.step = g.step ∧ g'.over = g.over ∧ g'.tasks = g.tasks ∧
    g'.inExtraBeginningPhase = g.inExtraBeginningPhase ∧
    g'.inUpkeepOnlyBeginningPhase = g.inUpkeepOnlyBeginningPhase := by
  have hse : ∀ (x : Game), x.applyTurnEvent (.stepEnded st) = x := by
    intro x
    rcases (Step.phase_eq_beginning_iff st).mp hst with rfl | rfl | rfl
    · unfold applyTurnEvent applyTurnStepPhaseMiscEvent applyTurnStepPhaseEvent; rfl
    · exact applyTurnEvent_stepEnded_upkeep x
    · exact applyTurnEvent_stepEnded_draw x
  have h : beginningFields (g.record (GameEvent.stepEnded g.turnNumber st cause)) =
      beginningFields g := by
    unfold record applyEvent GameEvent.stepEnded
    dsimp only
    have hs : ∀ (s : Game) (bid : BatchId) (c : EventCause) (b? : Option BatchId),
        beginningFields (s.applySingleRulesEventInBatch bid
          (.rules g.turnNumber (.turn (.stepEnded st)) c b?)).1 = beginningFields s := by
      intro s bid c b?
      apply applySingleRulesEventInBatch_beginningFields_of_rules s bid g.turnNumber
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
          beginningFields (if x.suppressInteractiveReplay then x
            else x.flushPendingPfeCheck (keepStillPlayable := x.hasPendingPfeWork)) =
            beginningFields x := by
        intro x; split
        · rfl
        · exact flushPendingPfeCheck_beginningFields x _
      rw [hfl, closeBatch_beginningFields]
      let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
      have hcur : ∀ (x : Game), beginningFields { x with currentBatch := none } = beginningFields x :=
        fun _ => rfl
      exact (hcur _).trans (hs g0 ⟨g.nextBatchId⟩ _ _)
  exact ⟨bf_step h, bf_over h, bf_tasks h,
         bf_inExtraBeginningPhase h, bf_inUpkeepOnlyBeginningPhase h⟩

/-- CR 501.1: Recording `GameEvent.phaseEnded g.turnNumber .beginning` during a
normal beginning phase (`inUpkeepOnlyBeginningPhase = false`,
`inExtraBeginningPhase = false`) preserves `step`, `over`, and `tasks`. -/
theorem record_phaseEnded_beginning_normal_preserves (g : Game)
    (hnoUpk : g.inUpkeepOnlyBeginningPhase = false)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (cause : Option EventCause := some (.gameRule .stepAdvance)) :
    let g' := g.record (GameEvent.phaseEnded g.turnNumber .beginning cause)
    g'.step = g.step ∧ g'.over = g.over ∧ g'.tasks = g.tasks := by
  have hsingle : ∀ (st : Game) (bid : BatchId) (c : EventCause) (b? : Option BatchId),
      st.inUpkeepOnlyBeginningPhase = false →
      st.inCombatExtraBeginningPhase = false →
      st.inExtraBeginningPhase = false →
      beginningFields (st.applySingleRulesEventInBatch bid
        (.rules g.turnNumber (.turn (.phaseEnded .beginning)) c b?)).1 = beginningFields st := by
    intro st bid c b? hsu hsc hse
    unfold applySingleRulesEventInBatch
    dsimp only
    rcases st.resolveCauseInBatch ((st.currentBatch.map Prod.snd).join) c with
      ⟨cause', bumpId?, nextBatchCause?⟩
    simp only [GameEvent.change]
    let s2 : Game :=
      { st.pushEvent (.rules g.turnNumber (.turn (.phaseEnded .beginning)) cause' (some bid)) with
        nextBatchId := max st.nextBatchId (bid.raw + 1)
        currentBatch := st.currentBatch.map (fun (b, _) => (b, nextBatchCause?)) }
    have hchg : beginningFields (s2.applyChange (.rules (.turn (.phaseEnded .beginning))) (some st.events.size)) =
        beginningFields (s2.applyRulesEvent (.turn (.phaseEnded .beginning)) (some st.events.size)) :=
      applyChange_rules_beginningFields s2 (.turn (.phaseEnded .beginning)) (some st.events.size)
    have hrul : s2.applyRulesEvent (.turn (.phaseEnded .beginning)) (some st.events.size) = s2 := by
      unfold applyRulesEvent
      exact applyTurnEvent_phaseEnded_beginning_normal s2 hsu hsc hse
    have hbf : beginningFields (s2.applyChange (.rules (.turn (.phaseEnded .beginning))) (some st.events.size)) =
        beginningFields st := by
      rw [hchg, hrul]; rfl
    cases bumpId?
    · exact hbf
    · exact hbf
  have h : beginningFields (g.record (GameEvent.phaseEnded g.turnNumber .beginning cause)) =
      beginningFields g := by
    unfold record applyEvent GameEvent.phaseEnded
    dsimp only
    cases g.currentBatch with
    | some pair => exact hsingle g pair.1 _ _ hnoUpk hnoCombatBeg hnoExtra
    | none =>
      dsimp only
      have hfl : ∀ (x : Game),
          beginningFields (if x.suppressInteractiveReplay then x
            else x.flushPendingPfeCheck (keepStillPlayable := x.hasPendingPfeWork)) =
            beginningFields x := by
        intro x; split
        · rfl
        · exact flushPendingPfeCheck_beginningFields x _
      rw [hfl, closeBatch_beginningFields]
      let g0 : Game := { g with currentBatch := some (⟨g.nextBatchId⟩, none) }
      have hcur : ∀ (x : Game), beginningFields { x with currentBatch := none } = beginningFields x :=
        fun _ => rfl
      exact (hcur _).trans (hsingle g0 ⟨g.nextBatchId⟩ _ _ hnoUpk hnoCombatBeg hnoExtra)
  exact ⟨bf_step h, bf_over h, bf_tasks h⟩

private theorem changes_beginStep_fields (g : Game) :
    let g1 := g.changes #[.pending .none, .consecutivePasses 0,
      .cleanupGivesPriority false, .proposedSpell none]
    g1.tasks = g.tasks ∧ g1.taskInsertBase = g.taskInsertBase ∧
    g1.over = g.over ∧ g1.players = g.players ∧ g1.step = g.step ∧
    g1.pendingAfterPhaseStack = g.pendingAfterPhaseStack := by
  have h1 : ∀ (x : Game),
      (x.change (.pending .none)).tasks = x.tasks ∧
      (x.change (.pending .none)).taskInsertBase = x.taskInsertBase ∧
      (x.change (.pending .none)).over = x.over ∧
      (x.change (.pending .none)).players = x.players ∧
      (x.change (.pending .none)).step = x.step ∧
      (x.change (.pending .none)).pendingAfterPhaseStack = x.pendingAfterPhaseStack := by
    intro x; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have hbf := applyChange_engine_beginningFields
      (x.pushEvent (GameEvent.engine x.turnNumber (.pending .none))) (.pending .none) (some x.events.size)
    have hpl := applyChange_engine_players_bp
      (x.pushEvent (GameEvent.engine x.turnNumber (.pending .none))) (.pending .none) (some x.events.size)
    exact ⟨(bf_tasks hbf).trans rfl, (bf_taskInsertBase hbf).trans rfl,
      (bf_over hbf).trans rfl, hpl, (bf_step hbf).trans rfl,
      (bf_pendingAfterPhaseStack hbf).trans rfl⟩
  have h2 : ∀ (x : Game),
      (x.change (.consecutivePasses 0)).tasks = x.tasks ∧
      (x.change (.consecutivePasses 0)).taskInsertBase = x.taskInsertBase ∧
      (x.change (.consecutivePasses 0)).over = x.over ∧
      (x.change (.consecutivePasses 0)).players = x.players ∧
      (x.change (.consecutivePasses 0)).step = x.step ∧
      (x.change (.consecutivePasses 0)).pendingAfterPhaseStack = x.pendingAfterPhaseStack := by
    intro x; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have hbf := applyChange_engine_beginningFields
      (x.pushEvent (GameEvent.engine x.turnNumber (.consecutivePasses 0))) (.consecutivePasses 0) (some x.events.size)
    have hpl := applyChange_engine_players_bp
      (x.pushEvent (GameEvent.engine x.turnNumber (.consecutivePasses 0))) (.consecutivePasses 0) (some x.events.size)
    exact ⟨(bf_tasks hbf).trans rfl, (bf_taskInsertBase hbf).trans rfl,
      (bf_over hbf).trans rfl, hpl, (bf_step hbf).trans rfl,
      (bf_pendingAfterPhaseStack hbf).trans rfl⟩
  have h3 : ∀ (x : Game),
      (x.change (.cleanupGivesPriority false)).tasks = x.tasks ∧
      (x.change (.cleanupGivesPriority false)).taskInsertBase = x.taskInsertBase ∧
      (x.change (.cleanupGivesPriority false)).over = x.over ∧
      (x.change (.cleanupGivesPriority false)).players = x.players ∧
      (x.change (.cleanupGivesPriority false)).step = x.step ∧
      (x.change (.cleanupGivesPriority false)).pendingAfterPhaseStack = x.pendingAfterPhaseStack := by
    intro x; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have hbf := applyChange_engine_beginningFields
      (x.pushEvent (GameEvent.engine x.turnNumber (.cleanupGivesPriority false))) (.cleanupGivesPriority false) (some x.events.size)
    have hpl := applyChange_engine_players_bp
      (x.pushEvent (GameEvent.engine x.turnNumber (.cleanupGivesPriority false))) (.cleanupGivesPriority false) (some x.events.size)
    exact ⟨(bf_tasks hbf).trans rfl, (bf_taskInsertBase hbf).trans rfl,
      (bf_over hbf).trans rfl, hpl, (bf_step hbf).trans rfl,
      (bf_pendingAfterPhaseStack hbf).trans rfl⟩
  have h4 : ∀ (x : Game),
      (x.change (.proposedSpell none)).tasks = x.tasks ∧
      (x.change (.proposedSpell none)).taskInsertBase = x.taskInsertBase ∧
      (x.change (.proposedSpell none)).over = x.over ∧
      (x.change (.proposedSpell none)).players = x.players ∧
      (x.change (.proposedSpell none)).step = x.step ∧
      (x.change (.proposedSpell none)).pendingAfterPhaseStack = x.pendingAfterPhaseStack := by
    intro x; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have hbf := applyChange_engine_beginningFields
      (x.pushEvent (GameEvent.engine x.turnNumber (.proposedSpell none))) (.proposedSpell none) (some x.events.size)
    have hpl := applyChange_engine_players_bp
      (x.pushEvent (GameEvent.engine x.turnNumber (.proposedSpell none))) (.proposedSpell none) (some x.events.size)
    exact ⟨(bf_tasks hbf).trans rfl, (bf_taskInsertBase hbf).trans rfl,
      (bf_over hbf).trans rfl, hpl, (bf_step hbf).trans rfl,
      (bf_pendingAfterPhaseStack hbf).trans rfl⟩
  dsimp only
  unfold changes
  rw [← Array.foldl_toList]
  have hlst : (#[EngineChange.pending .none, .consecutivePasses 0,
      .cleanupGivesPriority false, .proposedSpell none] : Array EngineChange).toList =
      [.pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none] := rfl
  rw [hlst]
  simp only [List.foldl_cons, List.foldl_nil]
  have a1 := h1 g
  have a2 := h2 (g.change (.pending .none))
  have a3 := h3 ((g.change (.pending .none)).change (.consecutivePasses 0))
  have a4 := h4 (((g.change (.pending .none)).change (.consecutivePasses 0)).change
    (.cleanupGivesPriority false))
  exact ⟨a4.1.trans (a3.1.trans (a2.1.trans a1.1)),
         a4.2.1.trans (a3.2.1.trans (a2.2.1.trans a1.2.1)),
         a4.2.2.1.trans (a3.2.2.1.trans (a2.2.2.1.trans a1.2.2.1)),
         a4.2.2.2.1.trans (a3.2.2.2.1.trans (a2.2.2.2.1.trans a1.2.2.2.1)),
         a4.2.2.2.2.1.trans (a3.2.2.2.2.1.trans (a2.2.2.2.2.1.trans a1.2.2.2.2.1)),
         a4.2.2.2.2.2.trans (a3.2.2.2.2.2.trans (a2.2.2.2.2.2.trans a1.2.2.2.2.2))⟩

/-! ## Section 4: Turn-Machine Entry into `Phase.beginning` & Untap → Upkeep Pipeline -/

/-- CR 501.1 / 500.1: Starting a turn (`.beginTurn`) runs the start-of-turn
expiry prefix and chains `.beginTurnAfterStartExpiry`. -/
theorem stepTurnMachineWith_beginTurn_chains_afterStartExpiry
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g1 := g.beginTurnStartExpiryPrefix
    g.stepTurnMachineWith drain .beginTurn =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep .beginTurnAfterStartExpiry)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 502.4: Entering a turn's beginning phase from
`.beginTurnAfterStartExpiry` (when no deferred turn-start expiry runs) chains
`.beginStep .untap` followed immediately by `.beginStepCont .upkeep` so untap
executes first and upkeep runs immediately afterward. -/
theorem stepTurnMachineWith_beginTurnAfterStartExpiry_enters_beginning
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoDef :
      (g.isSharedTurnFirstSeat &&
        (g.teamMembers g.activePlayer).any (fun q =>
          g.activeEffects.any (fun (_, s) =>
            s == .lifeCantChange q || s == .protectionFromEverything q ||
              (match s with
               | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r')
               | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == q && r' == q
               | _ => false)))) = false) :
    g.stepTurnMachineWith drain .beginTurnAfterStartExpiry =
      (g.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  have haux : ∀ (b : Bool), b = false →
      (let g1 := if b then g.withBatch none (fun g => g.expireTurnStartProtectionAndLife g.activePlayer) else g
       if g1.over then g1
       else (g1.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
         (.driver (.turnStep (.beginStepCont .upkeep)))) =
      (g.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
    intro b hb
    subst hb
    simp only [Bool.false_eq_true, ↓reduceIte, hover]
  exact haux _ hnoDef

/-- CR 501.1 / 500.8: Completing `.postcombatMain` when
`pendingExtraBeginningPhases > 0` (e.g., *Shadow of the Second Sun*, with no
pending extra steps or extra combats) ends `.postcombatMain` and enters an
additional full beginning phase by chaining `.beginStep .untap` then
`.beginStepCont .upkeep`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_postcombatMain_enters_extraBeginning
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .postcombatMain)
    (hextra : g.pendingExtraSteps = #[])
    (hnoCombat : g.nextStepIsExtraCombat = false)
    (hpos : 0 < g.pendingExtraBeginningPhases) :
    let g1 := g.recordPhaseEnded .postcombatMain
    let g2 := g1.logMsg "An additional beginning phase begins"
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else (g2.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, step_beq_eq_decide_bp, hnoCombat, hpos, Step.phase,
    reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.false_or, Bool.and_self]

/-- CR 501.1 / 500.8: Completing `.draw` of an additional full beginning phase
while another `pendingExtraBeginningPhases > 0` remains ends `.beginning` and
immediately chains the next beginning phase (`.beginStep .untap` then
`.beginStepCont .upkeep`). -/
theorem stepTurnMachineWith_advanceAfterStepEnded_extraBeginningDraw_chains_nextBeginning
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .draw)
    (hinBeg : g.inExtraBeginningPhase = true)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hextra : g.pendingExtraSteps = #[])
    (hnoCombat : g.nextStepIsExtraCombat = false)
    (hmore : 0 < (g.recordPhaseEnded .beginning).pendingExtraBeginningPhases) :
    let g1 := g.recordPhaseEnded .beginning
    let g2 := g1.logMsg "An additional beginning phase begins"
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else (g2.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinBeg, hnoCombatBeg, step_beq_eq_decide_bp, hnoCombat, hmore, Step.phase,
    reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.false_or, Bool.and_false, Bool.and_self]

/-- CR 501.1 / 500.8 / 500.11: Skipping `.draw` of an additional full beginning
phase while another `pendingExtraBeginningPhases > 0` remains ends `.beginning`
and immediately chains the next beginning phase (`.beginStep .untap` then
`.beginStepCont .upkeep`). -/
theorem stepTurnMachineWith_beginStepBody_skippedExtraBeginningDraw_chains_nextBeginning
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      (g0.skipsFirstDraw || g0.skipsStepByRule .draw) = true)
    (hinBeg : g.inExtraBeginningPhase = true)
    (hmore :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      let msg :=
        if g0.skipsFirstDraw then
          let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
          s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
        else
          s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
      0 < ((g0.logMsg msg).recordPhaseEnded .beginning).pendingExtraBeginningPhases) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
    let msg :=
      if g0.skipsFirstDraw then
        let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
        s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
      else
        s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
    let g1 := (g0.logMsg msg).recordPhaseEnded .beginning
    let g2 := g1.logMsg "An additional beginning phase begins"
    g.stepTurnMachineWith drain (.beginStepBody .draw) =
      if g1.over then g1
      else (g2.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  let hdr := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
  let g0 := g.logMsg hdr
  let msg :=
    if g0.skipsFirstDraw then
      let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
      s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
    else
      s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
  have hin0 : g0.inExtraBeginningPhase = true :=
    (bf_inExtraBeginningPhase (logMsg_beginningFields g hdr)).trans hinBeg
  have hin1 : (g0.logMsg msg).inExtraBeginningPhase = true :=
    (bf_inExtraBeginningPhase (logMsg_beginningFields g0 msg)).trans hin0
  dsimp only [g0, msg, hdr] at hin1
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hskip, hin1, hmore]

/-- CR 501.1: Among all twelve turn steps, `isPhaseStartStep step = true ∧
step.phase = .beginning` holds if and only if `step = .untap`—only entering
`Step.untap` normally records `phaseBegan .beginning`. -/
theorem stepTurnMachineWith_beginStep_records_phaseBegan_beginning_iff (step : Step) :
    (Game.isPhaseStartStep step = true ∧ step.phase = .beginning) ↔ step = .untap := by
  cases step <;> decide

/-- CR 501.1: `beginStep .untap` (when not skipped by `skipsStepByRule .untap`)
clears proposal scopes and transient state, records `Phase.beginning` beginning
(`recordPhaseBegan .beginning`, since `isPhaseStartStep .untap = true`), and
chains `.beginStepAfterPhaseBegan .untap`. -/
theorem stepTurnMachineWith_beginStep_untap_records_phaseBegan_beginning
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoSkip :
      let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
        .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
      g0.skipsStepByRule .untap = false) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
    let g1 := g0.recordPhaseBegan .beginning
    g.stepTurnMachineWith drain (.beginStep .untap) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .untap))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp, reduceCtorEq,
    decide_false, decide_true, Bool.false_and, Bool.true_and, hnoSkip, isPhaseStartStep_untap,
    Step.phase]

/-- CR 501.1 / 500.11 / 614.10 / 702.26m: Even when the untap step is skipped
(`skipsStepByRule .untap = true`), `beginStep .untap` still records
`phaseBegan .beginning` for the upcoming upkeep and draw steps, skips untap
without chaining `.beginStepAfterPhaseBegan .untap`, and returns so the
enclosing `.beginStepCont .upkeep` runs next. -/
theorem stepTurnMachineWith_beginStep_untap_skipped_still_records_phaseBegan_beginning
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip :
      let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
        .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
      g0.skipsStepByRule .untap = true) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
    let g1 := g0.recordPhaseBegan .beginning
    g.stepTurnMachineWith drain (.beginStep .untap) =
      if g1.over then g1
      else g1.logMsg s!"{g1.playerName g1.activePlayer} skips their untap step (CR 614.10 / 702.26m)" := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp, reduceCtorEq,
    decide_false, decide_true, Bool.false_and, Bool.true_and, hskip]

/-- CR 501.1 / 502: `beginStepAfterPhaseBegan .untap` records `stepBegan .untap`
and chains `.beginStepBody .untap`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_untap_records_stepBegan
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g1 := g.recordStepBegan .untap
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .untap) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .untap))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp, reduceCtorEq,
    decide_false, Bool.false_and]

/-- CR 501.1 / 502.1: `beginStepBody .untap` logs the untap-step header, runs
phasing on the shared turn's first seat, and chains `.untapStepAfterPhaseIn`. -/
theorem stepTurnMachineWith_beginStepBody_untap_chains_afterPhaseIn
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.untap} —"
    let g1 := if g0.isSharedTurnFirstSeat then g0.untapStepPhasing g0.activePlayer (includeTeammates := true) else g0
    g.stepTurnMachineWith drain (.beginStepBody .untap) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep .untapStepAfterPhaseIn)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 502.3: `untapStepAfterPhaseIn` untaps eligible permanents and
chains `.recordUntapStepEnded`. -/
theorem stepTurnMachineWith_untapStepAfterPhaseIn_chains_recordUntapStepEnded
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let ap := g.activePlayer
    let ownIds := (g.permanentsOf ap).map (·.id)
    let otherIds :=
      (g.battlefield.filter (fun o => g.untapsDuringOtherUntapStep o ap && !ownIds.contains o.id)).map (·.id)
    let g1 := g.withBatch (some (.turnBased .untapAll)) fun g => g.untapStepPermanents (ownIds ++ otherIds)
    g.stepTurnMachineWith drain .untapStepAfterPhaseIn =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep .recordUntapStepEnded)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 502.4: `recordUntapStepEnded` records `stepEnded .untap` ONLY
(without recording `phaseEnded .beginning` or chaining priority), immediately
yielding control to the enclosing `.beginStepCont .upkeep` task. -/
theorem stepTurnMachineWith_recordUntapStepEnded_ends_untap_only
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    g.stepTurnMachineWith drain .recordUntapStepEnded = g.recordStepEnded .untap := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1: `beginStepCont .upkeep` from any non-`endOfCombat` step (such as
`.untap` after untap ends, or `.cleanup` after a skipped untap step) directly
chains `.beginStep .upkeep`. -/
theorem stepTurnMachineWith_beginStepCont_upkeep_from_nonCombat
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step ≠ .endOfCombat) :
    g.stepTurnMachineWith drain (.beginStepCont .upkeep) =
      g.chainTask (.driver (.turnStep (.beginStep .upkeep))) := by
  have hne : (g.step == .endOfCombat) = false := beq_false_of_ne hstep
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]

/-- CR 501.1 / 503: During a normal or extra full beginning phase
(`pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning`), `beginStep .upkeep`
clears proposal scopes and transient flags and chains
`.beginStepAfterPhaseBegan .upkeep` WITHOUT re-recording `phaseBegan .beginning`. -/
theorem stepTurnMachineWith_beginStep_upkeep_no_phaseBegan
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoUpk : g.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
    g.stepTurnMachineWith drain (.beginStep .upkeep) =
      if g0.over then g0
      else g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .upkeep))) := by
  have hcl := clearProposalScopesFuel_preserves_beginningFields g g.tasks.size
  have hstk0 : ((g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]).pendingAfterPhaseStack =
      g.pendingAfterPhaseStack :=
    (changes_beginStep_fields (g.clearProposalScopesFuel g.tasks.size)).2.2.2.2.2.trans hcl.2.2.2.2.1
  have hupk0 : (((g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]).pendingAfterPhaseStack.back? ==
      some .upkeepOnlyBeginning) = false := by
    rw [hstk0]
    cases hb : g.pendingAfterPhaseStack.back? with
    | none => rfl
    | some k =>
      cases k with
      | combat => rfl
      | upkeepOnlyBeginning => exact absurd hb hnoUpk
      | fullBeginning => rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp, reduceCtorEq,
    decide_false, decide_true, Bool.false_and, Bool.true_and, isPhaseStartStep_upkeep, hupk0]

/-- CR 501.1 / 503: `beginStepAfterPhaseBegan .upkeep` records
`stepBegan .upkeep` and chains `.beginStepBody .upkeep`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_upkeep_records_stepBegan
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g1 := g.recordStepBegan .upkeep
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .upkeep) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .upkeep))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp, reduceCtorEq,
    decide_false, Bool.false_and]

/-- CR 501.1 / 503.1: `beginStepBody .upkeep` logs the upkeep-step header and
chains `.receivePriority activePlayer`. -/
theorem stepTurnMachineWith_beginStepBody_upkeep_grants_priority
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let msg := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.upkeep} —"
    g.stepTurnMachineWith drain (.beginStepBody .upkeep) =
      (g.logMsg msg).chainTask (.driver (.receivePriority (g.logMsg msg).activePlayer)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]

/-! ## Section 5: Progression Within `Phase.beginning`: `Step.upkeep` → `Step.draw` -/

private structure PassFieldsBP where
  consecutivePasses : Nat
  players : Array Player
  stack : Array StackEntry

private def passFieldsBP (g : Game) : PassFieldsBP :=
  { consecutivePasses := g.consecutivePasses, players := g.players, stack := g.stack }

private theorem pf_consecutivePasses_bp {g₁ g₂ : Game}
    (h : passFieldsBP g₁ = passFieldsBP g₂) :
    g₁.consecutivePasses = g₂.consecutivePasses :=
  congrArg PassFieldsBP.consecutivePasses h

private theorem pf_players_bp {g₁ g₂ : Game} (h : passFieldsBP g₁ = passFieldsBP g₂) :
    g₁.players = g₂.players := congrArg PassFieldsBP.players h

private theorem pf_stack_bp {g₁ g₂ : Game} (h : passFieldsBP g₁ = passFieldsBP g₂) :
    g₁.stack = g₂.stack := congrArg PassFieldsBP.stack h

private theorem applyChange_engine_passFields_bp (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) :
    passFieldsBP (g.applyChange (.engine c) evIdx?) =
      passFieldsBP (g.applyEngineChange c evIdx?) :=
  applyChange_proj_bp passFieldsBP (fun _ _ _ _ _ _ => rfl) g (.engine c) evIdx?

private theorem logMsg_passFields_bp (g : Game) (msg : String) :
    (g.logMsg msg).consecutivePasses = g.consecutivePasses ∧
    (g.logMsg msg).livingPlayers = g.livingPlayers ∧
    (g.logMsg msg).stack = g.stack := by
  have h : passFieldsBP (g.logMsg msg) = passFieldsBP g := by
    unfold logMsg change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_passFields_bp]
    rfl
  exact ⟨pf_consecutivePasses_bp h,
         by unfold livingPlayers; rw [pf_players_bp h],
         pf_stack_bp h⟩

private theorem change_consecutivePasses_passFields_bp (g : Game) (n : Nat) :
    (g.change (.consecutivePasses n)).consecutivePasses = n ∧
    (g.change (.consecutivePasses n)).livingPlayers = g.livingPlayers ∧
    (g.change (.consecutivePasses n)).stack = g.stack := by
  have h : passFieldsBP (g.change (.consecutivePasses n)) =
      { consecutivePasses := n, players := g.players, stack := g.stack } := by
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_engine_passFields_bp]
    rfl
  exact ⟨congrArg PassFieldsBP.consecutivePasses h,
         by unfold livingPlayers; rw [show (g.change (.consecutivePasses n)).players = g.players from
           congrArg PassFieldsBP.players h],
         congrArg PassFieldsBP.stack h⟩

/-- CR 501.1 / 503.1 / 117.4: When the stack is empty during `Step.upkeep` and
the final living player passes priority, `Game.pass` resets `consecutivePasses`
and calls `advanceStep`. -/
theorem pass_upkeep_all_passed_calls_advanceStep
    (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hstep : g.step = .upkeep)
    (hprio : g.priority = p)
    (hstk : g.stack = #[])
    (hlast : g.consecutivePasses + 1 ≥ g.livingPlayers.size) :
    let g1 := (g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))
    g.pass p = Except.ok (g1.change (.consecutivePasses 0)).advanceStep := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hpr : g.playersReceivePriority = true := playersReceivePriority_of_upkeep g hstep
  have hprne : (g.priority != p) = false := by rw [hprio]; exact bne_self_eq_false p
  have hlog := logMsg_passFields_bp g s!"{g.playerName p} passes priority"
  have hchg1 := change_consecutivePasses_passFields_bp
    (g.logMsg s!"{g.playerName p} passes priority") (g.consecutivePasses + 1)
  have hchg2 := change_consecutivePasses_passFields_bp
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

/-- CR 501.1: Advancing from `Step.upkeep` in a normal or extra full beginning
phase (`inUpkeepOnlyBeginningPhase = false`, `pendingExtraSteps = #[]`,
`queuedLinkedExile = #[]`, for arbitrary mana pools) empties mana pools, records
`stepEnded .upkeep`, and chains `.beginStepCont .draw` directly—staying inside
`Phase.beginning` without calling `.advanceAfterStepEnded` or recording
`phaseEnded .beginning`. -/
theorem stepTurnMachineWith_advanceStep_upkeep_chains_draw
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hnoUpkOnly : g.inUpkeepOnlyBeginningPhase = false)
    (hextra : g.pendingExtraSteps = #[])
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .upkeep
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont .draw))) := by
  have he := emptyManaPools_preserves_beginningFields g false hq
  have hstep1 : g.emptyManaPools.step = .upkeep := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps = #[] := he.2.2.1.trans hextra
  have hupk1 : g.emptyManaPools.inUpkeepOnlyBeginningPhase = false :=
    he.2.2.2.2.2.2.2.1.trans hnoUpkOnly
  have hnc1 : g.emptyManaPools.nextStepIsExtraCombat = false :=
    nextStepIsExtraCombat_of_beginning g.emptyManaPools (by rw [hstep1]; rfl)
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.upkeep_next?]
  simp only [step_beq_eq_decide_bp, hupk1, hextra1, Array.back?_empty, hnc1]
  rfl

/-- CR 501.1 / 500.9: When a same-phase extra step (such as an extra `.upkeep`)
is queued on `pendingExtraSteps` during `Step.upkeep`, advancing stays inside
`Phase.beginning` and chains `.beginStepCont extraSt` directly without recording
`phaseEnded .beginning`. -/
theorem stepTurnMachineWith_advanceStep_upkeep_extraStep_same_phase
    (g : Game) (drain : TrampolineDrain) (extraSt : Step)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hnoUpkOnly : g.inUpkeepOnlyBeginningPhase = false)
    (hextra : g.pendingExtraSteps.back? = some extraSt)
    (hsame : extraSt.phase = .beginning)
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .upkeep
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep (.beginStepCont extraSt))) := by
  have he := emptyManaPools_preserves_beginningFields g false hq
  have hstep1 : g.emptyManaPools.step = .upkeep := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps.back? = some extraSt := by
    rw [he.2.2.1]; exact hextra
  have hupk1 : g.emptyManaPools.inUpkeepOnlyBeginningPhase = false :=
    he.2.2.2.2.2.2.2.1.trans hnoUpkOnly
  have hnePhase : (Step.upkeep.phase != extraSt.phase) = false := by
    rw [hsame]; rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.upkeep_next?]
  simp only [step_beq_eq_decide_bp, hupk1, hextra1, hnePhase,
    reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 500.9: When a cross-phase extra step (`extraSt.phase ≠ .beginning`)
is queued on `pendingExtraSteps` during `Step.upkeep`, advancing routes through
`.advanceAfterStepEnded` so `Phase.beginning` ends cleanly before `extraSt`. -/
theorem stepTurnMachineWith_advanceStep_upkeep_extraStep_other_phase
    (g : Game) (drain : TrampolineDrain) (extraSt : Step)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hnoUpkOnly : g.inUpkeepOnlyBeginningPhase = false)
    (hextra : g.pendingExtraSteps.back? = some extraSt)
    (hdiff : extraSt.phase ≠ .beginning)
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .upkeep
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep .advanceAfterStepEnded)) := by
  have he := emptyManaPools_preserves_beginningFields g false hq
  have hstep1 : g.emptyManaPools.step = .upkeep := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps.back? = some extraSt := by
    rw [he.2.2.1]; exact hextra
  have hupk1 : g.emptyManaPools.inUpkeepOnlyBeginningPhase = false :=
    he.2.2.2.2.2.2.2.1.trans hnoUpkOnly
  have hnePhase : (Step.upkeep.phase != extraSt.phase) = true := by
    simp only [Step.phase, bne, phase_beq_eq_decide_bp, Bool.not_eq_true', decide_eq_false_iff_not]
    exact fun h => hdiff h.symm
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.upkeep_next?]
  simp only [step_beq_eq_decide_bp, hupk1, hextra1, hnePhase,
    reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1: `beginStepCont .draw` from any non-`endOfCombat` step (in
particular `Step.upkeep`) directly chains `.beginStep .draw`. -/
theorem stepTurnMachineWith_beginStepCont_draw_from_nonCombat
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step ≠ .endOfCombat) :
    g.stepTurnMachineWith drain (.beginStepCont .draw) =
      g.chainTask (.driver (.turnStep (.beginStep .draw))) := by
  have hne : (g.step == .endOfCombat) = false := beq_false_of_ne hstep
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne, Bool.false_and]

/-- CR 501.1 / 504: `beginStep .draw` clears proposal scopes and transient
flags and chains `.beginStepAfterPhaseBegan .draw` WITHOUT re-recording
`phaseBegan .beginning` (whether or not the draw step will be skipped). -/
theorem stepTurnMachineWith_beginStep_draw_no_phaseBegan
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
    g.stepTurnMachineWith drain (.beginStep .draw) =
      if g0.over then g0
      else g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp, reduceCtorEq,
    decide_false, Bool.false_and, isPhaseStartStep_draw, ite_self]

/-- CR 501.1 / 504: When the draw step is not skipped (`!(skipsFirstDraw ||
skipsStepByRule .draw)`), `beginStepAfterPhaseBegan .draw` records
`stepBegan .draw` and chains `.beginStepBody .draw`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_draw_normal
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoSkip : (g.skipsFirstDraw || g.skipsStepByRule .draw) = false) :
    let g1 := g.recordStepBegan .draw
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .draw) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepBody .draw))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp,
    decide_true, Bool.true_and, hnoSkip]

/-- CR 501.1 / 103.8 / 500.11 / 614.10: When the draw step is skipped
(`skipsFirstDraw || skipsStepByRule .draw`), `beginStepAfterPhaseBegan .draw`
does NOT record `stepBegan .draw` and directly chains `.beginStepBody .draw`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_draw_skipped
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip : (g.skipsFirstDraw || g.skipsStepByRule .draw) = true) :
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .draw) =
      g.chainTask (.driver (.turnStep (.beginStepBody .draw))) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp,
    decide_true, Bool.true_and, hskip]

/-- CR 501.1 / 504.1–504.2: When the draw step is not skipped,
`beginStepBody .draw` logs the draw-step header, executes the turn-based draw
(`.turnBased .drawStepDraw`), and chains `.receivePriority activePlayer`. -/
theorem stepTurnMachineWith_beginStepBody_draw_normal
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoSkip :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      (g0.skipsFirstDraw || g0.skipsStepByRule .draw) = false) :
    let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
    let g1 := g0.draw g0.activePlayer 1 (cause := some (.turnBased .drawStepDraw))
    g.stepTurnMachineWith drain (.beginStepBody .draw) =
      if g1.over then g1
      else g1.chainTask (.driver (.receivePriority g1.activePlayer)) := by
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hnoSkip]

/-! ## Section 6: Exiting `Phase.beginning` (Normal, Extra Beginning & Upkeep-Only Phases) -/

/-- CR 501.1 / 504.2 / 117.4: When the draw step is not skipped, the stack is
empty during `Step.draw`, and the final living player passes priority,
`Game.pass` resets `consecutivePasses` and calls `advanceStep`. -/
theorem pass_draw_all_passed_calls_advanceStep
    (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hstep : g.step = .draw)
    (hnoSkip : (g.skipsFirstDraw || g.skipsStepByRule .draw) = false)
    (hprio : g.priority = p)
    (hstk : g.stack = #[])
    (hlast : g.consecutivePasses + 1 ≥ g.livingPlayers.size) :
    let g1 := (g.logMsg s!"{g.playerName p} passes priority").change
      (.consecutivePasses (g.consecutivePasses + 1))
    g.pass p = Except.ok (g1.change (.consecutivePasses 0)).advanceStep := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hpr : g.playersReceivePriority = true := by
    rw [playersReceivePriority_of_draw g hstep, hnoSkip]; rfl
  have hprne : (g.priority != p) = false := by rw [hprio]; exact bne_self_eq_false p
  have hlog := logMsg_passFields_bp g s!"{g.playerName p} passes priority"
  have hchg1 := change_consecutivePasses_passFields_bp
    (g.logMsg s!"{g.playerName p} passes priority") (g.consecutivePasses + 1)
  have hchg2 := change_consecutivePasses_passFields_bp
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

/-- CR 501.1 / 103.8 / 500.11: During a skipped draw step (`skipsFirstDraw ||
skipsStepByRule .draw`), no player receives priority and `Game.pass` rejects. -/
theorem pass_draw_skipped_rejected (g : Game) (p : PlayerId)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hstep : g.step = .draw)
    (hskip : (g.skipsFirstDraw || g.skipsStepByRule .draw) = true) :
    g.pass p = Except.error "No player receives priority right now (CR 117.3a / 514.3)" := by
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  have hpr : g.playersReceivePriority = false := by
    rw [playersReceivePriority_of_draw g hstep, hskip]; rfl
  unfold Game.pass
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpne, hpr, Bool.not_false]
  rfl

/-- CR 501.1 / 500.1: Advancing from `Step.draw` (with no pending extra steps
and `queuedLinkedExile = #[]`, for arbitrary mana pools) empties mana pools,
records `stepEnded .draw`, and chains `.advanceAfterStepEnded` (because
`Step.draw.phase = .beginning ≠ .precombatMain = Step.precombatMain.phase`). -/
theorem stepTurnMachineWith_advanceStep_draw_to_advanceAfterStepEnded
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .draw)
    (hextra : g.pendingExtraSteps = #[])
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .draw
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep .advanceAfterStepEnded)) := by
  have he := emptyManaPools_preserves_beginningFields g false hq
  have hstep1 : g.emptyManaPools.step = .draw := he.1.trans hstep
  have hextra1 : g.emptyManaPools.pendingExtraSteps = #[] := he.2.2.1.trans hextra
  have hnc1 : g.emptyManaPools.nextStepIsExtraCombat = false :=
    nextStepIsExtraCombat_of_beginning g.emptyManaPools (by rw [hstep1]; rfl)
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.draw_next?]
  simp only [step_beq_eq_decide_bp, hextra1, Array.back?_empty, hnc1]
  rfl

/-- CR 501.1 / 500.1: Completing `Step.draw` (`advanceAfterStepEnded`) in a
normal beginning phase (`inExtraBeginningPhase = false`, no pending extra steps)
records `phaseEnded .beginning` and chains `.beginStepCont .precombatMain`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_draw_normal_enters_precombatMain
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .draw)
    (hnoExtraBeg : g.inExtraBeginningPhase = false)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hextra : g.pendingExtraSteps = #[]) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .precombatMain))) := by
  have hnc : g.nextStepIsExtraCombat = false :=
    nextStepIsExtraCombat_of_beginning g (by rw [hstep]; rfl)
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hnoExtraBeg, hnoCombatBeg, step_beq_eq_decide_bp, hnc, Step.draw_next?, Step.phase,
    reduceCtorEq, decide_false, Bool.false_and, Bool.false_or, Bool.and_false]

/-- CR 501.1 / 103.8a–b / 500.11 / 614.10: Skipping `Step.draw` during a normal
beginning phase (`inExtraBeginningPhase = false`, `skipsFirstDraw ||
skipsStepByRule .draw`) executes neither a draw nor priority, records
`phaseEnded .beginning`, and chains `.beginStepCont .precombatMain` directly. -/
theorem stepTurnMachineWith_beginStepBody_draw_skipped_normal_exits_to_precombatMain
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      (g0.skipsFirstDraw || g0.skipsStepByRule .draw) = true)
    (hnoExtraBeg : g.inExtraBeginningPhase = false) :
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
      else g1.chainTask (.driver (.turnStep (.beginStepCont .precombatMain))) := by
  let hdr := s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
  let g0 := g.logMsg hdr
  let msg :=
    if g0.skipsFirstDraw then
      let crRef := if (g0.teamMembers g0.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
      s!"{g0.playerName g0.activePlayer} skips their first draw step ({crRef})"
    else
      s!"{g0.playerName g0.activePlayer} skips their draw step (CR 614.10)"
  have hno0 : g0.inExtraBeginningPhase = false :=
    (bf_inExtraBeginningPhase (logMsg_beginningFields g hdr)).trans hnoExtraBeg
  have hno1 : (g0.logMsg msg).inExtraBeginningPhase = false :=
    (bf_inExtraBeginningPhase (logMsg_beginningFields g0 msg)).trans hno0
  dsimp only [g0, msg, hdr] at hno1
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hskip, hno1]

/-- CR 501.1 / 500.8: Completing `Step.draw` (`advanceAfterStepEnded`) in the
last additional beginning phase (`inExtraBeginningPhase = true`, no pending
extra steps, and `(g.recordPhaseEnded .beginning).pendingExtraBeginningPhases = 0`)
records `phaseEnded .beginning` and chains `.beginStepCont .end` (complementing
`stepTurnMachineWith_advanceAfterStepEnded_extraBeginningDraw_enters_end` in
`RulesEndingPhase.lean`). -/
theorem stepTurnMachineWith_advanceAfterStepEnded_extraBeginningDraw_last_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .draw)
    (hinExtraBeg : g.inExtraBeginningPhase = true)
    (hnoCombatBeg : g.inCombatExtraBeginningPhase = false)
    (hextra : g.pendingExtraSteps = #[])
    (hnoMore : (g.recordPhaseEnded .beginning).pendingExtraBeginningPhases = 0) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .end))) := by
  have hnc : g.nextStepIsExtraCombat = false :=
    nextStepIsExtraCombat_of_beginning g (by rw [hstep]; rfl)
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinExtraBeg, hnoCombatBeg, step_beq_eq_decide_bp, hnc, Step.phase, hnoMore,
    reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.false_or,
    Bool.and_false, Bool.and_self, Nat.lt_irrefl]

/-- CR 501.1 / 500.8 / 500.11 / 614.10: Skipping `Step.draw` during the last
additional beginning phase (`inExtraBeginningPhase = true` and
`pendingExtraBeginningPhases = 0` after `recordPhaseEnded .beginning`) executes
neither a draw nor priority, records `phaseEnded .beginning`, and chains
`.beginStepCont .end` (complementing
`stepTurnMachineWith_beginStepBody_skippedExtraBeginningDraw_enters_end` in
`RulesEndingPhase.lean`). -/
theorem stepTurnMachineWith_beginStepBody_skippedExtraBeginningDraw_last_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hskip :
      let g0 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
      (g0.skipsFirstDraw || g0.skipsStepByRule .draw) = true)
    (hinExtraBeg : g.inExtraBeginningPhase = true)
    (hnoMore :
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
    (bf_inExtraBeginningPhase (logMsg_beginningFields g hdr)).trans hinExtraBeg
  have hin1 : (g0.logMsg msg).inExtraBeginningPhase = true :=
    (bf_inExtraBeginningPhase (logMsg_beginningFields g0 msg)).trans hin0
  dsimp only [g0, msg, hdr] at hin1
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hskip, hin1, hnoMore, Nat.lt_irrefl]

/-- CR 501.1 / 500.8 / 500.10: Entering an upkeep-only additional beginning
phase (`pendingAfterPhaseStack.back? = some .upkeepOnlyBeginning`) records
`phaseBegan .beginning` directly at `beginStep .upkeep` and chains
`.beginStepAfterPhaseBegan .upkeep`. -/
theorem stepTurnMachineWith_beginStep_upkeepOnly_records_phaseBegan_beginning
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hupk : g.pendingAfterPhaseStack.back? = some .upkeepOnlyBeginning) :
    let g0 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none ]
    let g1 := g0.recordPhaseBegan .beginning
    g.stepTurnMachineWith drain (.beginStep .upkeep) =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .upkeep))) := by
  have hcl := clearProposalScopesFuel_preserves_beginningFields g g.tasks.size
  have hstk0 : ((g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]).pendingAfterPhaseStack =
      g.pendingAfterPhaseStack :=
    (changes_beginStep_fields (g.clearProposalScopesFuel g.tasks.size)).2.2.2.2.2.trans hcl.2.2.2.2.1
  have hupk0 : (((g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]).pendingAfterPhaseStack.back? ==
      some .upkeepOnlyBeginning) = true := by
    rw [hstk0, hupk]; rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, step_beq_eq_decide_bp, reduceCtorEq,
    decide_false, decide_true, Bool.false_and, Bool.true_and, isPhaseStartStep_upkeep, hupk0]

/-- CR 501.1 / 500.8 / 500.10: Advancing from `Step.upkeep` in an upkeep-only
additional beginning phase (`inUpkeepOnlyBeginningPhase = true`,
`queuedLinkedExile = #[]`) empties mana pools, records `stepEnded .upkeep`, and
chains `.advanceAfterStepEnded` directly (skipping `Step.draw`). -/
theorem stepTurnMachineWith_advanceStep_upkeepOnly_to_advanceAfterStepEnded
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hinUpk : g.inUpkeepOnlyBeginningPhase = true)
    (hq : g.queuedLinkedExile = #[]) :
    let g1 := g.emptyManaPools
    let g2 := g1.recordStepEnded .upkeep
    g.stepTurnMachineWith drain .advanceStep =
      if g2.over then g2
      else g2.chainTask (.driver (.turnStep .advanceAfterStepEnded)) := by
  have he := emptyManaPools_preserves_beginningFields g false hq
  have hstep1 : g.emptyManaPools.step = .upkeep := he.1.trans hstep
  have hupk1 : g.emptyManaPools.inUpkeepOnlyBeginningPhase = true :=
    he.2.2.2.2.2.2.2.1.trans hinUpk
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1, Step.upkeep_next?]
  simp only [step_beq_eq_decide_bp, hupk1, reduceCtorEq, decide_false, decide_true,
    Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 500.8 / 500.10: Completing an upkeep-only additional beginning
phase when another `.upkeepOnlyBeginning` phase sits atop
`pendingAfterPhaseStack` records `phaseEnded .beginning`, logs the next
upkeep-only beginning phase, and chains `.beginStepCont .upkeep`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_chains_nextUpkeepOnly
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hinUpk : g.inUpkeepOnlyBeginningPhase = true)
    (hextra : g.pendingExtraSteps = #[])
    (hstk : g.pendingAfterPhaseStack.back? = some .upkeepOnlyBeginning) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else (g1.logMsg "An additional beginning phase (upkeep step only) begins (CR 500.8)").chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  have hnc : (g.pendingAfterPhaseStack.back? == some .combat) = false := by rw [hstk]; rfl
  have hnu : (g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning) = true := by rw [hstk]; rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinUpk, step_beq_eq_decide_bp, hnc, hnu, Step.phase,
    reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.false_or, Bool.true_or, Bool.and_false, Bool.and_self]

/-- CR 501.1 / 500.8 / 500.10: Completing an upkeep-only additional beginning
phase when a LIFO `.combat` phase sits atop `pendingAfterPhaseStack` records
`phaseEnded .beginning` and chains `.beginStepCont .beginningOfCombat`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_chains_extraCombat
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hinUpk : g.inUpkeepOnlyBeginningPhase = true)
    (hextra : g.pendingExtraSteps = #[])
    (hstk : g.pendingAfterPhaseStack.back? = some .combat) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .beginningOfCombat))) := by
  have hnc : (g.pendingAfterPhaseStack.back? == some .combat) = true := by rw [hstk]; rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinUpk, step_beq_eq_decide_bp, hnc, Step.phase,
    reduceCtorEq, decide_false, decide_true, Bool.false_and, Bool.false_or, Bool.true_or, Bool.and_self]

/-- CR 501.1 / 500.8 / 500.10: Completing an upkeep-only additional beginning
phase before postcombat main ends (or when an extra postcombat main remains,
with empty `pendingAfterPhaseStack`) records `phaseEnded .beginning` and chains
`.beginStepCont .postcombatMain`. -/
theorem stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_enters_postcombatMain
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hinUpk : g.inUpkeepOnlyBeginningPhase = true)
    (hextra : g.pendingExtraSteps = #[])
    (hstk : g.pendingAfterPhaseStack = #[])
    (hmain :
      (g.recordPhaseEnded .beginning).pendingExtraMainAfterCombat > 0 ∨
      (g.recordPhaseEnded .beginning).firstPostcombatMainEnded = false) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .postcombatMain))) := by
  have hns1 : ((none : Option ExtraAfterPhaseKind) == some .combat) = false := rfl
  have hns2 : ((none : Option ExtraAfterPhaseKind) == some .upkeepOnlyBeginning) = false := rfl
  have hns3 : ((none : Option ExtraAfterPhaseKind) == some .fullBeginning) = false := rfl
  have hcond : (((g.recordPhaseEnded .beginning).pendingExtraMainAfterCombat == 0) &&
      (g.recordPhaseEnded .beginning).firstPostcombatMainEnded) = false := by
    rcases hmain with hpos | hfalse
    · have hne : ((g.recordPhaseEnded .beginning).pendingExtraMainAfterCombat == 0) = false :=
        beq_false_of_ne (Nat.ne_of_gt hpos)
      simp [hne]
    · simp [hfalse]
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinUpk, hstk, step_beq_eq_decide_bp, hns1, hns2, hns3, hcond,
    reduceCtorEq, decide_false, decide_true, Bool.false_or, Bool.and_false, Bool.and_self]

/-- CR 501.1 / 500.8 / 500.10: Completing an upkeep-only additional beginning
phase after postcombat main has already ended (with no pending extra postcombat
main and empty `pendingAfterPhaseStack`) records `phaseEnded .beginning` and
chains `.beginStepCont .end` (complementing
`stepTurnMachineWith_advanceAfterStepEnded_upkeepOnlyBeginning_enters_end` in
`RulesEndingPhase.lean`). -/
theorem stepTurnMachineWith_advanceAfterStepEnded_upkeepOnly_enters_end
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hstep : g.step = .upkeep)
    (hinUpk : g.inUpkeepOnlyBeginningPhase = true)
    (hextra : g.pendingExtraSteps = #[])
    (hstk : g.pendingAfterPhaseStack = #[])
    (hnoMain : (g.recordPhaseEnded .beginning).pendingExtraMainAfterCombat = 0)
    (hpostEnded : (g.recordPhaseEnded .beginning).firstPostcombatMainEnded = true) :
    let g1 := g.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain .advanceAfterStepEnded =
      if g1.over then g1
      else g1.chainTask (.driver (.turnStep (.beginStepCont .end))) := by
  have hns1 : ((none : Option ExtraAfterPhaseKind) == some .combat) = false := rfl
  have hns2 : ((none : Option ExtraAfterPhaseKind) == some .upkeepOnlyBeginning) = false := rfl
  have hns3 : ((none : Option ExtraAfterPhaseKind) == some .fullBeginning) = false := rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hextra, Array.back?_empty,
    hstep, hinUpk, hstk, step_beq_eq_decide_bp, hns1, hns2, hns3, hnoMain, hpostEnded,
    beq_self_eq_true, reduceCtorEq, decide_false, Bool.false_or,
    Bool.and_false, Bool.and_self]

/-! ## Section 7: Single-Step Trampoline Progression & Concrete Two-Player Witnesses -/

private theorem popEmptyTopContinuationFrames_beginningFields_and_players (g : Game) :
    beginningFields g.popEmptyTopContinuationFrames = beginningFields g ∧
    g.popEmptyTopContinuationFrames.players = g.players := by
  unfold popEmptyTopContinuationFrames
  suffices ∀ (k fuel : Nat) (st : Game),
      beginningFields (popEmptyTopContinuationFramesAux k st fuel) = beginningFields st ∧
      (popEmptyTopContinuationFramesAux k st fuel).players = st.players from
    this _ _ g
  intro k fuel
  induction fuel with
  | zero => intro st; exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro st
    unfold popEmptyTopContinuationFramesAux
    split
    · have hchg1 : beginningFields (st.change .popContinuationFrame) = beginningFields st := by
        unfold change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_engine_beginningFields,
            applyEngineChange_beginningFields_of_safe _ .popContinuationFrame _ rfl,
            pushEvent_beginningFields]
      have hchg2 : (st.change .popContinuationFrame).players = st.players := by
        unfold change applyEngineEvent; dsimp only [GameEvent.change]
        rw [applyChange_engine_players_bp]; rfl
      have hrec := ih (st.change .popContinuationFrame)
      exact ⟨hrec.1.trans hchg1, hrec.2.trans hchg2⟩
    · exact ⟨rfl, rfl⟩

private theorem popEmptyTopContinuationFrames_eq_self_of_empty (g : Game)
    (hcont : g.continuations = #[]) :
    g.popEmptyTopContinuationFrames = g := by
  unfold popEmptyTopContinuationFrames popEmptyTopContinuationFramesAux
  simp [hcont]

private theorem change_popTask_beginningFields (g : Game) :
    (g.change .popTask).tasks = g.tasks.pop ∧
    (g.change .popTask).step = g.step ∧
    (g.change .popTask).over = g.over ∧
    (g.change .popTask).pending = g.pending ∧
    (g.change .popTask).activePlayer = g.activePlayer ∧
    (g.change .popTask).players = g.players ∧
    (g.change .popTask).pendingAfterPhaseStack = g.pendingAfterPhaseStack ∧
    (g.change .popTask).pendingExtraSteps = g.pendingExtraSteps ∧
    (g.change .popTask).inExtraBeginningPhase = g.inExtraBeginningPhase ∧
    (g.change .popTask).inUpkeepOnlyBeginningPhase = g.inUpkeepOnlyBeginningPhase := by
  have hbtf : beginningTurnFields (g.change .popTask) = beginningTurnFields g := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_beginningTurnFields]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, beginningTurnFields]
    rfl
  have htasks : (g.change .popTask).tasks = g.tasks.pop := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    have h := applyChange_engine_beginningFields
      (g.pushEvent (GameEvent.engine g.turnNumber .popTask)) .popTask (some g.events.size)
    rw [bf_tasks h]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent]
  have hpl : (g.change .popTask).players = g.players := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players_bp]; rfl
  exact ⟨htasks, btf_step hbtf, btf_over hbtf, btf_pending hbtf, btf_activePlayer hbtf, hpl,
         btf_pendingAfterPhaseStack hbtf, btf_pendingExtraSteps hbtf,
         btf_inExtraBeginningPhase hbtf, btf_inUpkeepOnlyBeginningPhase hbtf⟩

private theorem change_pushTask_beginningFields (g : Game) (frame : TaskFrame) :
    (g.change (.pushTask frame)).tasks = g.tasks.push frame ∧
    (g.change (.pushTask frame)).taskInsertBase = g.taskInsertBase ∧
    (g.change (.pushTask frame)).players = g.players ∧
    (g.change (.pushTask frame)).step = g.step := by
  have hbtf : beginningTurnFields (g.change (.pushTask frame)) = beginningTurnFields g := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_beginningTurnFields]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, beginningTurnFields]
    rfl
  have hbf := applyChange_engine_beginningFields
    (g.pushEvent (GameEvent.engine g.turnNumber (.pushTask frame))) (.pushTask frame) (some g.events.size)
  have htasks : (g.change (.pushTask frame)).tasks = g.tasks.push frame := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [bf_tasks hbf]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent]
  have hbase : (g.change (.pushTask frame)).taskInsertBase = g.taskInsertBase := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [bf_taskInsertBase hbf]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent]
  have hpl : (g.change (.pushTask frame)).players = g.players := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players_bp]; rfl
  exact ⟨htasks, hbase, hpl, btf_step hbtf⟩

private theorem change_insertTask_beginningFields (g : Game) (idx : Nat) (frame : TaskFrame) :
    (g.change (.insertTask idx frame)).tasks =
      g.tasks.extract 0 (min idx g.tasks.size) ++ #[frame] ++
        g.tasks.extract (min idx g.tasks.size) g.tasks.size ∧
    (g.change (.insertTask idx frame)).players = g.players ∧
    (g.change (.insertTask idx frame)).step = g.step := by
  have hbtf : beginningTurnFields (g.change (.insertTask idx frame)) = beginningTurnFields g := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_beginningTurnFields]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, beginningTurnFields]
    rfl
  have hbf := applyChange_engine_beginningFields
    (g.pushEvent (GameEvent.engine g.turnNumber (.insertTask idx frame)))
    (.insertTask idx frame) (some g.events.size)
  have htasks : (g.change (.insertTask idx frame)).tasks =
      g.tasks.extract 0 (min idx g.tasks.size) ++ #[frame] ++
        g.tasks.extract (min idx g.tasks.size) g.tasks.size := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [bf_tasks hbf]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent]
  have hpl : (g.change (.insertTask idx frame)).players = g.players := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_engine_players_bp]; rfl
  exact ⟨htasks, hpl, btf_step hbtf⟩

private theorem chainTask_in_fresh_scope_bp (g : Game) (frame : TaskFrame)
    (hbase : g.taskInsertBase = some g.tasks.size) :
    (g.chainTask frame).tasks = g.tasks.push frame ∧
    (g.chainTask frame).taskInsertBase = g.taskInsertBase ∧
    (g.chainTask frame).players = g.players ∧
    (g.chainTask frame).step = g.step := by
  have hpush : g.chainTask frame = g.change (.pushTask frame) := by
    unfold chainTask
    rw [hbase]
    simp only [Nat.min_self, Nat.lt_irrefl, ↓reduceIte]
  rw [hpush]
  exact change_pushTask_beginningFields g frame

private theorem chainTask_two_in_fresh_scope_bp (g : Game) (f1 f2 : TaskFrame)
    (hbase : g.taskInsertBase = some g.tasks.size) :
    ((g.chainTask f1).chainTask f2).tasks = g.tasks ++ #[f2, f1] ∧
    ((g.chainTask f1).chainTask f2).players = g.players ∧
    ((g.chainTask f1).chainTask f2).step = g.step := by
  have h1 : g.chainTask f1 = g.change (.pushTask f1) := by
    unfold chainTask; rw [hbase]; simp
  have hp1 := change_pushTask_beginningFields g f1
  have hbase1 : (g.change (.pushTask f1)).taskInsertBase = some g.tasks.size :=
    hp1.2.1.trans hbase
  rw [h1]
  unfold chainTask
  rw [hbase1]
  dsimp only
  rw [hp1.1]
  simp only [Array.size_push, Nat.min_eq_left (Nat.le_succ g.tasks.size),
    Nat.lt_succ_self, ↓reduceIte]
  have hi := change_insertTask_beginningFields (g.change (.pushTask f1)) g.tasks.size f2
  refine ⟨?_, hi.2.1.trans hp1.2.2.1, hi.2.2.trans hp1.2.2.2⟩
  rw [hi.1, hp1.1]
  simp only [Array.size_push, Nat.min_eq_left (Nat.le_succ g.tasks.size)]
  have hex1 : (g.tasks.push f1).extract 0 g.tasks.size = g.tasks := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_push_lt hi2]
  have hex2 : (g.tasks.push f1).extract g.tasks.size (g.tasks.size + 1) = #[f1] := by
    apply Array.ext
    · simp
    · intro i hi1 hi2
      have hi0 : i = 0 := by simp at hi2; omega
      subst hi0
      simp only [Array.getElem_extract, Nat.add_zero, Array.getElem_push_eq]
      rfl
  rw [hex1, hex2, Array.append_assoc]
  rfl

private theorem logMsg_players_bp (g : Game) (msg : String) :
    (g.logMsg msg).players = g.players := by
  unfold logMsg change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_engine_players_bp]
  rfl

private theorem newlyDeparted_empty_of_same_players_bp {gBefore g2 : Game}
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

private theorem withFreshTaskScope_unit_eq_bp {gPop gStep : Game} {f : Game → Game}
    (h : f { gPop with taskInsertBase := some gPop.tasks.size } = gStep) :
    gPop.withFreshTaskScope (fun g => (f g, ())) =
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) }, ()) := by
  unfold withFreshTaskScope
  dsimp only
  rw [h]

private theorem stepTrampolineOnceWith_turnStep_core_bp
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
    res.1.step = gStep.step := by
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
  rw [withFreshTaskScope_unit_eq_bp hTaskEq]
  dsimp only
  have hDep :
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players_bp haligned hplEq
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]
  exact ⟨trivial, trivial, trivial⟩

private theorem clearProposalScopesFuel_eq_self_of_no_proposalScope (g : Game) (fuel : Nat)
    (hno : g.tasks.any TaskFrame.isProposalScope = false) :
    g.clearProposalScopesFuel fuel = g := by
  cases fuel with
  | zero => rfl
  | succ n =>
    unfold clearProposalScopesFuel
    simp only [hno, Bool.false_eq_true, ↓reduceIte]

/-- CR 501.1 / 502.4: One trampoline step popping `.beginTurnAfterStartExpiry`
(with no deferred turn-start expiry) schedules `.beginStep .untap` on top of
`.beginStepCont .upkeep` (`baseTasks ++ #[.beginStepCont .upkeep, .beginStep .untap]`),
so untap runs first and upkeep runs immediately afterward. -/
theorem stepTrampolineOnceWith_beginTurnAfterStartExpiry_enters_beginning
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep .beginTurnAfterStartExpiry)))
    (hnoDef :
      let gPop := g.popEmptyTopContinuationFrames.change .popTask
      let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
      (gScoped.isSharedTurnFirstSeat &&
        (gScoped.teamMembers gScoped.activePlayer).any (fun q =>
          gScoped.activeEffects.any (fun (_, s) =>
            s == .lifeCantChange q || s == .protectionFromEverything q ||
              (match s with
               | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r')
               | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == q && r' == q
               | _ => false)))) = false) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks ++
      #[.driver (.turnStep (.beginStepCont .upkeep)),
        .driver (.turnStep (.beginStep .untap))] := by
  have hPopCont := popEmptyTopContinuationFrames_beginningFields_and_players g
  have hPopTask := change_popTask_beginningFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [bf_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((bf_over hPopCont.1).trans hover)
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2
  have hstepEq : gScoped.stepTurnMachineWith drain .beginTurnAfterStartExpiry =
      (gScoped.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) :=
    stepTurnMachineWith_beginTurnAfterStartExpiry_enters_beginning gScoped drain hPopOver hnoDef
  have hch := chainTask_two_in_fresh_scope_bp gScoped
    (.driver (.turnStep (.beginStep .untap)))
    (.driver (.turnStep (.beginStepCont .upkeep))) rfl
  have hcore := stepTrampolineOnceWith_turnStep_core_bp g drain baseTasks .beginTurnAfterStartExpiry
    haligned hover hpend hrand hstop htasks _ hstepEq (hch.2.1.trans hPopPl)
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  change gPop.tasks ++ _ = baseTasks ++ _
  rw [hPopTasks]

/-- CR 501.1: One trampoline step popping `.beginStepCont .upkeep` (from a
non-`endOfCombat` step, such as `.untap`) schedules `.beginStep .upkeep` on top
of `baseTasks`. -/
theorem stepTrampolineOnceWith_beginStepCont_upkeep
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstep : g.step ≠ .endOfCombat)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepCont .upkeep)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStep .upkeep))) := by
  have hPopCont := popEmptyTopContinuationFrames_beginningFields_and_players g
  have hPopTask := change_popTask_beginningFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [bf_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((bf_over hPopCont.1).trans hover)
  have hPopStep : gPop.step ≠ .endOfCombat := by
    rw [show gPop.step = g.step from hPopTask.2.1.trans (bf_step hPopCont.1)]
    exact hstep
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStepCont .upkeep) =
      gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep))) :=
    stepTurnMachineWith_beginStepCont_upkeep_from_nonCombat gScoped drain hPopOver hPopStep
  have hch := chainTask_in_fresh_scope_bp gScoped (.driver (.turnStep (.beginStep .upkeep))) rfl
  have hcore := stepTrampolineOnceWith_turnStep_core_bp g drain baseTasks (.beginStepCont .upkeep)
    haligned hover hpend hrand hstop htasks _ hstepEq (hch.2.2.1.trans hPopPl)
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 501.1 / 503: One trampoline step popping `.beginStep .upkeep` during a
normal or extra full beginning phase (no proposal scopes on `baseTasks`,
`pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning`) schedules
`.beginStepAfterPhaseBegan .upkeep` on top of `baseTasks` without re-recording
`phaseBegan .beginning`. -/
theorem stepTrampolineOnceWith_beginStep_upkeep_no_phaseBegan
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hnoUpk : g.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning)
    (hnoScope : baseTasks.any TaskFrame.isProposalScope = false)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStep .upkeep)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepAfterPhaseBegan .upkeep))) := by
  have hPopCont := popEmptyTopContinuationFrames_beginningFields_and_players g
  have hPopTask := change_popTask_beginningFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [bf_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((bf_over hPopCont.1).trans hover)
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2
  have hPopNoUpk : gScoped.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning := by
    have hstk : gScoped.pendingAfterPhaseStack = g.pendingAfterPhaseStack :=
      hPopTask.2.2.2.2.2.2.1.trans (bf_pendingAfterPhaseStack hPopCont.1)
    rw [hstk]; exact hnoUpk
  have hClr : gScoped.clearProposalScopesFuel gScoped.tasks.size = gScoped :=
    clearProposalScopesFuel_eq_self_of_no_proposalScope gScoped gScoped.tasks.size
      (by change gPop.tasks.any TaskFrame.isProposalScope = false; rw [hPopTasks]; exact hnoScope)
  let g0 := gScoped.changes #[.pending .none, .consecutivePasses 0,
    .cleanupGivesPriority false, .proposedSpell none]
  have hChg := changes_beginStep_fields gScoped
  have h0Over : g0.over = false := hChg.2.2.1.trans hPopOver
  have h0Base : g0.taskInsertBase = some g0.tasks.size := by
    rw [hChg.2.1, hChg.1]
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStep .upkeep) =
      g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .upkeep))) := by
    have h := stepTurnMachineWith_beginStep_upkeep_no_phaseBegan gScoped drain hPopOver hPopNoUpk
    dsimp only at h
    rw [hClr] at h
    dsimp only [g0] at h0Over ⊢
    rw [h0Over] at h
    exact h
  have hch := chainTask_in_fresh_scope_bp g0
    (.driver (.turnStep (.beginStepAfterPhaseBegan .upkeep))) h0Base
  have hcore := stepTrampolineOnceWith_turnStep_core_bp g drain baseTasks (.beginStep .upkeep)
    haligned hover hpend hrand hstop htasks _ hstepEq
    (hch.2.2.1.trans (hChg.2.2.2.1.trans hPopPl))
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  rw [hChg.1]
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 501.1: One trampoline step popping `.beginStepCont .draw` (from a
non-`endOfCombat` step, such as `.upkeep`) schedules `.beginStep .draw` on top
of `baseTasks`. -/
theorem stepTrampolineOnceWith_beginStepCont_draw
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstep : g.step ≠ .endOfCombat)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepCont .draw)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStep .draw))) := by
  have hPopCont := popEmptyTopContinuationFrames_beginningFields_and_players g
  have hPopTask := change_popTask_beginningFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [bf_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((bf_over hPopCont.1).trans hover)
  have hPopStep : gPop.step ≠ .endOfCombat := by
    rw [show gPop.step = g.step from hPopTask.2.1.trans (bf_step hPopCont.1)]
    exact hstep
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStepCont .draw) =
      gScoped.chainTask (.driver (.turnStep (.beginStep .draw))) :=
    stepTurnMachineWith_beginStepCont_draw_from_nonCombat gScoped drain hPopOver hPopStep
  have hch := chainTask_in_fresh_scope_bp gScoped (.driver (.turnStep (.beginStep .draw))) rfl
  have hcore := stepTrampolineOnceWith_turnStep_core_bp g drain baseTasks (.beginStepCont .draw)
    haligned hover hpend hrand hstop htasks _ hstepEq (hch.2.2.1.trans hPopPl)
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 501.1 / 504: One trampoline step popping `.beginStep .draw` (with no
proposal scopes on `baseTasks`) schedules `.beginStepAfterPhaseBegan .draw` on
top of `baseTasks` without re-recording `phaseBegan .beginning`. -/
theorem stepTrampolineOnceWith_beginStep_draw_no_phaseBegan
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hnoScope : baseTasks.any TaskFrame.isProposalScope = false)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStep .draw)))) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))) := by
  have hPopCont := popEmptyTopContinuationFrames_beginningFields_and_players g
  have hPopTask := change_popTask_beginningFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [bf_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((bf_over hPopCont.1).trans hover)
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2
  have hClr : gScoped.clearProposalScopesFuel gScoped.tasks.size = gScoped :=
    clearProposalScopesFuel_eq_self_of_no_proposalScope gScoped gScoped.tasks.size
      (by change gPop.tasks.any TaskFrame.isProposalScope = false; rw [hPopTasks]; exact hnoScope)
  let g0 := gScoped.changes #[.pending .none, .consecutivePasses 0,
    .cleanupGivesPriority false, .proposedSpell none]
  have hChg := changes_beginStep_fields gScoped
  have h0Over : g0.over = false := hChg.2.2.1.trans hPopOver
  have h0Base : g0.taskInsertBase = some g0.tasks.size := by
    rw [hChg.2.1, hChg.1]
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStep .draw) =
      g0.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))) := by
    have h := stepTurnMachineWith_beginStep_draw_no_phaseBegan gScoped drain hPopOver
    dsimp only at h
    rw [hClr] at h
    dsimp only [g0] at h0Over ⊢
    rw [h0Over] at h
    exact h
  have hch := chainTask_in_fresh_scope_bp g0
    (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))) h0Base
  have hcore := stepTrampolineOnceWith_turnStep_core_bp g drain baseTasks (.beginStep .draw)
    haligned hover hpend hrand hstop htasks _ hstepEq
    (hch.2.2.1.trans (hChg.2.2.2.1.trans hPopPl))
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_)⟩
  rw [hChg.1]
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-- CR 501.1 / 103.8 / 500.11: One trampoline step popping
`.beginStepAfterPhaseBegan .draw` when the draw step is skipped preserves `step`
(never setting `step := .draw`) and schedules `.beginStepBody .draw` on top of
`baseTasks`. -/
theorem stepTrampolineOnceWith_beginStepAfterPhaseBegan_draw_skipped
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (haligned : PlayerSeatsAligned g.players)
    (hover : g.over = false)
    (hpend : g.pending = .none)
    (hrand : g.afterRandom = .none)
    (hstop : g.activeStopDepth < g.tasks.size)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))))
    (hskip :
      let gPop := g.popEmptyTopContinuationFrames.change .popTask
      let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
      (gScoped.skipsFirstDraw || gScoped.skipsStepByRule .draw) = true) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .draw))) ∧
    res.1.step = g.step := by
  have hPopCont := popEmptyTopContinuationFrames_beginningFields_and_players g
  have hPopTask := change_popTask_beginningFields g.popEmptyTopContinuationFrames
  let gPop := g.popEmptyTopContinuationFrames.change .popTask
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hPopTasks : gPop.tasks = baseTasks :=
    hPopTask.1.trans (by rw [bf_tasks hPopCont.1, htasks, Array.pop_push])
  have hPopOver : gPop.over = false := hPopTask.2.2.1.trans ((bf_over hPopCont.1).trans hover)
  have hPopStep : gPop.step = g.step := hPopTask.2.1.trans (bf_step hPopCont.1)
  have hPopPl : gPop.players = g.players := hPopTask.2.2.2.2.2.1.trans hPopCont.2
  have hstepEq : gScoped.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .draw) =
      gScoped.chainTask (.driver (.turnStep (.beginStepBody .draw))) :=
    stepTurnMachineWith_beginStepAfterPhaseBegan_draw_skipped gScoped drain hPopOver hskip
  have hch := chainTask_in_fresh_scope_bp gScoped
    (.driver (.turnStep (.beginStepBody .draw))) rfl
  have hcore := stepTrampolineOnceWith_turnStep_core_bp g drain baseTasks
    (.beginStepAfterPhaseBegan .draw) haligned hover hpend hrand hstop htasks _
    hstepEq (hch.2.2.1.trans hPopPl)
  refine ⟨hcore.1, hcore.2.1.trans (hch.1.trans ?_), hcore.2.2.trans (hch.2.2.2.trans hPopStep)⟩
  change gPop.tasks.push _ = baseTasks.push _
  rw [hPopTasks]

/-! ### Concrete Two-Player Non-Vacuity Witnesses (CR 501.1 / 502.4 / 503 / 504 / 103.8a) -/

/-- Minimal clean two-player game positioned at `st` for concrete CR 501.1
beginning-phase witnesses (`turnNum = 2, firstTurn = false` for normal turns,
or `turnNum = 1, firstTurn = true` for CR 103.8a first-turn draw skip). -/
private def beginningWitnessGame (st : Step) (turnNum : Nat := 2)
    (firstTurn : Bool := false) (initTasks : Array TaskFrame := #[]) : Game :=
  { players := #[{ id := ⟨0⟩, name := "Alice", life := 20 },
                 { id := ⟨1⟩, name := "Bob", life := 20 }]
    activePlayer := ⟨0⟩
    priority := ⟨0⟩
    startingPlayer := ⟨0⟩
    turnNumber := turnNum
    isFirstTurn := firstTurn
    step := st
    tasks := initTasks
    regularCombatPending := true }

private theorem beginningWitnessGame_aligned (st : Step) (t : Nat) (ft : Bool)
    (initTasks : Array TaskFrame := #[]) :
    PlayerSeatsAligned (beginningWitnessGame st t ft initTasks).players := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i =>
      have hsz : (beginningWitnessGame st t ft initTasks).players.size = 2 := rfl
      omega

private theorem emptyManaPools_eq_self_of_empty_bp (g : Game) (endingCombat : Bool := false)
    (hemp : g.players.any (fun pl => g.stillInGame pl.id && !pl.manaPool.isEmpty) = false) :
    g.emptyManaPools endingCombat = g := by
  unfold emptyManaPools
  simp [hemp]

private theorem stepTrampolineOnceWith_turnStep_exact_bp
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
    let gPop := g.popEmptyTopContinuationFrames.change .popTask
    g.stepTrampolineOnceWith drain =
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) }, false) := by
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
  rw [withFreshTaskScope_unit_eq_bp hTaskEq]
  dsimp only
  have hDep :
      ({ gStep with taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks gStep.tasks) } : Game).players.foldl
        (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id else acc) #[] = #[] :=
    newlyDeparted_empty_of_same_players_bp haligned hplEq
  rw [hDep]
  simp only [Array.isEmpty_empty, ↓reduceIte]

private theorem beginningWitnessGame_emptyMana (st : Step) (t : Nat) (ft : Bool)
    (initTasks : Array TaskFrame := #[]) :
    (beginningWitnessGame st t ft initTasks).emptyManaPools false =
      beginningWitnessGame st t ft initTasks := by
  apply emptyManaPools_eq_self_of_empty_bp
  rw [← Array.any_toList]
  have hlst : (beginningWitnessGame st t ft initTasks).players.toList =
      [{ id := ⟨0⟩, name := "Alice", life := 20 },
       { id := ⟨1⟩, name := "Bob", life := 20 }] := rfl
  rw [hlst]
  simp only [List.any_cons, List.any_nil, ManaPool.isEmpty, Array.isEmpty_empty,
    Bool.not_true, Bool.and_false, Bool.or_self]

private theorem array_any_const_false {α : Type} (xs : Array α) :
    xs.any (fun _ => false) = false := by
  rw [← Array.any_toList]
  generalize xs.toList = ls
  induction ls with
  | nil => rfl
  | cons _ rest ih => simp only [List.any_cons, Bool.false_or, ih]

private theorem teamMembers_twoPlayer_zero (g : Game)
    (hpl : g.players = #[{ id := ⟨0⟩, name := "Alice", life := 20 },
                         { id := ⟨1⟩, name := "Bob", life := 20 }]) :
    g.teamMembers ⟨0⟩ = #[⟨0⟩] := by
  unfold teamMembers
  have hge : ¬((0 : Nat) ≥ g.players.size) := by rw [hpl]; decide
  have hnoTm : g.players.any (·.teammate.isSome) = false := by
    rw [hpl, ← Array.any_toList]
    have hlst : (#[{ id := ⟨0⟩, name := "Alice", life := 20 },
                   { id := ⟨1⟩, name := "Bob", life := 20 }] : Array Player).toList =
        [{ id := ⟨0⟩, name := "Alice", life := 20 },
         { id := ⟨1⟩, name := "Bob", life := 20 }] := rfl
    rw [hlst]; rfl
  simp only [hge, ↓reduceIte, hnoTm, Bool.not_false]

private theorem areTeammates_twoPlayer_false (g : Game)
    (hpl : g.players = #[{ id := ⟨0⟩, name := "Alice", life := 20 },
                         { id := ⟨1⟩, name := "Bob", life := 20 }]) (a b : PlayerId) :
    g.areTeammates a b = false := by
  unfold areTeammates
  have hnoTm : g.players.any (·.teammate.isSome) = false := by
    rw [hpl, ← Array.any_toList]
    have hlst : (#[{ id := ⟨0⟩, name := "Alice", life := 20 },
                   { id := ⟨1⟩, name := "Bob", life := 20 }] : Array Player).toList =
        [{ id := ⟨0⟩, name := "Alice", life := 20 },
         { id := ⟨1⟩, name := "Bob", life := 20 }] := rfl
    rw [hlst]; rfl
  simp only [hnoTm, Bool.not_false, Bool.or_true, ↓reduceIte]

private theorem skipsFirstDraw_twoPlayer_firstTurn (g : Game)
    (hin : g.inExtraBeginningPhase = false)
    (hinCombat : g.inCombatExtraBeginningPhase = false)
    (hpl : g.players = #[{ id := ⟨0⟩, name := "Alice", life := 20 },
                         { id := ⟨1⟩, name := "Bob", life := 20 }])
    (hap : g.activePlayer = ⟨0⟩)
    (hsp : g.startingPlayer = ⟨0⟩)
    (hft : g.isFirstTurn = true) :
    g.skipsFirstDraw = true := by
  unfold skipsFirstDraw
  simp only [hin, hinCombat, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hap, hsp, hft, beq_self_eq_true]
  have hate : ∀ a b : PlayerId, g.areTeammates a b = false :=
    areTeammates_twoPlayer_false g hpl
  have htc : (g.players.foldl (fun (reps : Array PlayerId) pl =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = 2 := by
    simp only [hate, Bool.or_false]
    rw [hpl, ← Array.foldl_toList]
    have hlst : (#[{ id := ⟨0⟩, name := "Alice", life := 20 },
                   { id := ⟨1⟩, name := "Bob", life := 20 }] : Array Player).toList =
        [{ id := ⟨0⟩, name := "Alice", life := 20 },
         { id := ⟨1⟩, name := "Bob", life := 20 }] := rfl
    rw [hlst]
    simp only [List.foldl_cons, List.foldl_nil, Array.any_empty, Bool.false_eq_true, ↓reduceIte]
    have hne : ((#[].push (⟨0⟩ : PlayerId)).any (fun a => a == (⟨1⟩ : PlayerId))) = false := by
      rw [← Array.any_toList]
      have h1 : (#[].push (⟨0⟩ : PlayerId)).toList = [⟨0⟩] := rfl
      rw [h1]
      rfl
    rw [hne]
    rfl
  have hsz : g.players.size = 2 := by rw [hpl]; rfl
  rw [dite_eq_left htc]
  simp only [hsz, show ¬(2 > 2) by decide, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Abstract clean two-player witness invariants, keeping concrete `Game`
literals out of `whnf` during trampoline unification. -/
private structure BeginningWitnessInv (g : Game) : Prop where
  over : g.over = false
  pending : g.pending = .none
  continuations : g.continuations = #[]
  taskStopDepths : g.taskStopDepths = #[]
  activeEffects : g.activeEffects = #[]
  pendingAfterPhaseStack : g.pendingAfterPhaseStack = #[]
  players : g.players = #[{ id := ⟨0⟩, name := "Alice", life := 20 },
                          { id := ⟨1⟩, name := "Bob", life := 20 }]
  activePlayer : g.activePlayer = ⟨0⟩
  startingPlayer : g.startingPlayer = ⟨0⟩
  inExtraBeginningPhase : g.inExtraBeginningPhase = false
  inCombatExtraBeginningPhase : g.inCombatExtraBeginningPhase = false

private theorem BeginningWitnessInv.aligned {g : Game} (hw : BeginningWitnessInv g) :
    PlayerSeatsAligned g.players := by
  rw [hw.players]
  exact beginningWitnessGame_aligned .untap 2 false

private theorem BeginningWitnessInv.afterRandom_none {g : Game} (hw : BeginningWitnessInv g) :
    g.afterRandom = .none := by
  unfold Game.afterRandom topFrame; rw [hw.continuations]; rfl

private theorem BeginningWitnessInv.activeStopDepth_zero {g : Game} (hw : BeginningWitnessInv g) :
    g.activeStopDepth = 0 := by
  unfold Game.activeStopDepth; rw [hw.taskStopDepths]; rfl

private theorem beginningWitnessGame_inv (st : Step) (t : Nat := 2)
    (ft : Bool := false) (initTasks : Array TaskFrame := #[]) :
    BeginningWitnessInv (beginningWitnessGame st t ft initTasks) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem turnStart_schedules_untap_then_upkeep_abstract (g0 : Game)
    (drain : TrampolineDrain) (hw : BeginningWitnessInv g0)
    (htasks : g0.tasks = #[.driver (.turnStep .beginTurnAfterStartExpiry)]) :
    let res := g0.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = #[.driver (.turnStep (.beginStepCont .upkeep)),
                    .driver (.turnStep (.beginStep .untap))] ∧
    (g0.record (GameEvent.stepped g0.turnNumber .untap g0.activePlayer)).step = .untap ∧
    (g0.record (GameEvent.stepped g0.turnNumber .untap g0.activePlayer)).step.phase = .beginning := by
  have hnoDef :
      let gPop := g0.popEmptyTopContinuationFrames.change .popTask
      let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
      (gScoped.isSharedTurnFirstSeat &&
        (gScoped.teamMembers gScoped.activePlayer).any (fun q =>
          gScoped.activeEffects.any (fun (_, s) =>
            s == .lifeCantChange q || s == .protectionFromEverything q ||
              (match s with
               | .playerRule r (.protectionFrom _ _ _) (.untilNextTurnOf r')
               | .playerRule r (.hexproof _ _ _) (.untilNextTurnOf r') => r == q && r' == q
               | _ => false)))) = false := by
    have hpop : g0.popEmptyTopContinuationFrames = g0 :=
      popEmptyTopContinuationFrames_eq_self_of_empty g0 hw.continuations
    have hae : (g0.change .popTask).activeEffects = #[] := by
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.activeEffects) (fun _ _ _ _ _ _ => rfl)]
      exact hw.activeEffects
    dsimp only
    rw [hpop]
    generalize g0.change .popTask = gPop at hae ⊢
    change (({ gPop with taskInsertBase := some gPop.tasks.size } : Game).isSharedTurnFirstSeat &&
      (({ gPop with taskInsertBase := some gPop.tasks.size } : Game).teamMembers _).any
        (fun q => gPop.activeEffects.any _)) = false
    rw [hae]
    simp only [Array.any_empty, array_any_const_false, Bool.and_false]
  have hstop : g0.activeStopDepth < g0.tasks.size := by
    rw [hw.activeStopDepth_zero, htasks]; decide
  have htr := stepTrampolineOnceWith_beginTurnAfterStartExpiry_enters_beginning
    g0 drain #[] hw.aligned hw.over hw.pending hw.afterRandom_none hstop htasks hnoDef
  have hrec := record_stepBegan_untap_sets_step_and_phase g0 g0.activePlayer
  exact ⟨htr.1, htr.2, hrec.1, hrec.2.1⟩

/-- CR 501.1 / 502.4 Concrete Witness 1 (Turn Start Schedules Untap Then Upkeep):
Starting at `.beginTurnAfterStartExpiry` on `beginningWitnessGame .cleanup`,
`stepTrampolineOnceWith` schedules `#[.beginStepCont .upkeep, .beginStep .untap]`
on `tasks` (untap at the top of the LIFO stack, upkeep immediately below it),
and recording `stepBegan .untap` lands in `Step.untap` (`step.phase = .beginning`). -/
theorem concrete_beginning_phase_turnStart_schedules_untap_then_upkeep
    (drain : TrampolineDrain) :
    let g0 := beginningWitnessGame .cleanup 2 false
      #[.driver (.turnStep .beginTurnAfterStartExpiry)]
    let res := g0.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = #[.driver (.turnStep (.beginStepCont .upkeep)),
                    .driver (.turnStep (.beginStep .untap))] ∧
    (g0.record (GameEvent.stepped g0.turnNumber .untap g0.activePlayer)).step = .untap ∧
    (g0.record (GameEvent.stepped g0.turnNumber .untap g0.activePlayer)).step.phase = .beginning :=
  turnStart_schedules_untap_then_upkeep_abstract
    (beginningWitnessGame .cleanup 2 false #[.driver (.turnStep .beginTurnAfterStartExpiry)])
    drain
    (beginningWitnessGame_inv .cleanup 2 false #[.driver (.turnStep .beginTurnAfterStartExpiry)])
    rfl

private theorem untap_to_upkeep_abstract (g0 g1 : Game) (drain : TrampolineDrain)
    (hw0 : BeginningWitnessInv g0) (hstep0 : g0.step = .untap)
    (hw1 : BeginningWitnessInv g1) (hstep1 : g1.step ≠ .endOfCombat)
    (htasks1 : g1.tasks = #[.driver (.turnStep (.beginStepCont .upkeep))]) :
    let res1 := g1.stepTrampolineOnceWith drain
    let res2 := res1.1.stepTrampolineOnceWith drain
    g0.step.phase = .beginning ∧
    g0.stepTurnMachineWith drain .recordUntapStepEnded = g0.recordStepEnded .untap ∧
    res1.2 = false ∧
    res1.1.tasks = #[.driver (.turnStep (.beginStep .upkeep))] ∧
    res2.2 = false ∧
    res2.1.tasks = #[.driver (.turnStep (.beginStepAfterPhaseBegan .upkeep))] ∧
    (g0.record (GameEvent.stepped g0.turnNumber .upkeep g0.activePlayer)).step = .upkeep ∧
    (g0.record (GameEvent.stepped g0.turnNumber .upkeep g0.activePlayer)).step.phase = .beginning := by
  have hend := stepTurnMachineWith_recordUntapStepEnded_ends_untap_only g0 drain hw0.over
  have h1Pop : g1.popEmptyTopContinuationFrames = g1 :=
    popEmptyTopContinuationFrames_eq_self_of_empty g1 hw1.continuations
  obtain ⟨gPop, hgPop⟩ : ∃ x, g1.change .popTask = x := ⟨_, rfl⟩
  have hPopF := change_popTask_beginningFields g1
  rw [hgPop] at hPopF
  have hPopTasks : gPop.tasks = #[] := by rw [hPopF.1, htasks1]; rfl
  have hPopCont : gPop.continuations = #[] := by
    rw [← hgPop]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_bp (·.continuations) (fun _ _ _ _ _ _ => rfl)]
    exact hw1.continuations
  have hPopTsd : gPop.taskStopDepths = #[] := by
    rw [← hgPop]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_bp (·.taskStopDepths) (fun _ _ _ _ _ _ => rfl)]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent,
      hw1.taskStopDepths, Array.map_empty]
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hStep1 : gScoped.stepTurnMachineWith drain (.beginStepCont .upkeep) =
      gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep))) :=
    stepTurnMachineWith_beginStepCont_upkeep_from_nonCombat gScoped drain
      (hPopF.2.2.1.trans hw1.over) (by change gPop.step ≠ .endOfCombat; rw [hPopF.2.1]; exact hstep1)
  have hch1 := chainTask_in_fresh_scope_bp gScoped (.driver (.turnStep (.beginStep .upkeep))) rfl
  have hstop1 : g1.activeStopDepth < g1.tasks.size := by rw [hw1.activeStopDepth_zero, htasks1]; decide
  have hres1 : g1.stepTrampolineOnceWith drain =
      ({ gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            (gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep)))).tasks) }, false) := by
    have he := stepTrampolineOnceWith_turnStep_exact_bp g1 drain #[] (.beginStepCont .upkeep)
      hw1.aligned hw1.over hw1.pending hw1.afterRandom_none hstop1 htasks1
      (gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep))))
      (by dsimp only; rw [h1Pop, hgPop]; exact hStep1)
      (hch1.2.2.1.trans hPopF.2.2.2.2.2.1)
    dsimp only at he
    rw [h1Pop, hgPop] at he
    exact he
  let gMid := (g1.stepTrampolineOnceWith drain).1
  have hMidTasks : gMid.tasks = #[.driver (.turnStep (.beginStep .upkeep))] := by
    dsimp only [gMid]; rw [hres1]; exact hch1.1.trans (by change gPop.tasks.push _ = _; rw [hPopTasks]; rfl)
  have hMidPl : gMid.players = g1.players := by
    dsimp only [gMid]; rw [hres1]; exact hch1.2.2.1.trans hPopF.2.2.2.2.2.1
  have hct1 := chainTask_beginningTurnFields gScoped (.driver (.turnStep (.beginStep .upkeep)))
  have hMidOver : gMid.over = false := by
    dsimp only [gMid]; rw [hres1]; exact (btf_over hct1).trans (hPopF.2.2.1.trans hw1.over)
  have hMidPend : gMid.pending = .none := by
    dsimp only [gMid]; rw [hres1]; exact (btf_pending hct1).trans (hPopF.2.2.2.1.trans hw1.pending)
  have hMidNoUpk : gMid.pendingAfterPhaseStack.back? ≠ some .upkeepOnlyBeginning := by
    have hstk : gMid.pendingAfterPhaseStack = #[] := by
      dsimp only [gMid]; rw [hres1]
      exact (btf_pendingAfterPhaseStack hct1).trans (hPopF.2.2.2.2.2.2.1.trans hw1.pendingAfterPhaseStack)
    rw [hstk]; decide
  have hpush1 : gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep))) =
      gScoped.change (.pushTask (.driver (.turnStep (.beginStep .upkeep)))) := by
    unfold chainTask; simp only [gScoped, Nat.min_self, Nat.lt_irrefl, ↓reduceIte]
  have hMidRand : gMid.afterRandom = .none := by
    have hcont : gMid.continuations = #[] := by
      dsimp only [gMid]; rw [hres1]
      change (gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep)))).continuations = #[]
      rw [hpush1]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.continuations) (fun _ _ _ _ _ _ => rfl)]
      exact hPopCont
    unfold Game.afterRandom topFrame; rw [hcont]; rfl
  have hMidStop : gMid.activeStopDepth < gMid.tasks.size := by
    have htsd : gMid.taskStopDepths = #[] := by
      dsimp only [gMid]; rw [hres1]
      change (gScoped.chainTask (.driver (.turnStep (.beginStep .upkeep)))).taskStopDepths = #[]
      rw [hpush1]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.taskStopDepths) (fun _ _ _ _ _ _ => rfl)]
      exact hPopTsd
    have hsd : gMid.activeStopDepth = 0 := by unfold Game.activeStopDepth; rw [htsd]; rfl
    rw [hsd, hMidTasks]; decide
  have hMidAligned : PlayerSeatsAligned gMid.players := by
    rw [hMidPl]; exact hw1.aligned
  have htr2 := stepTrampolineOnceWith_beginStep_upkeep_no_phaseBegan
    gMid drain #[] hMidAligned hMidOver hMidPend hMidRand hMidNoUpk Array.any_empty hMidStop hMidTasks
  have hrec := record_stepBegan_upkeep_sets_step_and_phase g0 g0.activePlayer
  exact ⟨by rw [hstep0]; rfl, hend, by rw [hres1], hMidTasks, htr2.1, htr2.2, hrec.1, hrec.2.1⟩

/-- CR 501.1 Concrete Witness 2 (Untap → Upkeep): On `beginningWitnessGame .untap`,
ending untap (`recordUntapStepEnded`) records `stepEnded .untap` without ending
`Phase.beginning`; stepping `.beginStepCont .upkeep` then `.beginStep .upkeep`
on the trampoline schedules `.beginStepAfterPhaseBegan .upkeep` without
re-recording `phaseBegan .beginning`; and recording `stepBegan .upkeep` lands in
`Step.upkeep` (`step.phase = .beginning`). -/
theorem concrete_beginning_phase_untap_to_upkeep (drain : TrampolineDrain) :
    let g0 := beginningWitnessGame .untap
    let g1 := beginningWitnessGame .untap 2 false #[.driver (.turnStep (.beginStepCont .upkeep))]
    let res1 := g1.stepTrampolineOnceWith drain
    let res2 := res1.1.stepTrampolineOnceWith drain
    g0.step.phase = .beginning ∧
    g0.stepTurnMachineWith drain .recordUntapStepEnded = g0.recordStepEnded .untap ∧
    res1.2 = false ∧
    res1.1.tasks = #[.driver (.turnStep (.beginStep .upkeep))] ∧
    res2.2 = false ∧
    res2.1.tasks = #[.driver (.turnStep (.beginStepAfterPhaseBegan .upkeep))] ∧
    (g0.record (GameEvent.stepped g0.turnNumber .upkeep g0.activePlayer)).step = .upkeep ∧
    (g0.record (GameEvent.stepped g0.turnNumber .upkeep g0.activePlayer)).step.phase = .beginning :=
  untap_to_upkeep_abstract
    (beginningWitnessGame .untap)
    (beginningWitnessGame .untap 2 false #[.driver (.turnStep (.beginStepCont .upkeep))])
    drain
    (beginningWitnessGame_inv .untap) rfl
    (beginningWitnessGame_inv .untap 2 false #[.driver (.turnStep (.beginStepCont .upkeep))])
    (by decide) rfl

private theorem upkeep_to_draw_abstract (g0 g1 : Game) (drain : TrampolineDrain)
    (hw0 : BeginningWitnessInv g0) (hstep0 : g0.step = .upkeep)
    (hnoUpk0 : g0.inUpkeepOnlyBeginningPhase = false)
    (hextra0 : g0.pendingExtraSteps = #[])
    (hq0 : g0.queuedLinkedExile = #[])
    (hemp0 : g0.emptyManaPools false = g0)
    (hw1 : BeginningWitnessInv g1) (hstep1 : g1.step ≠ .endOfCombat)
    (htasks1 : g1.tasks = #[.driver (.turnStep (.beginStepCont .draw))]) :
    let res1 := g1.stepTrampolineOnceWith drain
    let res2 := res1.1.stepTrampolineOnceWith drain
    g0.step.phase = .beginning ∧
    g0.stepTurnMachineWith drain .advanceStep =
      (if (g0.recordStepEnded .upkeep).over then g0.recordStepEnded .upkeep
       else (g0.recordStepEnded .upkeep).chainTask (.driver (.turnStep (.beginStepCont .draw)))) ∧
    res1.2 = false ∧
    res1.1.tasks = #[.driver (.turnStep (.beginStep .draw))] ∧
    res2.2 = false ∧
    res2.1.tasks = #[.driver (.turnStep (.beginStepAfterPhaseBegan .draw))] ∧
    (g0.record (GameEvent.stepped g0.turnNumber .draw g0.activePlayer)).step = .draw ∧
    (g0.record (GameEvent.stepped g0.turnNumber .draw g0.activePlayer)).step.phase = .beginning := by
  have hadv := stepTurnMachineWith_advanceStep_upkeep_chains_draw
    g0 drain hw0.over hstep0 hnoUpk0 hextra0 hq0
  dsimp only at hadv
  rw [hemp0] at hadv
  have h1Pop : g1.popEmptyTopContinuationFrames = g1 :=
    popEmptyTopContinuationFrames_eq_self_of_empty g1 hw1.continuations
  obtain ⟨gPop, hgPop⟩ : ∃ x, g1.change .popTask = x := ⟨_, rfl⟩
  have hPopF := change_popTask_beginningFields g1
  rw [hgPop] at hPopF
  have hPopTasks : gPop.tasks = #[] := by rw [hPopF.1, htasks1]; rfl
  have hPopCont : gPop.continuations = #[] := by
    rw [← hgPop]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_bp (·.continuations) (fun _ _ _ _ _ _ => rfl)]
    exact hw1.continuations
  have hPopTsd : gPop.taskStopDepths = #[] := by
    rw [← hgPop]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_bp (·.taskStopDepths) (fun _ _ _ _ _ _ => rfl)]
    simp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent,
      hw1.taskStopDepths, Array.map_empty]
  let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
  have hStep1 : gScoped.stepTurnMachineWith drain (.beginStepCont .draw) =
      gScoped.chainTask (.driver (.turnStep (.beginStep .draw))) :=
    stepTurnMachineWith_beginStepCont_draw_from_nonCombat gScoped drain
      (hPopF.2.2.1.trans hw1.over) (by change gPop.step ≠ .endOfCombat; rw [hPopF.2.1]; exact hstep1)
  have hch1 := chainTask_in_fresh_scope_bp gScoped (.driver (.turnStep (.beginStep .draw))) rfl
  have hstop1 : g1.activeStopDepth < g1.tasks.size := by rw [hw1.activeStopDepth_zero, htasks1]; decide
  have hres1 : g1.stepTrampolineOnceWith drain =
      ({ gScoped.chainTask (.driver (.turnStep (.beginStep .draw))) with
          taskInsertBase := gPop.taskInsertBase.map (remapTaskInsertBase gPop.tasks
            (gScoped.chainTask (.driver (.turnStep (.beginStep .draw)))).tasks) }, false) := by
    have he := stepTrampolineOnceWith_turnStep_exact_bp g1 drain #[] (.beginStepCont .draw)
      hw1.aligned hw1.over hw1.pending hw1.afterRandom_none hstop1 htasks1
      (gScoped.chainTask (.driver (.turnStep (.beginStep .draw))))
      (by dsimp only; rw [h1Pop, hgPop]; exact hStep1)
      (hch1.2.2.1.trans hPopF.2.2.2.2.2.1)
    dsimp only at he
    rw [h1Pop, hgPop] at he
    exact he
  let gMid := (g1.stepTrampolineOnceWith drain).1
  have hMidTasks : gMid.tasks = #[.driver (.turnStep (.beginStep .draw))] := by
    dsimp only [gMid]; rw [hres1]; exact hch1.1.trans (by change gPop.tasks.push _ = _; rw [hPopTasks]; rfl)
  have hMidPl : gMid.players = g1.players := by
    dsimp only [gMid]; rw [hres1]; exact hch1.2.2.1.trans hPopF.2.2.2.2.2.1
  have hct1 := chainTask_beginningTurnFields gScoped (.driver (.turnStep (.beginStep .draw)))
  have hMidOver : gMid.over = false := by
    dsimp only [gMid]; rw [hres1]; exact (btf_over hct1).trans (hPopF.2.2.1.trans hw1.over)
  have hMidPend : gMid.pending = .none := by
    dsimp only [gMid]; rw [hres1]; exact (btf_pending hct1).trans (hPopF.2.2.2.1.trans hw1.pending)
  have hpush1 : gScoped.chainTask (.driver (.turnStep (.beginStep .draw))) =
      gScoped.change (.pushTask (.driver (.turnStep (.beginStep .draw)))) := by
    unfold chainTask; simp only [gScoped, Nat.min_self, Nat.lt_irrefl, ↓reduceIte]
  have hMidRand : gMid.afterRandom = .none := by
    have hcont : gMid.continuations = #[] := by
      dsimp only [gMid]; rw [hres1]
      change (gScoped.chainTask (.driver (.turnStep (.beginStep .draw)))).continuations = #[]
      rw [hpush1]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.continuations) (fun _ _ _ _ _ _ => rfl)]
      exact hPopCont
    unfold Game.afterRandom topFrame; rw [hcont]; rfl
  have hMidStop : gMid.activeStopDepth < gMid.tasks.size := by
    have htsd : gMid.taskStopDepths = #[] := by
      dsimp only [gMid]; rw [hres1]
      change (gScoped.chainTask (.driver (.turnStep (.beginStep .draw)))).taskStopDepths = #[]
      rw [hpush1]; unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.taskStopDepths) (fun _ _ _ _ _ _ => rfl)]
      exact hPopTsd
    have hsd : gMid.activeStopDepth = 0 := by unfold Game.activeStopDepth; rw [htsd]; rfl
    rw [hsd, hMidTasks]; decide
  have hMidAligned : PlayerSeatsAligned gMid.players := by
    rw [hMidPl]; exact hw1.aligned
  have htr2 := stepTrampolineOnceWith_beginStep_draw_no_phaseBegan
    gMid drain #[] hMidAligned hMidOver hMidPend hMidRand Array.any_empty hMidStop hMidTasks
  have hrec := record_stepBegan_draw_sets_step_and_phase g0 g0.activePlayer
  exact ⟨by rw [hstep0]; rfl, hadv, by rw [hres1], hMidTasks, htr2.1, htr2.2, hrec.1, hrec.2.1⟩

/-- CR 501.1 Concrete Witness 3 (Upkeep → Draw): On `beginningWitnessGame .upkeep`,
advancing from `Step.upkeep` records `stepEnded .upkeep` and chains
`.beginStepCont .draw` directly (staying inside `Phase.beginning`); stepping
`.beginStepCont .draw` then `.beginStep .draw` on the trampoline schedules
`.beginStepAfterPhaseBegan .draw` without re-recording `phaseBegan .beginning`;
and recording `stepBegan .draw` lands in `Step.draw` (`step.phase = .beginning`). -/
theorem concrete_beginning_phase_upkeep_to_draw (drain : TrampolineDrain) :
    let g0 := beginningWitnessGame .upkeep
    let g1 := beginningWitnessGame .upkeep 2 false #[.driver (.turnStep (.beginStepCont .draw))]
    let res1 := g1.stepTrampolineOnceWith drain
    let res2 := res1.1.stepTrampolineOnceWith drain
    g0.step.phase = .beginning ∧
    g0.stepTurnMachineWith drain .advanceStep =
      (if (g0.recordStepEnded .upkeep).over then g0.recordStepEnded .upkeep
       else (g0.recordStepEnded .upkeep).chainTask (.driver (.turnStep (.beginStepCont .draw)))) ∧
    res1.2 = false ∧
    res1.1.tasks = #[.driver (.turnStep (.beginStep .draw))] ∧
    res2.2 = false ∧
    res2.1.tasks = #[.driver (.turnStep (.beginStepAfterPhaseBegan .draw))] ∧
    (g0.record (GameEvent.stepped g0.turnNumber .draw g0.activePlayer)).step = .draw ∧
    (g0.record (GameEvent.stepped g0.turnNumber .draw g0.activePlayer)).step.phase = .beginning :=
  upkeep_to_draw_abstract
    (beginningWitnessGame .upkeep)
    (beginningWitnessGame .upkeep 2 false #[.driver (.turnStep (.beginStepCont .draw))])
    drain
    (beginningWitnessGame_inv .upkeep) rfl rfl rfl rfl
    (beginningWitnessGame_emptyMana .upkeep 2 false)
    (beginningWitnessGame_inv .upkeep 2 false #[.driver (.turnStep (.beginStepCont .draw))])
    (by decide) rfl

/-- CR 501.1 Concrete Witness 4 (Draw → Precombat Main): On
`beginningWitnessGame .draw` (turn 2), advancing from `Step.draw` records
`stepEnded .draw` and chains `.advanceAfterStepEnded`, which records
`phaseEnded .beginning` and chains `.beginStepCont .precombatMain`. -/
theorem concrete_beginning_phase_draw_to_precombatMain (drain : TrampolineDrain) :
    let g0 := beginningWitnessGame .draw
    g0.step.phase = .beginning ∧
    g0.stepTurnMachineWith drain .advanceStep =
      (if (g0.recordStepEnded .draw).over then g0.recordStepEnded .draw
       else (g0.recordStepEnded .draw).chainTask (.driver (.turnStep .advanceAfterStepEnded))) ∧
    g0.stepTurnMachineWith drain .advanceAfterStepEnded =
      (if (g0.recordPhaseEnded .beginning).over then g0.recordPhaseEnded .beginning
       else (g0.recordPhaseEnded .beginning).chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) := by
  dsimp only
  let g0 := beginningWitnessGame .draw
  have hadv := stepTurnMachineWith_advanceStep_draw_to_advanceAfterStepEnded g0 drain rfl rfl rfl rfl
  dsimp only at hadv
  rw [beginningWitnessGame_emptyMana .draw 2 false] at hadv
  have hafter := stepTurnMachineWith_advanceAfterStepEnded_draw_normal_enters_precombatMain
    g0 drain rfl rfl rfl rfl rfl
  exact ⟨rfl, hadv, hafter⟩

private theorem firstTurn_skips_draw_abstract (g0 gTask : Game) (drain : TrampolineDrain)
    (hw0 : BeginningWitnessInv g0) (hft0 : g0.isFirstTurn = true)
    (hwT : BeginningWitnessInv gTask) (hftT : gTask.isFirstTurn = true)
    (hstepT : gTask.step = .upkeep)
    (htasksT : gTask.tasks = #[.driver (.turnStep (.beginStepAfterPhaseBegan .draw))]) :
    let res := gTask.stepTrampolineOnceWith drain
    g0.skipsFirstDraw = true ∧
    res.2 = false ∧
    res.1.tasks = #[.driver (.turnStep (.beginStepBody .draw))] ∧
    res.1.step = .upkeep ∧
    let gHdr := g0.logMsg s!"— Turn {g0.turnNumber}, {g0.playerName g0.activePlayer}: {Step.draw} —"
    let msg := s!"{gHdr.playerName gHdr.activePlayer} skips their first draw step (CR 103.8a)"
    let gEnd := (gHdr.logMsg msg).recordPhaseEnded .beginning
    g0.stepTurnMachineWith drain (.beginStepBody .draw) =
      (if gEnd.over then gEnd
       else gEnd.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) := by
  have hsk0 : g0.skipsFirstDraw = true :=
    skipsFirstDraw_twoPlayer_firstTurn g0 hw0.inExtraBeginningPhase hw0.inCombatExtraBeginningPhase hw0.players
      hw0.activePlayer hw0.startingPlayer hft0
  have hskScoped :
      let gPop := gTask.popEmptyTopContinuationFrames.change .popTask
      let gScoped : Game := { gPop with taskInsertBase := some gPop.tasks.size }
      (gScoped.skipsFirstDraw || gScoped.skipsStepByRule .draw) = true := by
    have hpop : gTask.popEmptyTopContinuationFrames = gTask :=
      popEmptyTopContinuationFrames_eq_self_of_empty gTask hwT.continuations
    have hF := change_popTask_beginningFields gTask
    have hsp : (gTask.change .popTask).startingPlayer = ⟨0⟩ := by
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.startingPlayer) (fun _ _ _ _ _ _ => rfl)]
      exact hwT.startingPlayer
    have hft : (gTask.change .popTask).isFirstTurn = true := by
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.isFirstTurn) (fun _ _ _ _ _ _ => rfl)]
      exact hftT
    have hcb : (gTask.change .popTask).inCombatExtraBeginningPhase = false := by
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_bp (·.inCombatExtraBeginningPhase) (fun _ _ _ _ _ _ => rfl)]
      exact hwT.inCombatExtraBeginningPhase
    dsimp only
    rw [hpop]
    have hsf : ({ gTask.change .popTask with
        taskInsertBase := some (gTask.change .popTask).tasks.size } : Game).skipsFirstDraw = true :=
      skipsFirstDraw_twoPlayer_firstTurn _
        (hF.2.2.2.2.2.2.2.2.1.trans hwT.inExtraBeginningPhase)
        hcb
        (hF.2.2.2.2.2.1.trans hwT.players)
        (hF.2.2.2.2.1.trans hwT.activePlayer)
        hsp hft
    rw [hsf]; rfl
  have hstop : gTask.activeStopDepth < gTask.tasks.size := by
    rw [hwT.activeStopDepth_zero, htasksT]; decide
  have htr := stepTrampolineOnceWith_beginStepAfterPhaseBegan_draw_skipped
    gTask drain #[] hwT.aligned hwT.over hwT.pending hwT.afterRandom_none hstop htasksT hskScoped
  let hdr := s!"— Turn {g0.turnNumber}, {g0.playerName g0.activePlayer}: {Step.draw} —"
  have hhdrPl : (g0.logMsg hdr).players = #[{ id := ⟨0⟩, name := "Alice", life := 20 },
                                            { id := ⟨1⟩, name := "Bob", life := 20 }] :=
    (logMsg_players_bp g0 hdr).trans hw0.players
  have hhdrAp : (g0.logMsg hdr).activePlayer = ⟨0⟩ :=
    (bf_activePlayer (logMsg_beginningFields g0 hdr)).trans hw0.activePlayer
  have hhdrIn : (g0.logMsg hdr).inExtraBeginningPhase = false :=
    (bf_inExtraBeginningPhase (logMsg_beginningFields g0 hdr)).trans hw0.inExtraBeginningPhase
  have hhdrCb : (g0.logMsg hdr).inCombatExtraBeginningPhase = false :=
    (bf_inCombatExtraBeginningPhase (logMsg_beginningFields g0 hdr)).trans hw0.inCombatExtraBeginningPhase
  have hhdrSp : (g0.logMsg hdr).startingPlayer = ⟨0⟩ := by
    unfold logMsg change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_bp (·.startingPlayer) (fun _ _ _ _ _ _ => rfl)]
    exact hw0.startingPlayer
  have hhdrFt : (g0.logMsg hdr).isFirstTurn = true := by
    unfold logMsg change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_bp (·.isFirstTurn) (fun _ _ _ _ _ _ => rfl)]
    exact hft0
  have hhdrSk : (g0.logMsg hdr).skipsFirstDraw = true :=
    skipsFirstDraw_twoPlayer_firstTurn (g0.logMsg hdr) hhdrIn hhdrCb hhdrPl hhdrAp hhdrSp hhdrFt
  have htm : ((g0.logMsg hdr).teamMembers (g0.logMsg hdr).activePlayer).size = 1 := by
    rw [hhdrAp, teamMembers_twoPlayer_zero (g0.logMsg hdr) hhdrPl]; rfl
  have hbody := stepTurnMachineWith_beginStepBody_draw_skipped_normal_exits_to_precombatMain
    g0 drain hw0.over (by change ((g0.logMsg hdr).skipsFirstDraw || _) = true; rw [hhdrSk]; rfl)
    hw0.inExtraBeginningPhase
  dsimp only at hbody
  change g0.stepTurnMachineWith drain (.beginStepBody .draw) = _ at hbody
  rw [hhdrSk, htm] at hbody
  simp only [↓reduceIte, show ¬(1 > 1) by decide] at hbody
  have hmsg :
      toString ((g0.logMsg hdr).playerName (g0.logMsg hdr).activePlayer) ++
        toString " skips their first draw step (" ++ toString "CR 103.8a" ++ toString ")" =
      toString ((g0.logMsg hdr).playerName (g0.logMsg hdr).activePlayer) ++
        toString " skips their first draw step (CR 103.8a)" := by
    simp only [String.append_assoc]; rfl
  rw [hmsg] at hbody
  exact ⟨hsk0, htr.1, htr.2.1, htr.2.2.trans hstepT, hbody⟩

/-- CR 501.1 / 103.8a Concrete Witness 5 (First-Turn Skipped Draw Exits
`Phase.beginning` to Precombat Main): On turn 1 (`isFirstTurn = true`) of a
two-player game with Alice as starting and active player, `skipsFirstDraw = true`,
`.beginStepAfterPhaseBegan .draw` on the trampoline skips `stepBegan .draw`
(preserving `step = .upkeep`) and schedules `.beginStepBody .draw`, and
`.beginStepBody .draw` records `phaseEnded .beginning` and chains
`.beginStepCont .precombatMain`. -/
theorem concrete_beginning_phase_firstTurn_skips_draw_to_precombatMain
    (drain : TrampolineDrain) :
    let g0 := beginningWitnessGame .upkeep 1 true
    let gTask := beginningWitnessGame .upkeep 1 true
      #[.driver (.turnStep (.beginStepAfterPhaseBegan .draw))]
    let res := gTask.stepTrampolineOnceWith drain
    g0.skipsFirstDraw = true ∧
    res.2 = false ∧
    res.1.tasks = #[.driver (.turnStep (.beginStepBody .draw))] ∧
    res.1.step = .upkeep ∧
    let gHdr := g0.logMsg s!"— Turn {g0.turnNumber}, {g0.playerName g0.activePlayer}: {Step.draw} —"
    let msg := s!"{gHdr.playerName gHdr.activePlayer} skips their first draw step (CR 103.8a)"
    let gEnd := (gHdr.logMsg msg).recordPhaseEnded .beginning
    g0.stepTurnMachineWith drain (.beginStepBody .draw) =
      (if gEnd.over then gEnd
       else gEnd.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) :=
  firstTurn_skips_draw_abstract
    (beginningWitnessGame .upkeep 1 true)
    (beginningWitnessGame .upkeep 1 true #[.driver (.turnStep (.beginStepAfterPhaseBegan .draw))])
    drain
    (beginningWitnessGame_inv .upkeep 1 true) rfl
    (beginningWitnessGame_inv .upkeep 1 true
      #[.driver (.turnStep (.beginStepAfterPhaseBegan .draw))]) rfl rfl rfl

end Game
end Mtg.Engine
