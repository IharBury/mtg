import Mtg.Engine.Game.Trampoline
import Mtg.Engine.Proofs.RulesCoreBase

/-!
# Trampoline & Continuation-Frame Contracts (`Mtg.Engine.Proofs.RulesCoreTrampoline`)

Parallel non-precompiled shard of `Mtg.Engine.Proofs.RulesCore` over
`Mtg.Engine.Proofs.RulesCoreBase`, covering:
- Continuation-frame popping (`popEmptyTopContinuationFrames_preserves_coreInv`,
  `popEmptyTopContinuationFrames_tasks`, `popEmptyContinuationFrames_preserves_coreInv`).
- Trampoline single-step & fueled multi-step invariants (`trampolineShouldStop_iff`,
  `stepTrampolineOnceWith_preserves_coreInv`, `runTrampolineLoopFuelWith_preserves_coreInv`,
  `runTrampolineLoopFuel_preserves_coreInv`, `stepTrampolineOnceWith_stopped`,
  `runTrampolineLoopFuelWith_stopped_uncond`, `runTrampolineLoopFuelWith_stopped_spec`,
  `runTrampolineLoopFuel_stopped_spec`).
-/

namespace Mtg.Engine
namespace Game

/-! ### 1. Continuation-Frame Popping Contracts -/

private theorem popEmptyTopContinuationFramesAux_preserves_coreInv (interpCount : Nat) :
    ∀ (fuel : Nat) (g : Game), g.CoreInv →
      (popEmptyTopContinuationFramesAux interpCount g fuel).CoreInv := by
  intro fuel
  induction fuel with
  | zero => intro g h; exact h
  | succ fuel ih =>
    intro g h
    unfold popEmptyTopContinuationFramesAux
    split
    · exact ih _ (change_popContinuationFrame_preserves_coreInv h)
    · exact h

private theorem popEmptyTopContinuationFramesAux_tasks (interpCount : Nat) :
    ∀ (fuel : Nat) (g : Game),
      (popEmptyTopContinuationFramesAux interpCount g fuel).tasks = g.tasks := by
  intro fuel
  induction fuel with
  | zero => intro g; rfl
  | succ fuel ih =>
    intro g
    unfold popEmptyTopContinuationFramesAux
    split
    · rw [ih]
      rfl
    · rfl

theorem popEmptyTopContinuationFrames_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    g.popEmptyTopContinuationFrames.CoreInv :=
  popEmptyTopContinuationFramesAux_preserves_coreInv _ _ g hinv

theorem popEmptyTopContinuationFrames_tasks (g : Game) :
    g.popEmptyTopContinuationFrames.tasks = g.tasks :=
  popEmptyTopContinuationFramesAux_tasks _ _ g

private theorem popEmptyContinuationFramesAux_preserves_coreInv :
    ∀ (fuel : Nat) (g : Game), g.CoreInv →
      (popEmptyContinuationFramesAux g fuel).CoreInv := by
  intro fuel
  induction fuel with
  | zero => intro g h; exact h
  | succ fuel ih =>
    intro g h
    unfold popEmptyContinuationFramesAux
    split
    · split
      · split
        · exact ih _ (change_popContinuationFrame_preserves_coreInv h)
        · exact h
      · exact h
    · exact h

theorem popEmptyContinuationFrames_preserves_coreInv {g : Game} (hinv : g.CoreInv) :
    g.popEmptyContinuationFrames.CoreInv :=
  popEmptyContinuationFramesAux_preserves_coreInv _ g hinv

/-! ### 2. Trampoline Single-Step & Fueled Multi-Step Contracts -/

private theorem pending_bne_none_iff (p : Pending) :
    (p != .none) = true ↔ p ≠ .none := by
  cases p <;> (constructor <;> intro h <;> first | exact absurd h (by decide) | exact absurd rfl h | intro h0; cases h0 | rfl)

private theorem afterRandom_bne_none_iff (a : AfterRandom) :
    (a != .none) = true ↔ a ≠ .none := by
  cases a <;> (constructor <;> intro h <;> first | exact absurd h (by decide) | exact absurd rfl h | intro h0; cases h0 | rfl)

private theorem continueCheckpointReplayState?_some_not_proposalScope {f? : Option TaskFrame}
    {st : CheckpointReplayState} (h : continueCheckpointReplayState? f? = some st) :
    f?.any TaskFrame.isProposalScope = false := by
  cases f? with
  | none => cases h
  | some f =>
    cases f with
    | work _ => rfl
    | interp _ | proposalScope _ _ _ | sbaFixpoint _ | driver _ => cases h

theorem trampolineShouldStop_iff (g : Game) (stop : Nat) :
    g.trampolineShouldStop stop = true ↔
      g.over = true ∨ g.pending ≠ .none ∨ g.tasks.size ≤ stop ∨
        (g.afterRandom ≠ .none ∧ isRestoreResolveRandom g.tasks.back? = false) ∨
        g.tasks.back?.any TaskFrame.isProposalScope = true := by
  unfold trampolineShouldStop
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    pending_bne_none_iff, afterRandom_bne_none_iff, decide_eq_true_eq, or_assoc]

private theorem stepTrampoline_appendDeparted_coreInv (gBefore g2 : Game) (hg2 : g2.CoreInv) :
    (let newlyDeparted :=
       g2.players.foldl (fun acc pl =>
         if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
             !acc.contains pl.id then
           acc.push pl.id
         else acc) #[]
     if newlyDeparted.isEmpty then g2 else g2.appendDepartedManyToTasks newlyDeparted).CoreInv := by
  dsimp only
  split
  · exact hg2
  · exact appendDepartedManyToTasks_preserves_coreInv _ hg2

/-- Single-step `CoreInv` preservation for `stepTrampolineOnceWith`. -/
theorem stepTrampolineOnceWith_preserves_coreInv {g : Game} {drain : TrampolineDrain}
    (hinv : g.CoreInv)
    (hstep : ∀ (st : Game) (frame : TaskFrame),
      st.CoreInv → (st.stepTaskFrameWith drain frame).CoreInv)
    (hfin : ∀ (st : Game), st.CoreInv → st.over = true →
      (st.finalizeOverTrampolineWith drain).CoreInv) :
    (g.stepTrampolineOnceWith drain).1.CoreInv := by
  unfold stepTrampolineOnceWith
  dsimp only
  split
  · rename_i hover
    cases hcr : continueCheckpointReplayState? g.tasks.back? with
    | none => exact hfin g hinv hover
    | some st =>
      dsimp only
      split
      · have htop : g.tasks.back?.any TaskFrame.isProposalScope = false :=
          continueCheckpointReplayState?_some_not_proposalScope hcr
        have hg1 := change_popTask_preserves_coreInv htop hinv
        exact withFreshTaskScope_preserves_coreInv
          (fun g0 => (g0.stepWorkStepWith drain (.continueCheckpointReplay st), ())) hg1
          (fun g0 hg0 => hstep g0 (.work (.continueCheckpointReplay st)) hg0)
      · exact hinv
  · split
    · exact hinv
    · cases hback : g.tasks.back? with
      | none => exact hinv
      | some frame =>
        cases frame with
        | proposalScope _ _ _ => exact hinv
        | work w =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.work w), ())) hg2
            (fun g0 hg0 => hstep g0 (.work w) hg0)
          exact stepTrampoline_appendDeparted_coreInv g _ hg3
        | interp st =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.interp st), ())) hg2
            (fun g0 hg0 => hstep g0 (.interp st) hg0)
          exact stepTrampoline_appendDeparted_coreInv g _ hg3
        | sbaFixpoint st =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.sbaFixpoint st), ())) hg2
            (fun g0 hg0 => hstep g0 (.sbaFixpoint st) hg0)
          exact stepTrampoline_appendDeparted_coreInv g _ hg3
        | driver d =>
          dsimp only
          have hg1 := popEmptyTopContinuationFrames_preserves_coreInv hinv
          have htop : g.popEmptyTopContinuationFrames.tasks.back?.any TaskFrame.isProposalScope = false := by
            rw [popEmptyTopContinuationFrames_tasks, hback]; rfl
          have hg2 := change_popTask_preserves_coreInv htop hg1
          have hg3 := withFreshTaskScope_preserves_coreInv
            (fun g0 => (g0.stepTaskFrameWith drain (.driver d), ())) hg2
            (fun g0 hg0 => hstep g0 (.driver d) hg0)
          exact stepTrampoline_appendDeparted_coreInv g _ hg3

/-- Inductive multi-step `CoreInv` preservation for `runTrampolineLoopFuelWith`. -/
theorem runTrampolineLoopFuelWith_preserves_coreInv {drain : TrampolineDrain}
    (hstep : ∀ (st : Game) (frame : TaskFrame),
      st.CoreInv → (st.stepTaskFrameWith drain frame).CoreInv)
    (hfin : ∀ (st : Game), st.CoreInv → st.over = true →
      (st.finalizeOverTrampolineWith drain).CoreInv) :
    ∀ (fuel : Nat) (g : Game), g.CoreInv →
      (g.runTrampolineLoopFuelWith drain fuel).1.CoreInv := by
  intro fuel
  induction fuel with
  | zero => intro g hinv; exact hinv
  | succ fuel ih =>
    intro g hinv
    unfold runTrampolineLoopFuelWith
    have h1 := stepTrampolineOnceWith_preserves_coreInv (drain := drain) hinv hstep hfin
    dsimp only
    split
    · exact h1
    · exact ih _ h1

theorem runTrampolineLoopFuel_preserves_coreInv
    (hstep : ∀ (st : Game) (frame : TaskFrame),
      st.CoreInv → (st.stepTaskFrameWith trampolineDrain frame).CoreInv)
    (hfin : ∀ (st : Game), st.CoreInv → st.over = true →
      (st.finalizeOverTrampolineWith trampolineDrain).CoreInv)
    (fuel : Nat) {g : Game} (hinv : g.CoreInv) :
    (g.runTrampolineLoopFuel fuel).1.CoreInv :=
  runTrampolineLoopFuelWith_preserves_coreInv hstep hfin fuel g hinv

/-- Exact single-step stopping characterization of `stepTrampolineOnceWith`:
whenever `stopped = true`, either `g.over = true` triggered finalization, or
`g' = g` and `g.trampolineShouldStop g.activeStopDepth = true`. -/
theorem stepTrampolineOnceWith_stopped {g g' : Game} {drain : TrampolineDrain}
    (h : g.stepTrampolineOnceWith drain = (g', true)) :
    (g.over = true ∧ g' = g.finalizeOverTrampolineWith drain) ∨
      (g' = g ∧ g.trampolineShouldStop g.activeStopDepth = true) := by
  unfold stepTrampolineOnceWith at h
  dsimp only at h
  split at h
  · rename_i hover
    cases hcr : continueCheckpointReplayState? g.tasks.back? with
    | none =>
      simp only [hcr, Prod.mk.injEq, and_true] at h
      exact Or.inl ⟨hover, h.symm⟩
    | some st =>
      simp only [hcr] at h
      split at h
      · simp only [Prod.mk.injEq, Bool.false_eq_true, and_false] at h
      · simp only [Prod.mk.injEq, and_true] at h
        exact Or.inr ⟨h.symm, (trampolineShouldStop_iff g g.activeStopDepth).mpr (Or.inl hover)⟩
  · split at h
    · rename_i hstop
      simp only [Prod.mk.injEq, and_true] at h
      right
      refine ⟨h.symm, ?_⟩
      unfold trampolineShouldStop
      simp only [Bool.or_eq_true] at hstop ⊢
      rcases hstop with (h1 | h2) | h3
      · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
      · exact Or.inl (Or.inl (Or.inr h2))
      · exact Or.inl (Or.inr h3)
    · cases hback : g.tasks.back? with
      | none =>
        simp only [hback, Prod.mk.injEq, and_true] at h
        have hsz : g.tasks.size = 0 := by
          rw [Array.back?_eq_getElem?] at hback
          by_cases hne : g.tasks.size = 0
          · exact hne
          · have hlt : g.tasks.size - 1 < g.tasks.size := by omega
            rw [Array.getElem?_eq_getElem hlt] at hback
            cases hback
        exact Or.inr ⟨h.symm, (trampolineShouldStop_iff g g.activeStopDepth).mpr
          (Or.inr (Or.inr (Or.inl (by omega))))⟩
      | some frame =>
        cases frame with
        | proposalScope _ _ _ =>
          simp only [hback, Prod.mk.injEq, and_true] at h
          exact Or.inr ⟨h.symm, (trampolineShouldStop_iff g g.activeStopDepth).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (by rw [hback]; rfl)))))⟩
        | work _ | interp _ | sbaFixpoint _ | driver _ =>
          simp only [hback, Prod.mk.injEq, Bool.false_eq_true, and_false] at h

/-- Unconditional stopping post-condition for `runTrampolineLoopFuelWith`
requiring no assumptions on `drain`. -/
theorem runTrampolineLoopFuelWith_stopped_uncond {drain : TrampolineDrain} :
    ∀ (fuel : Nat) (g g' : Game),
      g.runTrampolineLoopFuelWith drain fuel = (g', true) →
      g'.trampolineShouldStop g'.activeStopDepth = true ∨
        ∃ st : Game, st.over = true ∧ g' = st.finalizeOverTrampolineWith drain := by
  intro fuel
  induction fuel with
  | zero =>
    intro g g' h
    simp [runTrampolineLoopFuelWith] at h
  | succ fuel ih =>
    intro g g' h
    unfold runTrampolineLoopFuelWith at h
    cases hstep : g.stepTrampolineOnceWith drain with
    | mk g1 stopped =>
      rw [hstep] at h
      cases stopped with
      | true =>
        simp only [↓reduceIte, Prod.mk.injEq, and_true] at h
        subst h
        rcases stepTrampolineOnceWith_stopped hstep with ⟨hover, heq⟩ | ⟨rfl, hstop⟩
        · exact Or.inr ⟨g, hover, heq⟩
        · exact Or.inl hstop
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        exact ih g1 g' h

/-- Exact stopping post-condition for `runTrampolineLoopFuelWith` when
`finalizeOverTrampolineWith` preserves `over = true`: terminating before fuel
exhaustion guarantees the exact five-disjunct trampoline stopping predicate. -/
theorem runTrampolineLoopFuelWith_stopped_spec {drain : TrampolineDrain}
    (hfinOver : ∀ st : Game, st.over = true → (st.finalizeOverTrampolineWith drain).over = true)
    (fuel : Nat) {g g' : Game}
    (h : g.runTrampolineLoopFuelWith drain fuel = (g', true)) :
    g'.over = true ∨ g'.pending ≠ .none ∨ g'.tasks.size ≤ g'.activeStopDepth ∨
      (g'.afterRandom ≠ .none ∧ isRestoreResolveRandom g'.tasks.back? = false) ∨
      g'.tasks.back?.any TaskFrame.isProposalScope = true := by
  rcases runTrampolineLoopFuelWith_stopped_uncond fuel g g' h with hstop | ⟨st, hover, rfl⟩
  · exact (trampolineShouldStop_iff g' g'.activeStopDepth).mp hstop
  · exact Or.inl (hfinOver st hover)

theorem runTrampolineLoopFuel_stopped_spec
    (hfinOver : ∀ st : Game, st.over = true →
      (st.finalizeOverTrampolineWith trampolineDrain).over = true)
    (fuel : Nat) {g g' : Game}
    (h : g.runTrampolineLoopFuel fuel = (g', true)) :
    g'.over = true ∨ g'.pending ≠ .none ∨ g'.tasks.size ≤ g'.activeStopDepth ∨
      (g'.afterRandom ≠ .none ∧ isRestoreResolveRandom g'.tasks.back? = false) ∨
      g'.tasks.back?.any TaskFrame.isProposalScope = true :=
  runTrampolineLoopFuelWith_stopped_spec hfinOver fuel h

end Game
end Mtg.Engine
