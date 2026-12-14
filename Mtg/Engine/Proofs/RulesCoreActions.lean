import Mtg.Engine.Game.Actions
import Mtg.Engine.Proofs.RulesCoreBase

/-!
# Public Action Boundary Contracts (`Mtg.Engine.Proofs.RulesCoreActions`)

Parallel non-precompiled shard of `Mtg.Engine.Proofs.RulesCore` over
`Mtg.Engine.Proofs.RulesCoreBase`, covering `Actions.lean`:
- `controllingPlayerOf?_stillInGame`, `actor_eq_some_iff_decidesFor`
- `isDirectBypassAction`, `applyAction_not_over`, `applyAction_controlled_actor`
- `applyAction_pass_boundary`, `applyAction_pass_coreInv`
- `apply_not_over`, `apply_pass_boundary`, `apply_pass_coreInv`
- `applyAction_concede_not_in_game_eq`
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdRCA : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

namespace Game

/-- Any player returned by `controllingPlayerOf?` is still in the game (CR 724.5). -/
theorem controllingPlayerOf?_stillInGame {g : Game} {whose ctrl : PlayerId}
    (h : g.controllingPlayerOf? whose = some ctrl) :
    g.stillInGame ctrl = true := by
  unfold controllingPlayerOf? at h
  rw [← Array.foldl_toList] at h
  generalize g.activeEffects.toList = ls at h
  have hfold : ∀ (es : List (EffectId × ContinuousEffectSpec)) (acc : Option PlayerId),
      (∀ q, acc = some q → g.stillInGame q = true) →
      (es.foldl (fun acc (eid, s) =>
        match s with
        | .playerRule you (.controlsPlayer them onNextTurn combatOnly _) d =>
          let inWindow :=
            if combatOnly then
              if onNextTurn then g.hasCombatBegunSince eid them && !g.hasCombatEndedSince eid them
              else g.step.phase == .combat && (g.activePlayer == them || g.areTeammates g.activePlayer them)
            else
              !onNextTurn || (g.hasTurnBegunSince eid them && !g.hasTurnAfterBegunSince eid them)
          if g.durationActive d && inWindow &&
              you.idx < g.players.size && g.stillInGame you &&
              (them == whose || g.areTeammates them whose) then
            some you
          else acc
        | _ => acc) acc) = some ctrl →
      g.stillInGame ctrl = true := by
    intro es
    induction es with
    | nil => intro acc hacc heq; exact hacc ctrl heq
    | cons entry rest ih =>
      intro acc hacc heq
      simp only [List.foldl_cons] at heq
      apply ih _ _ heq
      intro q hq
      cases entry with
      | mk eid s =>
        cases s with
        | playerRule you pr d =>
          cases pr with
          | controlsPlayer them onNextTurn combatOnly _ =>
            dsimp only at hq
            generalize (if combatOnly then
              if onNextTurn then g.hasCombatBegunSince eid them && !g.hasCombatEndedSince eid them
              else g.step.phase == .combat && (g.activePlayer == them || g.areTeammates g.activePlayer them)
            else
              !onNextTurn || (g.hasTurnBegunSince eid them && !g.hasTurnAfterBegunSince eid them)) = inW at hq
            split at hq
            · rename_i hcond
              cases hq
              simp only [Bool.and_eq_true] at hcond
              exact hcond.1.2
            · exact hacc q hq
          | _ => exact hacc q hq
        | _ => exact hacc q hq
  exact hfold ls none (fun _ h => by cases h) h

/-- When `g.rawActor = some whose`, `g.actor = some caller` holds iff
`g.decidesFor caller whose = true` (CR 724.5). -/
theorem actor_eq_some_iff_decidesFor {g : Game} {whose caller : PlayerId}
    (hraw : g.rawActor = some whose) :
    g.actor = some caller ↔ g.decidesFor caller whose = true := by
  unfold actor decidesFor
  rw [hraw]
  dsimp only [Option.map_some]
  cases hctrl : g.controllingPlayerOf? whose with
  | none =>
    simp only [Option.some.injEq]
    constructor
    · intro h; subst h; exact beq_self_eq_true _
    · intro h; exact (beq_iff_eq.mp h).symm
  | some ctrl =>
    have hstill : g.stillInGame ctrl = true := controllingPlayerOf?_stillInGame hctrl
    simp only [hstill, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h; subst h; exact beq_self_eq_true _
    · intro h; exact (beq_iff_eq.mp h).symm

/-- Actions that bypass normal priority/game-over routing (concession under
CR 104.3a / 724.5b, and external RNG supply actions). -/
def isDirectBypassAction : Action → Bool
  | .concede | .supplyOrder _ | .supplyIndex _ => true
  | _ => false

/-- Every non-bypass action accepted by `Game.applyAction` requires `!g.over`. -/
theorem applyAction_not_over {g g' : Game} {caller : PlayerId} {action : Action}
    (hnb : isDirectBypassAction action = false)
    (hok : g.applyAction caller action = .ok g') :
    g.over = false := by
  cases hover : g.over with
  | false => rfl
  | true =>
    exfalso
    cases action <;> simp only [isDirectBypassAction, Bool.true_eq_false] at hnb
    all_goals
      unfold applyAction at hok
      simp [hover, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok

/-- When `g.rawActor = some whose` is controlled by another player under CR 724.5,
any non-bypass action accepted by `Game.applyAction` requires `!g.over` and
`g.actor = some caller`. -/
theorem applyAction_controlled_actor {g g' : Game} {caller whose ctrl : PlayerId}
    {action : Action}
    (hnb : isDirectBypassAction action = false)
    (hraw : g.rawActor = some whose)
    (hctrl : g.controllingPlayerOf? whose = some ctrl)
    (hok : g.applyAction caller action = .ok g') :
    g.over = false ∧ g.actor = some caller := by
  have hnotover : g.over = false := applyAction_not_over hnb hok
  refine ⟨hnotover, ?_⟩
  rw [actor_eq_some_iff_decidesFor hraw]
  cases hdec : g.decidesFor caller whose with
  | true => rfl
  | false =>
    exfalso
    cases action <;> simp only [isDirectBypassAction, Bool.true_eq_false] at hnb
    all_goals
      unfold applyAction at hok
      simp [hnotover, hraw, hdec, hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok

/-- Exact boundary post-condition for `Game.applyAction caller .pass`:
if `.pass` succeeds, then the game is not over, no prompt is pending, players
receive priority, and `g.actor = some caller` (accounting for CR 724.5 control). -/
theorem applyAction_pass_boundary {g g' : Game} {caller : PlayerId}
    (hok : g.applyAction caller .pass = .ok g') :
    g.over = false ∧ g.pending = .none ∧ g.playersReceivePriority = true ∧
      g.actor = some caller := by
  have hnotover : g.over = false := applyAction_not_over rfl hok
  unfold applyAction at hok
  simp only [hnotover, Bool.false_eq_true, ↓reduceIte] at hok
  have hpass_ok : ∀ {p : PlayerId}, applyActionFor g p .pass = .ok g' →
      g.pending = .none ∧ g.playersReceivePriority = true ∧ g.priority = p := by
    intro p hp
    unfold applyActionFor pass at hp
    simp only [hnotover, Bool.false_eq_true, ↓reduceIte] at hp
    cases hpend : g.pending with
    | none =>
      have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
      simp only [hpne, Bool.false_eq_true, ↓reduceIte] at hp
      cases hpr : g.playersReceivePriority with
      | false => simp [hpr, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
      | true =>
        simp only [hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
        cases hpri : (g.priority != p) with
        | true => simp [hpri, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
        | false =>
          have hpeq : g.priority = p := by
            simp only [bne, Bool.not_eq_false', beq_iff_eq] at hpri
            exact hpri
          exact ⟨rfl, rfl, hpeq⟩
    | _ =>
      have hne : (g.pending != .none) = true := by rw [hpend]; rfl
      simp [hne, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
  cases hraw : g.rawActor with
  | none =>
    simp only [hraw, bind, Except.bind, pure, Except.pure] at hok
    obtain ⟨hpend, hpr, _⟩ := hpass_ok hok
    exfalso
    unfold rawActor at hraw
    simp [hnotover, hpend, hpr] at hraw
  | some whose =>
    simp only [hraw] at hok
    cases hdec : g.decidesFor caller whose with
    | true =>
      simp only [hdec, ↓reduceIte, bind, Except.bind, pure, Except.pure] at hok
      obtain ⟨hpend, hpr, _⟩ := hpass_ok hok
      exact ⟨hnotover, hpend, hpr, (actor_eq_some_iff_decidesFor hraw).mpr hdec⟩
    | false =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hok
      cases hctrl : g.controllingPlayerOf? whose with
      | some ctrl =>
        simp [hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
      | none =>
        simp only [hctrl, bind, Except.bind, pure, Except.pure] at hok
        obtain ⟨hpend, hpr, hpri⟩ := hpass_ok hok
        exfalso
        have hwhose : whose = g.priority := by
          unfold rawActor at hraw
          simp [hnotover, hpend, hpr] at hraw
          exact hraw.symm
        subst hwhose
        subst hpri
        unfold decidesFor at hdec
        rw [hctrl] at hdec
        simp at hdec

private theorem applyActionFor_pass_eq_of_lt {g g' : Game} {p : PlayerId}
    (hnotover : g.over = false) (hpend : g.pending = .none)
    (hpr : g.playersReceivePriority = true)
    (hlt : g.consecutivePasses + 1 < g.livingPlayers.size)
    (hp : applyActionFor g p .pass = .ok g') :
    ∃ nextP : PlayerId,
      g' = ((g.logMsg s!"{g.playerName p} passes priority").change
        (.consecutivePasses (g.consecutivePasses + 1))).change (.priority nextP) := by
  unfold applyActionFor pass at hp
  have hpne : (g.pending != .none) = false := by rw [hpend]; rfl
  simp only [hnotover, hpne, hpr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
  cases hpri : (g.priority != p) with
  | true =>
    simp [hpri, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hp
  | false =>
    simp only [hpri, Bool.false_eq_true, ↓reduceIte] at hp
    have hge : ¬(g.consecutivePasses + 1 ≥ g.livingPlayers.size) := Nat.not_le.mpr hlt
    have hcp1 : (g.logMsg s!"{g.playerName p} passes priority").consecutivePasses = g.consecutivePasses := rfl
    have hcp2 : ((g.logMsg s!"{g.playerName p} passes priority").change
        (.consecutivePasses (g.consecutivePasses + 1))).consecutivePasses = g.consecutivePasses + 1 := rfl
    have hlp2 : ((g.logMsg s!"{g.playerName p} passes priority").change
        (.consecutivePasses (g.consecutivePasses + 1))).livingPlayers = g.livingPlayers := rfl
    rw [hcp1] at hp
    rw [hcp2, hlp2] at hp
    simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hp
    exact ⟨_, hp.symm⟩

/-- Non-resolving priority pass preserves `Game.CoreInv` across `Game.applyAction`. -/
theorem applyAction_pass_coreInv {g g' : Game} {caller : PlayerId}
    (hinv : g.CoreInv)
    (hlt : g.consecutivePasses + 1 < g.livingPlayers.size)
    (hok : g.applyAction caller .pass = .ok g') :
    g'.CoreInv := by
  have ⟨hnotover, hpend, hpr, _⟩ := applyAction_pass_boundary hok
  have hraw : g.rawActor = some g.priority := by
    unfold rawActor; simp [hnotover, hpend, hpr]
  unfold applyAction at hok
  simp only [hnotover, Bool.false_eq_true, ↓reduceIte, hraw] at hok
  have hstep : ∀ p : PlayerId, applyActionFor g p .pass = .ok g' → g'.CoreInv := by
    intro p hp
    obtain ⟨nextP, hdef⟩ := applyActionFor_pass_eq_of_lt hnotover hpend hpr hlt hp
    rw [hdef]
    exact change_priority_preserves_coreInv nextP
      (change_consecutivePasses_preserves_coreInv _ (change_logMsg_preserves_coreInv _ hinv))
  split at hok
  · simp only [bind, Except.bind, pure, Except.pure] at hok
    exact hstep g.priority hok
  · cases hctrl : g.controllingPlayerOf? g.priority with
    | some ctrl =>
      simp [hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hok
    | none =>
      simp only [hctrl, bind, Except.bind, pure, Except.pure] at hok
      exact hstep caller hok

/-- Every non-bypass action accepted by `Game.apply` requires `!g.over`. -/
theorem apply_not_over {g g' : Game} {caller : PlayerId} {action : Action}
    (hnb : isDirectBypassAction action = false)
    (hok : g.apply caller action = .ok g') :
    g.over = false := by
  unfold apply at hok
  cases ha : g.applyAction caller action with
  | error e => simp [ha, bind, Except.bind] at hok
  | ok g1 => exact applyAction_not_over hnb ha

/-- Boundary post-condition lifted onto `Game.apply caller .pass`. -/
theorem apply_pass_boundary {g g' : Game} {caller : PlayerId}
    (hok : g.apply caller .pass = .ok g') :
    g.over = false ∧ g.pending = .none ∧ g.playersReceivePriority = true ∧
      g.actor = some caller := by
  unfold apply at hok
  cases ha : g.applyAction caller .pass with
  | error e => simp [ha, bind, Except.bind] at hok
  | ok g1 => exact applyAction_pass_boundary ha

/-- Full `Game.apply` `CoreInv` preservation for a non-resolving priority pass
when the task stack is empty. -/
theorem apply_pass_coreInv {g g' : Game} {caller : PlayerId}
    (hinv : g.CoreInv)
    (hlt : g.consecutivePasses + 1 < g.livingPlayers.size)
    (htasks : g.tasks.isEmpty = true)
    (hok : g.apply caller .pass = .ok g') :
    g'.CoreInv := by
  unfold apply at hok
  cases ha : g.applyAction caller .pass with
  | error e => simp [ha, bind, Except.bind] at hok
  | ok g1 =>
    simp only [ha, bind, Except.bind] at hok
    have hg1_inv : g1.CoreInv := applyAction_pass_coreInv hinv hlt ha
    have ⟨hnotover, hpend, hpr, _⟩ := applyAction_pass_boundary ha
    have hraw : g.rawActor = some g.priority := by
      unfold rawActor; simp [hnotover, hpend, hpr]
    have hg1_eq : ∃ (p nextP : PlayerId),
        g1 = ((g.logMsg s!"{g.playerName p} passes priority").change
          (.consecutivePasses (g.consecutivePasses + 1))).change (.priority nextP) := by
      unfold applyAction at ha
      simp only [hnotover, Bool.false_eq_true, ↓reduceIte, hraw] at ha
      split at ha
      · simp only [bind, Except.bind, pure, Except.pure] at ha
        obtain ⟨nextP, hdef⟩ := applyActionFor_pass_eq_of_lt hnotover hpend hpr hlt ha
        exact ⟨g.priority, nextP, hdef⟩
      · cases hctrl : g.controllingPlayerOf? g.priority with
        | some ctrl =>
          simp [hctrl, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ha
        | none =>
          simp only [hctrl, bind, Except.bind, pure, Except.pure] at ha
          obtain ⟨nextP, hdef⟩ := applyActionFor_pass_eq_of_lt hnotover hpend hpr hlt ha
          exact ⟨caller, nextP, hdef⟩
    obtain ⟨p, nextP, hg1_def⟩ := hg1_eq
    have hg1_tasks : g1.tasks.isEmpty = true := by rw [hg1_def]; exact htasks
    have hg1_wt : g1.waitingTriggers.size = g.waitingTriggers.size := by rw [hg1_def]; rfl
    simp only [hg1_tasks, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hg1_wt, Nat.lt_irrefl, decide_false, pure, Except.pure, Except.ok.injEq] at hok
    subst hok
    exact hg1_inv

/-- Conceding when already out of the game is a pure no-op preserving `Game.CoreInv`. -/
theorem applyAction_concede_not_in_game_eq {g : Game} {p : PlayerId}
    (hout : g.stillInGame p = false) :
    g.applyAction p .concede = .ok g := by
  unfold applyAction concede
  simp [hout, pure, Except.pure]

end Game
end Mtg.Engine
