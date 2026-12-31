import Mtg.Engine.Game.Actions
import Mtg.Engine.Game.Start
import Mtg.Engine.Proofs.Primitives
import Mtg.Engine.Proofs.RulesStartAlloc
import Mtg.Engine.Proofs.RulesCoreActions

/-!
# CR 103.8 First Turn & Skipped First Draw Step Formal Proofs (`Mtg.Engine.Proofs.RulesFirstTurn`)

Non-precompiled Tier-B kernel-checked formal proof suite covering every clause
of **CR 103.8** (6 November 2026 Comprehensive Rules) and its runtime
interactions with CR 103.1, CR 103.5, CR 500.7–500.8, CR 500.11, CR 504,
CR 614.10, CR 728.1, CR 800.7, CR 810.1, CR 810.6, and CR 810.11:

> **103.8.** The starting player takes their first turn.
> **103.8a** In a two-player game, the player who plays first skips the draw
> step (see rule 504, “Draw Step”) of their first turn.
> **103.8b** In a Two-Headed Giant game, the team who plays first skips the
> draw step of their first turn.
> **103.8c** In all other multiplayer games, no player skips the draw step of
> their first turn.

The suite is organized into six sections:

1. **CR 103.8 — Starting Player, Pregame Preservation & First-Turn Entry
   (`State/Core.lean`, `Layers/ProposalCheckpoint.lean`, `Start.lean`,
   `Mulligans.lean`, CR 103.8 / 103.1 / 103.5 / 728.1)**:
   - `Game.empty_firstTurn_fields`,
     `Game.applyEngineChange_startingPlayer_firstTurn`,
     `Game.applyChange_startingPlayer_firstTurn`,
     `Game.applyRestartGame_firstTurn_fields`,
     `Game.applyEngineChange_pregame_preserves_firstTurn`,
     `Start.materializeSeat_ok_firstTurn`,
     `Start.materializeAllSeats_ok_firstTurn`,
     `Game.continueOpeningBeginWith_empty_starts_firstTurn`,
     `Game.continueOpeningBeginWith_empty_departed_startingPlayer_transfers`,
     `Game.finishOpeningHandsWith_no_candidates_starts_firstTurn`,
     `Game.beginMulliganRoundWith_all_kept_starts_firstTurn`,
     `Game.continuePostRestartEnterWith_done_starts_firstTurn`,
     `Game.stepTurnMachineWith_beginTurnAfterStartExpiry_firstTurn`.

2. **CR 103.8a — Two-Player First-Turn Draw Skip Exact Characterization &
   Turn Transitions (`Timing.lean`, `Layers/ApplyChange.lean`, CR 103.8a /
   500.7 / 500.8)**:
   - `Game.skipsFirstDraw_false_of_inExtraBeginningPhase`,
     `Game.skipsFirstDraw_implies_not_inExtraBeginningPhase`,
     `Game.skipsFirstDraw_false_of_inCombatExtraBeginningPhase`,
     `Game.skipsFirstDraw_implies_not_inCombatExtraBeginningPhase`,
     `Game.skipsFirstDraw_two_player_solo_iff`,
     `Game.skipsFirstDraw_two_player_solo_second_turn_false`,
     `Game.applyTurnBeganEvent_solo_clears_isFirstTurn`,
     `Game.applyTurnBeganEvent_preserves_isFirstTurn_false`,
     `Game.applyTurnEvent_turnBegan_solo_clears_isFirstTurn`,
     `Game.applyTurnEvent_turnBegan_preserves_isFirstTurn_false`,
     `Game.skipsFirstDraw_after_solo_turnBegan_false`.

3. **CR 103.8b — Two-Headed Giant & CR 810.11 N-Headed Giant Starting-Team
   First-Turn Draw Skip (`State/Core.lean`, `Timing.lean`,
   `Layers/ApplyChange.lean`, CR 103.8b / 728.1 / 810.1 / 810.6 / 810.11)**:
   - `Game.IsTwoHeadedGiant`,
     `Game.IsTwoHeadedGiant.players_size`,
     `Game.IsTwoHeadedGiant.teamMembers_eq`,
     `Game.IsTwoHeadedGiant.teamMembers_size`,
     `Game.IsTwoHeadedGiant.areTeammates_iff`,
     `Game.IsTwoHeadedGiant.teamReps_eq`,
     `Game.skipsFirstDraw_equal_two_teams_starting_firstSeat`,
     `Game.skipsFirstDraw_equal_two_teams_starting_teammate_firstTurn`,
     `Game.skipsFirstDraw_2hg_starting_firstSeat`,
     `Game.skipsFirstDraw_2hg_starting_secondSeat_of_shared_firstTurn`,
     `Game.skipsFirstDraw_2hg_starting_secondSeat_after_restart`,
     `Game.skipsFirstDraw_2hg_opposing_team_false`,
     `Game.skipsFirstDraw_2hg_starting_firstSeat_laterTurn_false`,
     `Game.skipsFirstDraw_2hg_starting_secondSeat_extraTurn_false`,
     `Game.skipsFirstDraw_2hg_starting_secondSeat_after_opponent_turn_false`,
     `Game.applyTurnBeganEvent_2hg_shared_firstTurn_preserves_isFirstTurn`,
     `Game.applyTurnBeganEvent_2hg_nonShared_clears_isFirstTurn`,
     `Game.IsThreeHeadedGiant`,
     `Game.skipsFirstDraw_3hg_starting_firstSeat`,
     `Game.skipsFirstDraw_3hg_starting_secondSeat_of_shared_firstTurn`,
     `Game.skipsFirstDraw_3hg_starting_teammate_firstTurn`,
     `Game.skipsFirstDraw_3hg_opposing_team_false`.

4. **CR 103.8c — All Other Multiplayer Games Never Skip the First Draw Step
   (`Timing.lean`, CR 103.8c / 800.7)**:
   - `Game.skipsFirstDraw_implies_teamCount_two`,
     `Game.skipsFirstDraw_implies_equal_team_sizes`,
     `Game.skipsFirstDraw_implies_starting_or_teammate`,
     `Game.skipsFirstDraw_false_of_teamCount_ne_two`,
     `Game.skipsFirstDraw_solo_multiplayer_ge_three_false`,
     `Game.IsThreeTeam2HG`,
     `Game.skipsFirstDraw_three_team_2hg_false`,
     `Game.IsUnequalTwoTeam2v1`,
     `Game.skipsFirstDraw_unequal_2v1_false`,
     `Game.skipsFirstDraw_single_team_two_player_false`,
     `Game.skipsFirstDraw_lt_two_players_false`.

5. **CR 103.8 / CR 500.11 / CR 504 / CR 614.10 — Runtime Priority, Step-Began
   Suppression, Skipped-Draw Turn-Machine & Trampoline Semantics
   (`Timing.lean`, `Turns.lean`, `PriorityActions.lean`, `Trampoline.lean`)**:
   - `Game.playersReceivePriority_draw_of_skipsFirstDraw`,
     `Game.playersReceivePriority_draw_of_not_skipped`,
     `Game.pass_draw_skipsFirstDraw_error`,
     `Game.logMsg_preserves_skipsFirstDraw`,
     `Game.stepTurnMachineWith_beginStep_draw_skipsFirstDraw`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_draw_skipsFirstDraw`,
     `Game.stepTurnMachineWith_beginStepAfterPhaseBegan_draw_not_skipped`,
     `Game.stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_solo`,
     `Game.stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_team`,
     `Game.stepTurnMachineWith_beginStepBody_draw_not_skipped_draws`,
     `Game.stepTrampolineOnceWith_beginStepAfterPhaseBegan_draw_skipsFirstDraw`,
     `Game.stepTrampolineOnceWith_beginStepBody_draw_skipsFirstDraw_solo`,
     `Game.stepTrampolineOnceWith_beginStepBody_draw_skipsFirstDraw_team`.

6. **Concrete End-to-End Non-Vacuity Witnesses (CR 103.8, 103.8a, 103.8b,
   103.8c, CR 728.1)**:
   - `Game.concrete_cr103_8_firstTurn_entry_witness`,
     `Game.concrete_cr103_8a_twoPlayer_skips_first_draw_witness`,
     `Game.concrete_cr103_8b_twoHeadedGiant_witness`,
     `Game.concrete_cr103_8b_threeHeadedGiant_witness`,
     `Game.concrete_cr103_8c_multiplayer_no_skip_witness`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdFT : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instLawfulBEqStepFT : LawfulBEq Step where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  rfl {a} := by
    cases a <;> rfl

private theorem playerId_beq_eq_decide_ft (a b : PlayerId) : (a == b) = decide (a = b) := by
  cases a; cases b
  rename_i i1 i2
  by_cases h : i1 = i2
  · subst h; simp
  · have hne : PlayerId.mk i1 ≠ PlayerId.mk i2 := fun heq => h (PlayerId.mk.inj heq)
    simp [hne]

private theorem option_playerId_beq_eq_decide_ft (a b : Option PlayerId) :
    (a == b) = decide (a = b) := by
  cases a <;> cases b
  · rfl
  · rfl
  · rfl
  · rename_i p q
    change (p == q) = decide (some p = some q)
    rw [playerId_beq_eq_decide_ft]
    by_cases h : p = q <;> simp [h]

private theorem array_contains_playerId_iff_ft (arr : Array PlayerId) (p : PlayerId) :
    arr.contains p = true ↔ p ∈ arr.toList := by
  change arr.any (p == ·) = true ↔ _
  rw [← Array.any_toList, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hbeq⟩
    have heq : p = x := beq_iff_eq.mp hbeq
    exact heq ▸ hx
  · intro hmem
    exact ⟨p, hmem, beq_self_eq_true p⟩

/-! ## Section 1: CR 103.8 — Starting Player, Pregame Preservation & First-Turn Entry -/

namespace Game

private theorem array_contains_playerId_toArray_eq (xs : List PlayerId) (p : PlayerId) :
    xs.toArray.contains p = xs.any (p == ·) := by
  change xs.toArray.any (p == ·) = _
  rw [← Array.any_toList]

private theorem array_push_toArray_ft {α : Type} (xs : List α) (x : α) :
    xs.toArray.push x = (xs ++ [x]).toArray := by
  apply Array.toList_inj.mp
  simp

private theorem foldl_expand_toArray_ft (xs : List PlayerId) (f : PlayerId → Bool)
    (acc : List PlayerId) :
    xs.foldl (fun (a : Array PlayerId) (pid : PlayerId) =>
      if !a.contains pid && f pid then a.push pid else a) acc.toArray =
    (xs.foldl (fun (a : List PlayerId) (pid : PlayerId) =>
      if !a.any (pid == ·) && f pid then a ++ [pid] else a) acc).toArray := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, array_contains_playerId_toArray_eq]
    split
    · rw [array_push_toArray_ft]; exact ih (acc ++ [x])
    · exact ih acc

private theorem teamMembers_eq_of_any_ft (g : Game) (p : PlayerId) (n : Nat)
    (hsz : g.players.size = n) (hlt : p.idx < n)
    (hany : g.players.any (·.teammate.isSome) = true) :
    g.teamMembers p =
      g.players.filterMap (fun pl =>
        if (teamMembersLoop g.players #[p] 0 (n + 1)).contains pl.id then some pl.id else none) := by
  unfold teamMembers
  have hge : ¬(p.idx ≥ g.players.size) := by omega
  have hloop : teamMembersLoop g.players #[p] 0 (g.players.size + 1) =
      teamMembersLoop g.players #[p] 0 (n + 1) := by rw [hsz]
  rw [ite_eq_right (fun h => absurd h hge), ite_eq_right (by simp [hany]), hloop]

private theorem teamMembersLoop_step_ft (pls : Array Player) (comp : Array PlayerId) (idx fuel : Nat)
    (hidx : idx < comp.size) (u : PlayerId) (hu : comp[idx]'hidx = u) :
    teamMembersLoop pls comp idx (fuel + 1) =
      teamMembersLoop pls (teamMembersExpand pls u comp) (idx + 1) fuel := by
  rw [teamMembersLoop.eq_2, dite_eq_left hidx, hu]

private theorem teamMembersLoop_stop_ft (pls : Array Player) (comp : Array PlayerId) (idx fuel : Nat)
    (hge : ¬(idx < comp.size)) :
    teamMembersLoop pls comp idx (fuel + 1) = comp := by
  unfold teamMembersLoop
  rw [dite_eq_right hge]

private theorem player_id_eq_of_aligned_ft {pls : Array Player}
    (halign : PlayerSeatsAligned pls) (i : Nat) (hi : i < pls.size) :
    (pls[i]'hi).id = ⟨i⟩ := by
  have h := halign i hi
  cases hid : (pls[i]'hi).id with
  | mk k =>
    rw [hid] at h
    exact congrArg PlayerId.mk h

/-- Projection of the core fields governing CR 103.8 first-turn identity. -/
private structure FirstTurnFields where
  startingPlayer : PlayerId
  activePlayer : PlayerId
  turnNumber : Nat
  isFirstTurn : Bool
  inExtraBeginningPhase : Bool
  inCombatExtraBeginningPhase : Bool
  players : Array Player

private def firstTurnFields (g : Game) : FirstTurnFields :=
  { startingPlayer := g.startingPlayer
    activePlayer := g.activePlayer
    turnNumber := g.turnNumber
    isFirstTurn := g.isFirstTurn
    inExtraBeginningPhase := g.inExtraBeginningPhase
    inCombatExtraBeginningPhase := g.inCombatExtraBeginningPhase
    players := g.players }

/-- Every post-processing pass in `Game.applyChange` mutates `Game` exclusively
via `setObjectAt`, so any projection invariant under `setObjectAt` reduces
directly to `applyRulesEvent` / `applyEngineChange`. -/
private theorem applyChange_proj_ft {α : Type} (proj : Game → α)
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

/-- CR 103.8: The initial empty `Game` begins on turn `1` with
`isFirstTurn = true`, `step = .untap`, and `inExtraBeginningPhase = false`. -/
theorem empty_firstTurn_fields :
    ({} : Game).turnNumber = 1 ∧
    ({} : Game).isFirstTurn = true ∧
    ({} : Game).step = .untap ∧
    ({} : Game).inExtraBeginningPhase = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- CR 103.8 / 103.1: `EngineChange.startingPlayer sp` sets both
`startingPlayer := sp` and `activePlayer := sp` while preserving `turnNumber`,
`isFirstTurn`, `inExtraBeginningPhase`, `step`, and `players`. -/
theorem applyEngineChange_startingPlayer_firstTurn (g : Game) (sp : PlayerId)
    (evIdx? : Option Nat) :
    let g' := g.applyEngineChange (.startingPlayer sp) evIdx?
    g'.startingPlayer = sp ∧
    g'.activePlayer = sp ∧
    g'.turnNumber = g.turnNumber ∧
    g'.isFirstTurn = g.isFirstTurn ∧
    g'.inExtraBeginningPhase = g.inExtraBeginningPhase ∧
    g'.step = g.step ∧
    g'.players = g.players :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- CR 103.8 / 103.1: Recording `EngineChange.startingPlayer sp` through
`Game.applyChange` sets both `startingPlayer := sp` and `activePlayer := sp`
while preserving `turnNumber`, `isFirstTurn`, `inExtraBeginningPhase`, and
`players`. -/
theorem applyChange_startingPlayer_firstTurn (g : Game) (sp : PlayerId)
    (evIdx? : Option Nat) :
    firstTurnFields (g.applyChange (.engine (.startingPlayer sp)) evIdx?) =
      { firstTurnFields g with startingPlayer := sp, activePlayer := sp } := by
  rw [applyChange_proj_ft firstTurnFields (fun _ _ _ _ _ _ => rfl)]
  rfl

/-- CR 103.8 / 728.1: Restarting the game via `applyRestartGame` sets
`startingPlayer` and `activePlayer` to the resolved living starting player,
resets `turnNumber := 1`, `step := .untap`, `isFirstTurn := true`, and
`inExtraBeginningPhase := false`. -/
theorem applyRestartGame_firstTurn_fields (g : Game) (sp0 : PlayerId)
    (keepExiled : Array (ObjectId × PlayerId)) (evIdx? : Option Nat) :
    let sp :=
      if g.stillInGame sp0 then sp0
      else ((g.players.find? (!·.lost)).map (·.id)).getD sp0
    let g' := g.applyRestartGame sp0 keepExiled evIdx?
    g'.startingPlayer = sp ∧
    g'.activePlayer = sp ∧
    g'.priority = sp ∧
    g'.turnNumber = 1 ∧
    g'.step = .untap ∧
    g'.isFirstTurn = true ∧
    g'.inExtraBeginningPhase = false := by
  unfold applyRestartGame
  dsimp only [Id.run]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Pregame `EngineChange` predicate covering changes that never alter
`startingPlayer`, `activePlayer`, `turnNumber`, `isFirstTurn`, or
`inExtraBeginningPhase`. -/
def isFirstTurnPreservingPregameChange : EngineChange → Bool
  | .pending _ | .priority _ | .mulliganToDeclare _ | .willMulligan _
  | .pushWillMulligan _ | .mulliganToBottom _ | .awaitingOpeningBegin _
  | .logMsg _ | .format _ | .brawl _ | .pregameRandom _
  | .consecutivePasses _ | .cleanupGivesPriority _ | .proposedSpell _
  | .clearPostRestartEnter | .clearProposalScope | .popTask => true
  | _ => false

/-- CR 103.8 / 103.5: Pregame engine changes (mulligans, prompts, priorities,
format/brawl flags, logs, task/scope cleanup, and opening-hand setup) preserve
`startingPlayer`, `activePlayer`, `turnNumber`, `isFirstTurn`,
`inExtraBeginningPhase`, and `players`. -/
theorem applyEngineChange_pregame_preserves_firstTurn (g : Game) (c : EngineChange)
    (evIdx? : Option Nat) (hc : isFirstTurnPreservingPregameChange c = true) :
    firstTurnFields (g.applyEngineChange c evIdx?) = firstTurnFields g := by
  cases c <;> simp [isFirstTurnPreservingPregameChange] at hc <;>
  · simp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
      applyTurnPregameChangeB, applyQueueLogPfeChange, applyQueueLogChange,
      applyProposalOrScopeChange, applyTaskOrBatchChange, applyTaskChange, firstTurnFields]
    try (split <;> rfl)

private theorem change_pregame_firstTurnFields (g : Game) (c : EngineChange)
    (hc : isFirstTurnPreservingPregameChange c = true) :
    firstTurnFields (g.change c) = firstTurnFields g := by
  cases c <;> simp [isFirstTurnPreservingPregameChange] at hc <;>
  · unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_proj_ft firstTurnFields (fun _ _ _ _ _ _ => rfl),
        applyEngineChange_pregame_preserves_firstTurn _ _ _ rfl]
    rfl

private theorem change_pregame_postRestartEnter (g : Game) (c : EngineChange)
    (hc : isFirstTurnPreservingPregameChange c = true)
    (hnotClear : c ≠ .clearPostRestartEnter) :
    (g.change c).postRestartEnter = g.postRestartEnter := by
  cases c <;> simp [isFirstTurnPreservingPregameChange] at hc
  all_goals first
    | exact absurd rfl hnotClear
    | (unfold change applyEngineEvent; dsimp only [GameEvent.change]
       rw [applyChange_proj_ft (·.postRestartEnter) (fun _ _ _ _ _ _ => rfl)]
       simp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
         applyTurnPregameChangeB, applyQueueLogPfeChange, applyQueueLogChange,
         applyProposalOrScopeChange, applyTaskOrBatchChange, applyTaskChange]
       first | rfl | (split <;> rfl))

private theorem change_pregame_awaitingOpeningBegin (g : Game) (c : EngineChange)
    (hc : isFirstTurnPreservingPregameChange c = true)
    (hnotAw : ∀ b, c ≠ .awaitingOpeningBegin b) :
    (g.change c).awaitingOpeningBegin = g.awaitingOpeningBegin := by
  cases c <;> simp [isFirstTurnPreservingPregameChange] at hc
  all_goals first
    | exact absurd rfl (hnotAw _)
    | (unfold change applyEngineEvent; dsimp only [GameEvent.change]
       rw [applyChange_proj_ft (·.awaitingOpeningBegin) (fun _ _ _ _ _ _ => rfl)]
       simp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
         applyTurnPregameChangeB, applyQueueLogPfeChange, applyQueueLogChange,
         applyProposalOrScopeChange, applyTaskOrBatchChange, applyTaskChange]
       first | rfl | (split <;> rfl))

private theorem change_awaitingOpeningBegin_eq (g : Game) (b : Bool) :
    (g.change (.awaitingOpeningBegin b)).awaitingOpeningBegin = b := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_proj_ft (·.awaitingOpeningBegin) (fun _ _ _ _ _ _ => rfl)]
  rfl

private theorem change_addPlayer_turnFields (g : Game) (pl : Player) :
    let g' := g.change (.addPlayer pl)
    g'.turnNumber = g.turnNumber ∧
    g'.isFirstTurn = g.isFirstTurn ∧
    g'.inExtraBeginningPhase = g.inExtraBeginningPhase := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h1 := applyChange_proj_ft (fun st => (st.turnNumber, st.isFirstTurn, st.inExtraBeginningPhase))
    (fun _ _ _ _ _ _ => rfl) (g.pushEvent (GameEvent.engine g.turnNumber (.addPlayer pl)))
    (.engine (.addPlayer pl)) (some g.events.size)
  exact ⟨congrArg Prod.fst h1, congrArg (Prod.fst ∘ Prod.snd) h1, congrArg (Prod.snd ∘ Prod.snd) h1⟩

private theorem change_materializeObject_turnFields (g : Game) (obj : GameObject) :
    let g' := g.change (.materializeObject obj)
    g'.turnNumber = g.turnNumber ∧
    g'.isFirstTurn = g.isFirstTurn ∧
    g'.inExtraBeginningPhase = g.inExtraBeginningPhase := by
  have hput : ∀ (x : Game) (o : GameObject),
      let x' := x.putObject o
      (x'.turnNumber, x'.isFirstTurn, x'.inExtraBeginningPhase) =
        (x.turnNumber, x.isFirstTurn, x.inExtraBeginningPhase) := by
    intro x o
    unfold putObject
    dsimp only
    split <;> (split <;> rfl)
  have hins : ∀ (x : Game) (id : ObjectId) (z : Zone),
      let x' := x.insertIntoZoneList id z none
      (x'.turnNumber, x'.isFirstTurn, x'.inExtraBeginningPhase) =
        (x.turnNumber, x.isFirstTurn, x.inExtraBeginningPhase) := by
    intro x id z
    cases z with
    | library p | hand p | graveyard p =>
      unfold insertIntoZoneList; dsimp only; unfold modifyPlayer; split <;> rfl
    | battlefield | stack | exile | command | ante | outside _ => rfl
  have hstep : ∀ (st : Game) (o : GameObject) (init : Bool) (ev? : Option Nat),
      let st' := st.applyEngineChange (.materializeObject o none init) ev?
      (st'.turnNumber, st'.isFirstTurn, st'.inExtraBeginningPhase) =
        (st.turnNumber, st.isFirstTurn, st.inExtraBeginningPhase) := by
    intro st o init ev?
    unfold applyEngineChange applyObjectOrStackChange applyMaterializeObject
    dsimp only
    rw [hins]
    exact hput st _
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  have h1 :
      let e' := GameEvent.engine g.turnNumber
        (.materializeObject obj none (true && (g.findObject? obj.id).isNone)) none
      let g' := (g.pushEvent e').applyChange e'.change (some g.events.size)
      (g'.turnNumber, g'.isFirstTurn, g'.inExtraBeginningPhase) =
        (g.turnNumber, g.isFirstTurn, g.inExtraBeginningPhase) := by
    dsimp only [GameEvent.change]
    rw [applyChange_proj_ft (fun st => (st.turnNumber, st.isFirstTurn, st.inExtraBeginningPhase))
      (fun _ _ _ _ _ _ => rfl), hstep]
    rfl
  exact ⟨congrArg Prod.fst h1, congrArg (Prod.fst ∘ Prod.snd) h1, congrArg (Prod.snd ∘ Prod.snd) h1⟩

private theorem allocObject_turnFields (g : Game) (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (isCommander : Bool := false) :
    let g' := (g.allocObject printed owner zone (isCommander := isCommander)).1
    g'.turnNumber = g.turnNumber ∧
    g'.isFirstTurn = g.isFirstTurn ∧
    g'.inExtraBeginningPhase = g.inExtraBeginningPhase := by
  unfold allocObject
  exact change_materializeObject_turnFields g _

private theorem array_foldl_turnFields {α : Type} (xs : Array α) (g : Game)
    (f : Game → α → Game)
    (hf : ∀ st x,
      (f st x).turnNumber = st.turnNumber ∧
      (f st x).isFirstTurn = st.isFirstTurn ∧
      (f st x).inExtraBeginningPhase = st.inExtraBeginningPhase) :
    (xs.foldl f g).turnNumber = g.turnNumber ∧
    (xs.foldl f g).isFirstTurn = g.isFirstTurn ∧
    (xs.foldl f g).inExtraBeginningPhase = g.inExtraBeginningPhase := by
  rw [← Array.foldl_toList]
  have h : ∀ (ls : List α) (st : Game),
      (ls.foldl f st).turnNumber = st.turnNumber ∧
      (ls.foldl f st).isFirstTurn = st.isFirstTurn ∧
      (ls.foldl f st).inExtraBeginningPhase = st.inExtraBeginningPhase := by
    intro ls
    induction ls with
    | nil => intro st; exact ⟨rfl, rfl, rfl⟩
    | cons x rest ih =>
      intro st
      simp only [List.foldl_cons]
      have h1 := hf st x
      have h2 := ih (f st x)
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  exact h xs.toList g

end Game

namespace Start

/-- CR 103.8: Materializing a seat preserves `turnNumber`, `isFirstTurn`, and
`inExtraBeginningPhase`. -/
theorem materializeSeat_ok_firstTurn (g g' : Game) (seatIdx : Nat) (seat : Seat)
    (teamSize : Nat)
    (hok : Start.materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.turnNumber = g.turnNumber ∧
    g'.isFirstTurn = g.isFirstTurn ∧
    g'.inExtraBeginningPhase = g.inExtraBeginningPhase := by
  unfold Start.materializeSeat at hok
  by_cases hemp : seat.deck.isEmpty
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hok
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hok
    cases hval : validateDeck g.format seat.deck with
    | error e =>
      rw [hval] at hok
      simp [throw, throwThe, MonadExceptOf.throw] at hok
    | ok _ =>
      rw [hval] at hok
      simp only [pure, Except.pure] at hok
      have hstep : ∀ (pl : Player) (hcompOk : Game),
          hcompOk = (seat.commanders.foldl (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
            (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1)
              (g.change (.addPlayer pl)))) →
          hcompOk.turnNumber = g.turnNumber ∧
          hcompOk.isFirstTurn = g.isFirstTurn ∧
          hcompOk.inExtraBeginningPhase = g.inExtraBeginningPhase := by
        intro pl hcompOk heq
        rw [heq]
        have h1 := Game.change_addPlayer_turnFields g pl
        have h2 := Game.array_foldl_turnFields seat.deck (g.change (.addPlayer pl))
          (fun st card => (st.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1)
          (fun st card => Game.allocObject_turnFields st card ⟨seatIdx⟩ (.library ⟨seatIdx⟩))
        have h3 := Game.array_foldl_turnFields seat.commanders
          (seat.deck.foldl (fun st card => (st.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1)
            (g.change (.addPlayer pl)))
          (fun st cmd => (st.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
          (fun st cmd => Game.allocObject_turnFields st cmd ⟨seatIdx⟩ .command (isCommander := true))
        exact ⟨h3.1.trans (h2.1.trans h1.1),
               h3.2.1.trans (h2.2.1.trans h1.2.1),
               h3.2.2.trans (h2.2.2.trans h1.2.2)⟩
      cases hcomp : seat.companion with
      | none =>
        simp only [hcomp, Except.ok.injEq] at hok
        exact hstep _ g' hok.symm
      | some comp =>
        simp only [hcomp] at hok
        cases hvc : validateCompanion comp (seat.deck ++ seat.commanders) with
        | error e =>
          rw [hvc] at hok
          simp [throw, throwThe, MonadExceptOf.throw] at hok
        | ok _ =>
          rw [hvc] at hok
          simp only [Except.ok.injEq] at hok
          exact hstep _ g' hok.symm

private theorem materializeAllSeatsLoop_ok_firstTurn (cfg : StartConfig) (i : Nat) :
    ∀ (g g' : Game),
      Start.materializeAllSeatsLoop cfg g i = .ok g' →
      g'.turnNumber = g.turnNumber ∧
      g'.isFirstTurn = g.isFirstTurn ∧
      g'.inExtraBeginningPhase = g.inExtraBeginningPhase := by
  intro g g' hok
  unfold Start.materializeAllSeatsLoop at hok
  by_cases hi : i < cfg.seats.size
  · simp only [hi, ↓reduceDIte] at hok
    cases hm : Start.materializeSeat g i cfg.seats[i] (teamSize := Start.seatTeamSize cfg.seats i) with
    | error e =>
      rw [hm] at hok
      cases hok
    | ok g1 =>
      rw [hm] at hok
      have h1 := materializeSeat_ok_firstTurn g g1 i cfg.seats[i]
        (Start.seatTeamSize cfg.seats i) hm
      have h2 := materializeAllSeatsLoop_ok_firstTurn cfg (i + 1) g1 g' hok
      exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩
  · simp only [hi, ↓reduceDIte, Except.ok.injEq] at hok
    subst hok
    exact ⟨rfl, rfl, rfl⟩
termination_by cfg.seats.size - i

/-- CR 103.8: Materializing all seats from the initial game preserves
`turnNumber = 1`, `isFirstTurn = true`, and `inExtraBeginningPhase = false`. -/
theorem materializeAllSeats_ok_firstTurn (cfg : StartConfig) (g0 g : Game)
    (hok : Start.materializeAllSeats cfg g0 = .ok g) :
    g.turnNumber = g0.turnNumber ∧
    g.isFirstTurn = g0.isFirstTurn ∧
    g.inExtraBeginningPhase = g0.inExtraBeginningPhase :=
  materializeAllSeatsLoop_ok_firstTurn cfg 0 g0 g hok

end Start

namespace Game

/-- CR 103.8: When all opening-hand actions are complete (`rest = #[]`),
`awaitingOpeningBegin = true`, `postRestartEnter = #[]`, and the starting
player is still in the game, `continueOpeningBeginWith` clears
`awaitingOpeningBegin`, logs `"<startingPlayer> takes the first turn"`, and
starts Turn 1 via `beginTurnWith` with `activePlayer = g.startingPlayer` and
`isFirstTurn = g.isFirstTurn`. -/
theorem continueOpeningBeginWith_empty_starts_firstTurn (g : Game) (drain : TrampolineDrain)
    (haw : g.awaitingOpeningBegin = true)
    (hliv : g.stillInGame g.startingPlayer = true)
    (hpost : g.postRestartEnter.isEmpty = true) :
    let g1 := g.change (.awaitingOpeningBegin false)
    let g2 := g1.logMsg s!"{g1.playerName g1.startingPlayer} takes the first turn"
    g.continueOpeningBeginWith drain #[] = g2.beginTurnWith drain ∧
    g2.startingPlayer = g.startingPlayer ∧
    g2.activePlayer = g.activePlayer ∧
    g2.isFirstTurn = g.isFirstTurn ∧
    g2.turnNumber = g.turnNumber := by
  have hft1 : firstTurnFields (g.change (.awaitingOpeningBegin false)) = firstTurnFields g :=
    change_pregame_firstTurnFields g (.awaitingOpeningBegin false) rfl
  have hft2 : firstTurnFields ((g.change (.awaitingOpeningBegin false)).logMsg
      s!"{(g.change (.awaitingOpeningBegin false)).playerName (g.change (.awaitingOpeningBegin false)).startingPlayer} takes the first turn") =
      firstTurnFields g := by
    have hlog := change_pregame_firstTurnFields (g.change (.awaitingOpeningBegin false))
      (.logMsg s!"{(g.change (.awaitingOpeningBegin false)).playerName (g.change (.awaitingOpeningBegin false)).startingPlayer} takes the first turn") rfl
    exact hlog.trans hft1
  have hpost1 : (g.change (.awaitingOpeningBegin false)).postRestartEnter = g.postRestartEnter :=
    change_pregame_postRestartEnter g (.awaitingOpeningBegin false) rfl (by intro h; cases h)
  refine ⟨?_, congrArg FirstTurnFields.startingPlayer hft2,
    congrArg FirstTurnFields.activePlayer hft2,
    congrArg FirstTurnFields.isFirstTurn hft2,
    congrArg FirstTurnFields.turnNumber hft2⟩
  unfold continueOpeningBeginWith
  simp only [Array.size_empty, Nat.lt_irrefl, ↓reduceDIte, haw, ↓reduceIte, hliv,
    bne_self_eq_false, Bool.false_eq_true, hpost1, hpost, Bool.not_true]

/-- CR 103.8 / 800.4a: If `g.startingPlayer` left the game during pregame
(`stillInGame = false`) and `nextLiving g.startingPlayer ≠ g.startingPlayer`,
`continueOpeningBeginWith` transfers both `startingPlayer` and `activePlayer`
to `g.nextLiving g.startingPlayer` before beginning Turn 1. -/
theorem continueOpeningBeginWith_empty_departed_startingPlayer_transfers
    (g : Game) (drain : TrampolineDrain)
    (haw : g.awaitingOpeningBegin = true)
    (hdead : g.stillInGame g.startingPlayer = false)
    (hne : g.nextLiving g.startingPlayer ≠ g.startingPlayer)
    (hpost : g.postRestartEnter.isEmpty = true) :
    let sp := g.nextLiving g.startingPlayer
    let g1 := g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp]
    let g2 := g1.logMsg s!"{g1.playerName g1.startingPlayer} takes the first turn"
    g.continueOpeningBeginWith drain #[] = g2.beginTurnWith drain ∧
    g2.startingPlayer = sp ∧
    g2.activePlayer = sp ∧
    g2.isFirstTurn = g.isFirstTurn := by
  let sp := g.nextLiving g.startingPlayer
  have hbne : (g.nextLiving g.startingPlayer != g.startingPlayer) = true := bne_iff_ne.mpr hne
  have hchanges : g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp] =
      ((g.change (.awaitingOpeningBegin false)).change (.startingPlayer sp)).change (.priority sp) := by
    unfold changes
    rw [← Array.foldl_toList]
    rfl
  have hft1 : firstTurnFields (g.change (.awaitingOpeningBegin false)) = firstTurnFields g :=
    change_pregame_firstTurnFields g (.awaitingOpeningBegin false) rfl
  have hft2 : firstTurnFields ((g.change (.awaitingOpeningBegin false)).change (.startingPlayer sp)) =
      { firstTurnFields g with startingPlayer := sp, activePlayer := sp } := by
    unfold change applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_startingPlayer_firstTurn]
    change { firstTurnFields (g.change (.awaitingOpeningBegin false)) with
        startingPlayer := sp, activePlayer := sp } = _
    rw [hft1]
  have hft3 : firstTurnFields (g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp]) =
      { firstTurnFields g with startingPlayer := sp, activePlayer := sp } := by
    rw [hchanges]
    exact (change_pregame_firstTurnFields _ (.priority sp) rfl).trans hft2
  have hft4 : firstTurnFields ((g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp]).logMsg
      s!"{(g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp]).playerName (g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp]).startingPlayer} takes the first turn") =
      { firstTurnFields g with startingPlayer := sp, activePlayer := sp } :=
    (change_pregame_firstTurnFields _ (.logMsg _) rfl).trans hft3
  have hpost1 : (g.changes #[.awaitingOpeningBegin false, .startingPlayer sp, .priority sp]).postRestartEnter =
      g.postRestartEnter := by
    rw [hchanges]
    have hp1 := change_pregame_postRestartEnter g (.awaitingOpeningBegin false) rfl (by intro h; cases h)
    have hp2 : ((g.change (.awaitingOpeningBegin false)).change (.startingPlayer sp)).postRestartEnter =
        (g.change (.awaitingOpeningBegin false)).postRestartEnter := by
      unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_ft (·.postRestartEnter) (fun _ _ _ _ _ _ => rfl)]; rfl
    have hp3 := change_pregame_postRestartEnter ((g.change (.awaitingOpeningBegin false)).change (.startingPlayer sp))
      (.priority sp) rfl (by intro h; cases h)
    exact hp3.trans (hp2.trans hp1)
  refine ⟨?_, congrArg FirstTurnFields.startingPlayer hft4,
    congrArg FirstTurnFields.activePlayer hft4,
    congrArg FirstTurnFields.isFirstTurn hft4⟩
  unfold continueOpeningBeginWith
  simp only [Array.size_empty, Nat.lt_irrefl, ↓reduceDIte, haw, ↓reduceIte, hdead,
    Bool.false_eq_true, hbne]
  have hpost1' : (g.changes #[.awaitingOpeningBegin false,
      .startingPlayer (g.nextLiving g.startingPlayer),
      .priority (g.nextLiving g.startingPlayer)]).postRestartEnter = g.postRestartEnter := hpost1
  simp only [hpost1', hpost, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- CR 103.8: When all players have kept opening hands and no CR 103.6
opening-hand candidates exist, `finishOpeningHandsWith` starts the starting
player's first turn via `beginTurnWith` with `activePlayer = g.startingPlayer`
and `isFirstTurn = g.isFirstTurn`. -/
theorem finishOpeningHandsWith_no_candidates_starts_firstTurn (g : Game) (drain : TrampolineDrain)
    (hliv : g.stillInGame g.startingPlayer = true)
    (hpost : g.postRestartEnter.isEmpty = true)
    (hact : g.activePlayer = g.startingPlayer)
    (hnoCand : (g.changes #[.pending .none, .mulliganToDeclare #[], .willMulligan #[],
        .mulliganToBottom #[], .awaitingOpeningBegin true]).openingBeginCandidates = #[]) :
    let gPre := g.changes #[.pending .none, .mulliganToDeclare #[], .willMulligan #[],
      .mulliganToBottom #[], .awaitingOpeningBegin true]
    let g1 := gPre.change (.awaitingOpeningBegin false)
    let g2 := g1.logMsg s!"{g1.playerName g1.startingPlayer} takes the first turn"
    g.finishOpeningHandsWith drain = g2.beginTurnWith drain ∧
    g2.startingPlayer = g.startingPlayer ∧
    g2.activePlayer = g.startingPlayer ∧
    g2.isFirstTurn = g.isFirstTurn ∧
    g2.turnNumber = g.turnNumber := by
  let gPre := g.changes #[.pending .none, .mulliganToDeclare #[], .willMulligan #[],
    .mulliganToBottom #[], .awaitingOpeningBegin true]
  have hpreEq : gPre =
      ((((g.change (.pending .none)).change (.mulliganToDeclare #[])).change (.willMulligan #[])).change
        (.mulliganToBottom #[])).change (.awaitingOpeningBegin true) := by
    dsimp only [gPre]; unfold changes; rw [← Array.foldl_toList]; rfl
  have hftPre : firstTurnFields gPre = firstTurnFields g := by
    rw [hpreEq]
    exact (change_pregame_firstTurnFields _ _ rfl).trans <|
      (change_pregame_firstTurnFields _ _ rfl).trans <|
      (change_pregame_firstTurnFields _ _ rfl).trans <|
      (change_pregame_firstTurnFields _ _ rfl).trans
      (change_pregame_firstTurnFields _ _ rfl)
  have hawPre : gPre.awaitingOpeningBegin = true := by
    rw [hpreEq]; exact change_awaitingOpeningBegin_eq _ true
  have hpostPre : gPre.postRestartEnter.isEmpty = true := by
    rw [hpreEq]
    have h1 := change_pregame_postRestartEnter g (.pending .none) rfl (by intro h; cases h)
    have h2 := change_pregame_postRestartEnter (g.change (.pending .none))
      (.mulliganToDeclare #[]) rfl (by intro h; cases h)
    have h3 := change_pregame_postRestartEnter ((g.change (.pending .none)).change (.mulliganToDeclare #[]))
      (.willMulligan #[]) rfl (by intro h; cases h)
    have h4 := change_pregame_postRestartEnter (((g.change (.pending .none)).change (.mulliganToDeclare #[])).change (.willMulligan #[]))
      (.mulliganToBottom #[]) rfl (by intro h; cases h)
    have h5 := change_pregame_postRestartEnter ((((g.change (.pending .none)).change (.mulliganToDeclare #[])).change (.willMulligan #[])).change (.mulliganToBottom #[]))
      (.awaitingOpeningBegin true) rfl (by intro h; cases h)
    rw [h5, h4, h3, h2, h1]; exact hpost
  have hlivPre : gPre.stillInGame gPre.startingPlayer = true := by
    have hsp : gPre.startingPlayer = g.startingPlayer := congrArg FirstTurnFields.startingPlayer hftPre
    have hpl : gPre.players = g.players := congrArg FirstTurnFields.players hftPre
    rw [hsp]
    unfold stillInGame playerOf HasPlayer
    simp only [hpl]
    exact hliv
  have hcont := continueOpeningBeginWith_empty_starts_firstTurn gPre drain hawPre hlivPre hpostPre
  unfold finishOpeningHandsWith applyOpeningHandActionsWith
  change gPre.continueOpeningBeginWith drain gPre.openingBeginCandidates = _ ∧ _
  rw [hnoCand]
  refine ⟨hcont.1,
    hcont.2.1.trans (congrArg FirstTurnFields.startingPlayer hftPre),
    hcont.2.2.1.trans ((congrArg FirstTurnFields.activePlayer hftPre).trans hact),
    hcont.2.2.2.1.trans (congrArg FirstTurnFields.isFirstTurn hftPre),
    hcont.2.2.2.2.trans (congrArg FirstTurnFields.turnNumber hftPre)⟩

/-- CR 103.8 / 103.5: Once every living player has kept an opening hand
(`playersStillDecidingMulligan = #[]`) and `!g.over`, `beginMulliganRoundWith`
transitions directly to `finishOpeningHandsWith`. -/
theorem beginMulliganRoundWith_all_kept_starts_firstTurn (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) (hnone : g.playersStillDecidingMulligan = #[]) :
    g.beginMulliganRoundWith drain = g.finishOpeningHandsWith drain := by
  unfold beginMulliganRoundWith
  simp [hover, hnone]

/-- CR 103.8 / 728.1: When post-restart battlefield entry completes
(`entries = #[]`, `entered = #[]`, unpaused), `continuePostRestartEnterWith`
logs `"<startingPlayer> takes the first turn"` and starts Turn 1 via
`beginTurnWith`. -/
theorem continuePostRestartEnterWith_done_starts_firstTurn (g : Game) (drain : TrampolineDrain)
    (hnp : g.sbaPaused = false) (hpend : g.pending = .none) :
    g.continuePostRestartEnterWith drain #[] #[] none =
      (g.logMsg s!"{g.playerName g.startingPlayer} takes the first turn").beginTurnWith drain := by
  unfold continuePostRestartEnterWith
  simp only [hnp, hpend]
  change (if (Pending.none != Pending.none) = true then _ else _) = _
  have hne : (Pending.none != Pending.none) = false := rfl
  rw [hne]
  rfl

/-! ## Section 2: CR 103.8a — Two-Player First-Turn Draw Skip & Turn Transitions -/

/-- CR 103.8 / 500.8: Inside an additional beginning phase
(`inExtraBeginningPhase = true`), `skipsFirstDraw` is unconditionally `false`. -/
theorem skipsFirstDraw_false_of_inExtraBeginningPhase (g : Game)
    (hextra : g.inExtraBeginningPhase = true) :
    g.skipsFirstDraw = false := by
  unfold skipsFirstDraw
  simp [hextra]

/-- Contrapositive: whenever `g.skipsFirstDraw = true`, the game is NOT in an
additional beginning phase (`g.inExtraBeginningPhase = false`). -/
theorem skipsFirstDraw_implies_not_inExtraBeginningPhase (g : Game)
    (hsk : g.skipsFirstDraw = true) :
    g.inExtraBeginningPhase = false := by
  cases hex : g.inExtraBeginningPhase with
  | false => rfl
  | true =>
    have hf := skipsFirstDraw_false_of_inExtraBeginningPhase g hex
    exact absurd (hf.symm.trans hsk) (by decide)

/-- CR 103.8 / 500.8: Inside a post-combat additional beginning phase
(`inCombatExtraBeginningPhase = true`), `skipsFirstDraw` is unconditionally `false`. -/
theorem skipsFirstDraw_false_of_inCombatExtraBeginningPhase (g : Game)
    (hextra : g.inCombatExtraBeginningPhase = true) :
    g.skipsFirstDraw = false := by
  unfold skipsFirstDraw
  simp [hextra]

/-- Contrapositive: whenever `g.skipsFirstDraw = true`, the game is NOT in a
post-combat additional beginning phase (`g.inCombatExtraBeginningPhase = false`). -/
theorem skipsFirstDraw_implies_not_inCombatExtraBeginningPhase (g : Game)
    (hsk : g.skipsFirstDraw = true) :
    g.inCombatExtraBeginningPhase = false := by
  cases hex : g.inCombatExtraBeginningPhase with
  | false => rfl
  | true =>
    have hf := skipsFirstDraw_false_of_inCombatExtraBeginningPhase g hex
    exact absurd (hf.symm.trans hsk) (by decide)

private theorem areTeammates_false_of_solo_ft (g : Game)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none) (a b : PlayerId) :
    g.areTeammates a b = false := by
  have hno : g.players.any (·.teammate.isSome) = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    rw [Array.any_eq_true] at htrue
    rcases htrue with ⟨i, hi, hsome⟩
    have hnone := hsolo g.players[i] (Array.getElem_mem hi)
    simp [hnone] at hsome
  unfold areTeammates
  simp [hno]

private theorem foldl_solo_teamReps_size_ft (g : Game)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (xs : List Player) (reps : Array PlayerId)
    (hnd : (xs.map Player.id).Nodup)
    (hdisj : ∀ pl ∈ xs, pl.id ∉ reps.toList) :
    (xs.foldl (fun (acc : Array PlayerId) (pl : Player) =>
      if acc.any (fun r => r == pl.id || g.areTeammates r pl.id) then acc
      else acc.push pl.id) reps).size = reps.size + xs.length := by
  induction xs generalizing reps with
  | nil => simp
  | cons pl rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnotIn : pl.id ∉ reps.toList := hdisj pl (by simp)
    have hany : reps.any (fun r => r == pl.id || g.areTeammates r pl.id) = false := by
      apply Bool.eq_false_iff.mpr
      intro htrue
      rw [Array.any_eq_true] at htrue
      rcases htrue with ⟨i, hi, hor⟩
      rw [areTeammates_false_of_solo_ft g hsolo, Bool.or_false] at hor
      have heq : reps[i] = pl.id := beq_iff_eq.mp hor
      exact hnotIn (heq ▸ Array.mem_toList_iff.mpr (Array.getElem_mem hi))
    simp only [List.foldl_cons, hany, Bool.false_eq_true, ↓reduceIte]
    have hdisj' : ∀ q ∈ rest, q.id ∉ (reps.push pl.id).toList := by
      intro q hq hmem
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hin | heq
      · exact hdisj q (by simp [hq]) hin
      · exact hnd.1 (heq ▸ List.mem_map_of_mem hq)
    rw [ih (reps.push pl.id) hnd.2 hdisj', Array.size_push]
    simp only [List.length_cons]
    omega

private theorem players_ids_nodup_of_aligned_ft (g : Game)
    (halign : PlayerSeatsAligned g.players) :
    (g.players.toList.map Player.id).Nodup := by
  have hmap : g.players.toList.map Player.id =
      (List.range g.players.size).map PlayerId.mk := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have hi : i < g.players.size := by simpa using h2
      have hget : g.players.toList[i]'(by simpa using hi) = g.players[i]'hi := rfl
      rw [hget]
      exact player_id_eq_of_aligned_ft halign i hi
  rw [hmap]
  exact List.Pairwise.map PlayerId.mk (fun _ _ hne heq => hne (PlayerId.mk.inj heq)) List.nodup_range

private theorem solo_teamReps_size_ft (g : Game)
    (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none) :
    (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = g.players.size := by
  have hnd := players_ids_nodup_of_aligned_ft g halign
  rw [← Array.foldl_toList, foldl_solo_teamReps_size_ft g hsolo g.players.toList #[] hnd (by simp)]
  simp

/-- CR 103.8a: Exact biconditional characterization of `Game.skipsFirstDraw` in
any aligned two-player solo game: the draw step is skipped if and only if the
game is not in an additional beginning phase, the active player is the starting
player, and it is still the first turn (`isFirstTurn = true`). -/
theorem skipsFirstDraw_two_player_solo_iff (g : Game)
    (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (h2 : g.players.size = 2) :
    g.skipsFirstDraw = true ↔
      g.inExtraBeginningPhase = false ∧
      g.inCombatExtraBeginningPhase = false ∧
      g.activePlayer = g.startingPlayer ∧
      g.isFirstTurn = true := by
  have htc : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = 2 := by
    rw [solo_teamReps_size_ft g halign hsolo, h2]
  unfold skipsFirstDraw
  cases hex : g.inExtraBeginningPhase <;> cases hcex : g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_left htc]
    simp only [h2, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    by_cases hact : g.activePlayer = g.startingPlayer
    · simp [hact]
    · have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hact
      simp [hact, hbeq, areTeammates_false_of_solo_ft g hsolo]
  · simp
  · simp
  · simp

/-- CR 103.8a: In a two-player solo game, once `isFirstTurn = false` (e.g., on
the starting player's second turn or an extra turn), `skipsFirstDraw = false`. -/
theorem skipsFirstDraw_two_player_solo_second_turn_false (g : Game)
    (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (h2 : g.players.size = 2) (hnf : g.isFirstTurn = false) :
    g.skipsFirstDraw = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have h := (skipsFirstDraw_two_player_solo_iff g halign hsolo h2).mp htrue
  exact Bool.noConfusion (hnf.symm.trans h.2.2.2)

/-- CR 103.8a: In any solo game (`∀ pl ∈ g.players, pl.teammate = none`),
applying `applyTurnBeganEvent` (for the opponent's first turn, any later
regular turn, or any extra turn) clears `isFirstTurn := false`, sets
`activePlayer := player`, increments `turnNumber`, and clears
`inExtraBeginningPhase := false`. -/
theorem applyTurnBeganEvent_solo_clears_isFirstTurn (g : Game)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (priorLimit : Nat) (player : PlayerId) (extra : Bool) :
    let g' := g.applyTurnBeganEvent priorLimit player extra
    g'.isFirstTurn = false ∧
    g'.activePlayer = player ∧
    g'.turnNumber = g.turnNumber + 1 ∧
    g'.inExtraBeginningPhase = false ∧
    g'.startingPlayer = g.startingPlayer ∧
    g'.players.size = g.players.size := by
  have hsame : (if hseats : 0 < (g.currentSharedTurnState (some priorLimit)).1.size then
      extra == (g.currentSharedTurnState (some priorLimit)).2 &&
        g.areTeammates ((g.currentSharedTurnState (some priorLimit)).1[0]'hseats) player &&
        !(g.currentSharedTurnState (some priorLimit)).1.contains player
    else false) = false := by
    split
    · rw [areTeammates_false_of_solo_ft g hsolo]; simp
    · rfl
  unfold applyTurnBeganEvent
  dsimp only
  simp only [hsame, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  unfold clearSummoningSickFor
  exact ⟨rfl, rfl, rfl, rfl, rfl, Array.size_map⟩

/-- CR 103.8: Once `g.isFirstTurn = false`, `applyTurnBeganEvent` preserves
`isFirstTurn = false` unconditionally (in both solo and team games). -/
theorem applyTurnBeganEvent_preserves_isFirstTurn_false (g : Game)
    (hnf : g.isFirstTurn = false) (priorLimit : Nat) (player : PlayerId) (extra : Bool) :
    (g.applyTurnBeganEvent priorLimit player extra).isFirstTurn = false := by
  unfold applyTurnBeganEvent
  dsimp only
  cases hsame : (if hseats : 0 < (g.currentSharedTurnState (some priorLimit)).1.size then
      extra == (g.currentSharedTurnState (some priorLimit)).2 &&
        g.areTeammates ((g.currentSharedTurnState (some priorLimit)).1[0]'hseats) player &&
        !(g.currentSharedTurnState (some priorLimit)).1.contains player
    else false) with
  | true => simp [hnf]
  | false =>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    unfold clearSummoningSickFor
    rfl

/-- CR 103.8a: `applyTurnEvent (.turnBegan player extra)` in a solo game clears
`isFirstTurn := false` and sets `activePlayer := player`. -/
theorem applyTurnEvent_turnBegan_solo_clears_isFirstTurn (g : Game)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (player : PlayerId) (extra : Bool) :
    let g' := g.applyTurnEvent (.turnBegan player extra)
    g'.isFirstTurn = false ∧
    g'.activePlayer = player ∧
    g'.turnNumber = g.turnNumber + 1 ∧
    g'.inExtraBeginningPhase = false := by
  unfold applyTurnEvent
  dsimp only
  have h := applyTurnBeganEvent_solo_clears_isFirstTurn g hsolo
    (match g.events.back? with
      | some last =>
        if last.change == .rules (.turn (.turnBegan player extra)) then g.events.size - 1 else g.events.size
      | none => 0)
    player extra
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- CR 103.8: Once `g.isFirstTurn = false`, `applyTurnEvent (.turnBegan player extra)`
preserves `isFirstTurn = false`. -/
theorem applyTurnEvent_turnBegan_preserves_isFirstTurn_false (g : Game)
    (hnf : g.isFirstTurn = false) (player : PlayerId) (extra : Bool) :
    (g.applyTurnEvent (.turnBegan player extra)).isFirstTurn = false := by
  unfold applyTurnEvent
  dsimp only
  exact applyTurnBeganEvent_preserves_isFirstTurn_false g hnf _ player extra

/-- CR 103.8a: Immediately after applying any `TurnEvent.turnBegan player extra`
to an aligned two-player solo game (whether moving to the opponent's Turn 2, an
extra turn for the starting player, or any later turn), `skipsFirstDraw` is
`false`. -/
theorem skipsFirstDraw_after_solo_turnBegan_false (g : Game)
    (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (h2 : g.players.size = 2)
    (player : PlayerId) (extra : Bool) :
    (g.applyTurnEvent (.turnBegan player extra)).skipsFirstDraw = false := by
  have hplAux : ∀ (plim : Nat),
      (g.applyTurnBeganEvent plim player extra).players = g.players.map (fun pl =>
        let onNewTeam := pl.id == player || g.areTeammates player pl.id
        if onNewTeam then
          { pl with skipAllCombatThisTurn := pl.skipAllCombatNextTurn, skipAllCombatNextTurn := false }
        else if pl.skipAllCombatThisTurn then
          { pl with skipAllCombatThisTurn := false }
        else pl) := by
    intro plim
    have hsame : (if hseats : 0 < (g.currentSharedTurnState (some plim)).1.size then
        extra == (g.currentSharedTurnState (some plim)).2 &&
          g.areTeammates ((g.currentSharedTurnState (some plim)).1[0]'hseats) player &&
          !(g.currentSharedTurnState (some plim)).1.contains player
      else false) = false := by
      split
      · rw [areTeammates_false_of_solo_ft g hsolo]; simp
      · rfl
    unfold applyTurnBeganEvent
    dsimp only
    simp only [hsame, Bool.false_eq_true, ↓reduceIte]
    unfold clearSummoningSickFor
    rfl
  let g' := g.applyTurnEvent (.turnBegan player extra)
  have hplEq : g'.players = g.players.map (fun pl =>
      let onNewTeam := pl.id == player || g.areTeammates player pl.id
      if onNewTeam then
        { pl with skipAllCombatThisTurn := pl.skipAllCombatNextTurn, skipAllCombatNextTurn := false }
      else if pl.skipAllCombatThisTurn then
        { pl with skipAllCombatThisTurn := false }
      else pl) := by
    dsimp only [g']; unfold applyTurnEvent; dsimp only
    exact hplAux _
  have halign' : PlayerSeatsAligned g'.players := by
    intro i hi
    have hi0 : i < g.players.size := by rw [hplEq, Array.size_map] at hi; exact hi
    have hget : (g'.players[i]'hi) =
        let pl := g.players[i]'hi0
        let onNewTeam := pl.id == player || g.areTeammates player pl.id
        if onNewTeam then
          { pl with skipAllCombatThisTurn := pl.skipAllCombatNextTurn, skipAllCombatNextTurn := false }
        else if pl.skipAllCombatThisTurn then
          { pl with skipAllCombatThisTurn := false }
        else pl := by
      simp only [hplEq, Array.getElem_map]
    rw [hget]
    dsimp only
    split
    · exact halign i hi0
    · split
      · exact halign i hi0
      · exact halign i hi0
  have hsolo' : ∀ pl ∈ g'.players, pl.teammate = none := by
    intro pl hmem
    rw [hplEq] at hmem
    rcases Array.mem_map.mp hmem with ⟨orig, horig, rfl⟩
    have ho := hsolo orig horig
    dsimp only
    split
    · exact ho
    · split <;> exact ho
  have h2' : g'.players.size = 2 := by
    rw [hplEq, Array.size_map, h2]
  have hnf' : g'.isFirstTurn = false :=
    (applyTurnEvent_turnBegan_solo_clears_isFirstTurn g hsolo player extra).1
  exact skipsFirstDraw_two_player_solo_second_turn_false g' halign' hsolo' h2' hnf'

/-! ## Section 3: CR 103.8b — Two-Headed Giant & CR 810.11 N-Headed Giant -/

/-- Canonical four-player Two-Headed Giant seat layout (CR 103.8b / 810.1):
four aligned seats `{0, 1, 2, 3}` partitioned into Team 0 (`{0, 1}`) and
Team 1 (`{2, 3}`) with mutual `teammate` links. -/
structure IsTwoHeadedGiant (g : Game) : Prop where
  size_eq : g.players.size = 4
  aligned : PlayerSeatsAligned g.players
  tm0 : (g.players[0]'(by omega)).teammate = some ⟨1⟩
  tm1 : (g.players[1]'(by omega)).teammate = some ⟨0⟩
  tm2 : (g.players[2]'(by omega)).teammate = some ⟨3⟩
  tm3 : (g.players[3]'(by omega)).teammate = some ⟨2⟩

private theorem array_toList_of_size4 {α : Type} (xs : Array α) (h4 : xs.size = 4) :
    xs.toList = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega), xs[3]'(by omega)] := by
  apply List.ext_getElem
  · simp [h4]
  · intro i h1 h2
    have hi : i < 4 := by simpa using h2
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl

private theorem array_toList_of_size6 {α : Type} (xs : Array α) (h6 : xs.size = 6) :
    xs.toList = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega),
                 xs[3]'(by omega), xs[4]'(by omega), xs[5]'(by omega)] := by
  apply List.ext_getElem
  · simp [h6]
  · intro i h1 h2
    have hi : i < 6 := by simpa using h2
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | 5 => rfl

private theorem array_toList_of_size3 {α : Type} (xs : Array α) (h3 : xs.size = 3) :
    xs.toList = [xs[0]'(by omega), xs[1]'(by omega), xs[2]'(by omega)] := by
  apply List.ext_getElem
  · simp [h3]
  · intro i h1 h2
    have hi : i < 3 := by simpa using h2
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

private theorem array_toList_of_size2 {α : Type} (xs : Array α) (h2 : xs.size = 2) :
    xs.toList = [xs[0]'(by omega), xs[1]'(by omega)] := by
  apply List.ext_getElem
  · simp [h2]
  · intro i h1 h2'
    have hi : i < 2 := by simpa using h2'
    match i with
    | 0 => rfl
    | 1 => rfl

private theorem array_filterMap_eq_of_toList {α β : Type} (xs : Array α) (f : α → Option β)
    (l : List α) (hl : xs.toList = l) :
    xs.filterMap f = (l.filterMap f).toArray := by
  apply Array.toList_inj.mp
  rw [Array.toList_filterMap, hl]

theorem IsTwoHeadedGiant.players_size {g : Game} (h : g.IsTwoHeadedGiant) :
    g.players.size = 4 := h.size_eq

private theorem IsTwoHeadedGiant.any_teammate {g : Game} (h : g.IsTwoHeadedGiant) :
    g.players.any (·.teammate.isSome) = true := by
  have hsz := h.size_eq
  rw [Array.any_eq_true]
  exact ⟨0, by omega, by simp [h.tm0]⟩

private theorem IsTwoHeadedGiant.playersLinked_eq {g : Game} (h : g.IsTwoHeadedGiant)
    (a b : PlayerId) (ha : a.idx < 4) (hb : b.idx < 4) :
    playersLinked g.players a b =
      ((a == ⟨0⟩ && b == ⟨1⟩) || (a == ⟨1⟩ && b == ⟨0⟩) ||
       (a == ⟨2⟩ && b == ⟨3⟩) || (a == ⟨3⟩ && b == ⟨2⟩)) := by
  have hsz := h.size_eq
  unfold playersLinked
  have ha' : a.idx < g.players.size := by omega
  have hb' : b.idx < g.players.size := by omega
  simp only [ha', hb', ↓reduceDIte]
  cases a with | mk i =>
  cases b with | mk j =>
  dsimp only at ha hb
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3
  | 1, 0 | 1, 1 | 1, 2 | 1, 3
  | 2, 0 | 2, 1 | 2, 2 | 2, 3
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    simp [h.tm0, h.tm1, h.tm2, h.tm3]; try decide

/-- CR 103.8b / 810.1: Exact `Game.teamMembers` computation for all four seats
in a Two-Headed Giant game (`#[⟨0⟩, ⟨1⟩]` for Team 0; `#[⟨2⟩, ⟨3⟩]` for Team 1). -/
theorem IsTwoHeadedGiant.teamMembers_eq {g : Game} (h : g.IsTwoHeadedGiant) :
    g.teamMembers ⟨0⟩ = #[⟨0⟩, ⟨1⟩] ∧
    g.teamMembers ⟨1⟩ = #[⟨0⟩, ⟨1⟩] ∧
    g.teamMembers ⟨2⟩ = #[⟨2⟩, ⟨3⟩] ∧
    g.teamMembers ⟨3⟩ = #[⟨2⟩, ⟨3⟩] := by
  have hsz := h.size_eq
  have hany := h.any_teammate
  have hlist := array_toList_of_size4 g.players hsz
  have hid0 : (g.players[0]'(by omega)).id = ⟨0⟩ := player_id_eq_of_aligned_ft h.aligned 0 (by omega)
  have hid1 : (g.players[1]'(by omega)).id = ⟨1⟩ := player_id_eq_of_aligned_ft h.aligned 1 (by omega)
  have hid2 : (g.players[2]'(by omega)).id = ⟨2⟩ := player_id_eq_of_aligned_ft h.aligned 2 (by omega)
  have hid3 : (g.players[3]'(by omega)).id = ⟨3⟩ := player_id_eq_of_aligned_ft h.aligned 3 (by omega)
  have hexp : ∀ (u : PlayerId) (hu : u.idx < 4) (comp : Array PlayerId),
      teamMembersExpand g.players u comp =
        ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
          if !acc.contains pid &&
            ((u == ⟨0⟩ && pid == ⟨1⟩) || (u == ⟨1⟩ && pid == ⟨0⟩) ||
             (u == ⟨2⟩ && pid == ⟨3⟩) || (u == ⟨3⟩ && pid == ⟨2⟩))
          then acc.push pid else acc) comp := by
    intro u hu comp
    unfold teamMembersExpand
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2, hid3,
      h.playersLinked_eq u ⟨0⟩ hu (by decide),
      h.playersLinked_eq u ⟨1⟩ hu (by decide),
      h.playersLinked_eq u ⟨2⟩ hu (by decide),
      h.playersLinked_eq u ⟨3⟩ hu (by decide)]
  have hfilt : ∀ (comp : Array PlayerId),
      g.players.filterMap (fun pl => if comp.contains pl.id then some pl.id else none) =
        (([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).filterMap
          (fun pid => if comp.contains pid then some pid else none)).toArray := by
    intro comp
    rw [array_filterMap_eq_of_toList g.players _ _ hlist]
    simp only [List.filterMap_cons, List.filterMap_nil, hid0, hid1, hid2, hid3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [teamMembers_eq_of_any_ft g ⟨0⟩ 4 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨0⟩] 0 4 (by decide) ⟨0⟩ rfl, hexp ⟨0⟩ (by decide) #[⟨0⟩]]
    have hc1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨0⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨0⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨0⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨0⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨0⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc1, teamMembersLoop_step_ft g.players #[⟨0⟩, ⟨1⟩] 1 3 (by decide) ⟨1⟩ rfl, hexp ⟨1⟩ (by decide) #[⟨0⟩, ⟨1⟩]]
    have hc2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨1⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨1⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨1⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨1⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨0⟩, ⟨1⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc2, teamMembersLoop_stop_ft g.players #[⟨0⟩, ⟨1⟩] 2 2 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  · rw [teamMembers_eq_of_any_ft g ⟨1⟩ 4 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨1⟩] 0 4 (by decide) ⟨1⟩ rfl, hexp ⟨1⟩ (by decide) #[⟨1⟩]]
    have hc1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨1⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨1⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨1⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨1⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨1⟩] = #[⟨1⟩, ⟨0⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc1, teamMembersLoop_step_ft g.players #[⟨1⟩, ⟨0⟩] 1 3 (by decide) ⟨0⟩ rfl, hexp ⟨0⟩ (by decide) #[⟨1⟩, ⟨0⟩]]
    have hc2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨0⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨0⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨0⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨0⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨1⟩, ⟨0⟩] = #[⟨1⟩, ⟨0⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc2, teamMembersLoop_stop_ft g.players #[⟨1⟩, ⟨0⟩] 2 2 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  · rw [teamMembers_eq_of_any_ft g ⟨2⟩ 4 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨2⟩] 0 4 (by decide) ⟨2⟩ rfl, hexp ⟨2⟩ (by decide) #[⟨2⟩]]
    have hc1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨2⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨2⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨2⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨2⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨2⟩] = #[⟨2⟩, ⟨3⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc1, teamMembersLoop_step_ft g.players #[⟨2⟩, ⟨3⟩] 1 3 (by decide) ⟨3⟩ rfl, hexp ⟨3⟩ (by decide) #[⟨2⟩, ⟨3⟩]]
    have hc2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨3⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨3⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨3⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨3⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨2⟩, ⟨3⟩] = #[⟨2⟩, ⟨3⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc2, teamMembersLoop_stop_ft g.players #[⟨2⟩, ⟨3⟩] 2 2 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  · rw [teamMembers_eq_of_any_ft g ⟨3⟩ 4 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨3⟩] 0 4 (by decide) ⟨3⟩ rfl, hexp ⟨3⟩ (by decide) #[⟨3⟩]]
    have hc1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨3⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨3⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨3⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨3⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨3⟩] = #[⟨3⟩, ⟨2⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc1, teamMembersLoop_step_ft g.players #[⟨3⟩, ⟨2⟩] 1 3 (by decide) ⟨2⟩ rfl, hexp ⟨2⟩ (by decide) #[⟨3⟩, ⟨2⟩]]
    have hc2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨2⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨2⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨2⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨2⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩))
        then acc.push pid else acc) #[⟨3⟩, ⟨2⟩] = #[⟨3⟩, ⟨2⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [hc2, teamMembersLoop_stop_ft g.players #[⟨3⟩, ⟨2⟩] 2 2 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide

/-- CR 103.8b / 810.1: Every seat in Two-Headed Giant belongs to a team of size `2`. -/
theorem IsTwoHeadedGiant.teamMembers_size {g : Game} (h : g.IsTwoHeadedGiant)
    (p : PlayerId) (hp : p.idx < 4) :
    (g.teamMembers p).size = 2 := by
  rcases h.teamMembers_eq with ⟨h0, h1, h2, h3⟩
  cases p with | mk i =>
  dsimp only at hp
  match i with
  | 0 => rw [h0]; rfl
  | 1 => rw [h1]; rfl
  | 2 => rw [h2]; rfl
  | 3 => rw [h3]; rfl

/-- CR 103.8b / 810.1: Exact teammate relation in a canonical Two-Headed Giant
game (`0 ↔ 1`, `2 ↔ 3`, irreflexive, no cross-team links). -/
theorem IsTwoHeadedGiant.areTeammates_iff {g : Game} (h : g.IsTwoHeadedGiant)
    (a b : PlayerId) (ha : a.idx < 4) :
    g.areTeammates a b = true ↔
      (a = ⟨0⟩ ∧ b = ⟨1⟩) ∨ (a = ⟨1⟩ ∧ b = ⟨0⟩) ∨
      (a = ⟨2⟩ ∧ b = ⟨3⟩) ∨ (a = ⟨3⟩ ∧ b = ⟨2⟩) := by
  rcases h.teamMembers_eq with ⟨h0, h1, h2, h3⟩
  have hany := h.any_teammate
  unfold areTeammates
  simp only [hany, Bool.not_true, Bool.or_false]
  cases a with | mk i =>
  dsimp only at ha
  match i with
  | 0 =>
    rw [h0]
    cases b with | mk j =>
    match j with
    | 0 => decide
    | 1 => simp only [array_contains_playerId_toArray_eq]; decide
    | n + 2 =>
      have hne0 : (PlayerId.mk 0 == PlayerId.mk (n + 2)) = false := beq_false_of_ne (by intro heq; cases heq)
      have hnc : (#[⟨0⟩, ⟨1⟩] : Array PlayerId).contains ⟨n + 2⟩ = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        have hm := (array_contains_playerId_iff_ft #[⟨0⟩, ⟨1⟩] ⟨n + 2⟩).mp hc
        simp at hm
      simp [hne0]
  | 1 =>
    rw [h1]
    cases b with | mk j =>
    match j with
    | 0 => simp only [array_contains_playerId_toArray_eq]; decide
    | 1 => decide
    | n + 2 =>
      have hne1 : (PlayerId.mk 1 == PlayerId.mk (n + 2)) = false := beq_false_of_ne (by intro heq; cases heq)
      have hnc : (#[⟨0⟩, ⟨1⟩] : Array PlayerId).contains ⟨n + 2⟩ = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        have hm := (array_contains_playerId_iff_ft #[⟨0⟩, ⟨1⟩] ⟨n + 2⟩).mp hc
        simp at hm
      simp [hne1]
  | 2 =>
    rw [h2]
    cases b with | mk j =>
    match j with
    | 0 => simp only [array_contains_playerId_toArray_eq]; decide
    | 1 => simp only [array_contains_playerId_toArray_eq]; decide
    | 2 => decide
    | 3 => simp only [array_contains_playerId_toArray_eq]; decide
    | n + 4 =>
      have hne2 : (PlayerId.mk 2 == PlayerId.mk (n + 4)) = false := beq_false_of_ne (by intro heq; cases heq)
      have hnc : (#[⟨2⟩, ⟨3⟩] : Array PlayerId).contains ⟨n + 4⟩ = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        have hm := (array_contains_playerId_iff_ft #[⟨2⟩, ⟨3⟩] ⟨n + 4⟩).mp hc
        simp at hm
      simp [hne2]
  | 3 =>
    rw [h3]
    cases b with | mk j =>
    match j with
    | 0 => simp only [array_contains_playerId_toArray_eq]; decide
    | 1 => simp only [array_contains_playerId_toArray_eq]; decide
    | 2 => simp only [array_contains_playerId_toArray_eq]; decide
    | 3 => decide
    | n + 4 =>
      have hne3 : (PlayerId.mk 3 == PlayerId.mk (n + 4)) = false := beq_false_of_ne (by intro heq; cases heq)
      have hnc : (#[⟨2⟩, ⟨3⟩] : Array PlayerId).contains ⟨n + 4⟩ = false := by
        apply Bool.eq_false_iff.mpr
        intro hc
        have hm := (array_contains_playerId_iff_ft #[⟨2⟩, ⟨3⟩] ⟨n + 4⟩).mp hc
        simp at hm
      simp [hne3]

/-- CR 103.8b: The deduplicated team-representative fold in `skipsFirstDraw`
evaluates to `#[⟨0⟩, ⟨2⟩]` (exact cardinality `2`) in any Two-Headed Giant game. -/
theorem IsTwoHeadedGiant.teamReps_eq {g : Game} (h : g.IsTwoHeadedGiant) :
    g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[⟨0⟩, ⟨2⟩] := by
  have hsz := h.size_eq
  have hlist := array_toList_of_size4 g.players hsz
  have hid0 : (g.players[0]'(by omega)).id = ⟨0⟩ := player_id_eq_of_aligned_ft h.aligned 0 (by omega)
  have hid1 : (g.players[1]'(by omega)).id = ⟨1⟩ := player_id_eq_of_aligned_ft h.aligned 1 (by omega)
  have hid2 : (g.players[2]'(by omega)).id = ⟨2⟩ := player_id_eq_of_aligned_ft h.aligned 2 (by omega)
  have hid3 : (g.players[3]'(by omega)).id = ⟨3⟩ := player_id_eq_of_aligned_ft h.aligned 3 (by omega)
  have h01 : g.areTeammates ⟨0⟩ ⟨1⟩ = true := (h.areTeammates_iff ⟨0⟩ ⟨1⟩ (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)
  have h02 : g.areTeammates ⟨0⟩ ⟨2⟩ = false := by
    apply Bool.eq_false_iff.mpr; intro ht; have := (h.areTeammates_iff ⟨0⟩ ⟨2⟩ (by decide)).mp ht; simp at this
  have h03 : g.areTeammates ⟨0⟩ ⟨3⟩ = false := by
    apply Bool.eq_false_iff.mpr; intro ht; have := (h.areTeammates_iff ⟨0⟩ ⟨3⟩ (by decide)).mp ht; simp at this
  have h23 : g.areTeammates ⟨2⟩ ⟨3⟩ = true :=
    (h.areTeammates_iff ⟨2⟩ ⟨3⟩ (by decide)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  rw [← Array.foldl_toList, hlist]
  have a1 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨1⟩ || g.areTeammates r ⟨1⟩) = true := by
    rw [← Array.any_toList]; simp [h01]
  have a2 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨2⟩ || g.areTeammates r ⟨2⟩) = false := by
    rw [← Array.any_toList]; simp [h02]
  have a3 : ((#[⟨0⟩, ⟨2⟩] : Array PlayerId).any fun r => r == ⟨3⟩ || g.areTeammates r ⟨3⟩) = true := by
    rw [← Array.any_toList]; simp [h03, h23]
  simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2, hid3,
    Array.any_empty, Bool.false_eq_true, ↓reduceIte, array_push_toArray_ft,
    List.nil_append, List.cons_append, a1, a2, a3]

/-- Pure specification of the event-journal fold in `skipsFirstDraw` for the
starting team's non-starting teammate seat (CR 103.8b / 728.1). -/
def firstTurnTeammateFold (g : Game) (sp : PlayerId) (evs : List GameEvent)
    (init : Bool × Array PlayerId := (true, #[])) : Bool × Array PlayerId :=
  evs.foldl (fun (ok, seen) ev =>
    match ev.change with
    | .engine (.startingPlayer _)
    | .engine (.restartGame _ _) => (true, (#[] : Array PlayerId))
    | .rules (.turn (.turnBegan q extra)) =>
      if ok && !extra && g.areTeammates sp q && !seen.contains q then
        (true, seen.push q)
      else
        (false, seen)
    | _ => (ok, seen)) init

private theorem firstTurnTeammateFold_append (g : Game) (sp : PlayerId)
    (l1 l2 : List GameEvent) (init : Bool × Array PlayerId) :
    firstTurnTeammateFold g sp (l1 ++ l2) init =
      firstTurnTeammateFold g sp l2 (firstTurnTeammateFold g sp l1 init) :=
  List.foldl_append

private theorem firstTurnTeammateFold_reset_startingPlayer (g : Game) (sp v : PlayerId)
    (turn : Nat) (b? : Option BatchId) (init : Bool × Array PlayerId) :
    firstTurnTeammateFold g sp [.engine turn (.startingPlayer v) b?] init = (true, #[]) := rfl

private theorem firstTurnTeammateFold_reset_restartGame (g : Game) (sp v : PlayerId)
    (keep : Array (ObjectId × PlayerId)) (turn : Nat) (b? : Option BatchId)
    (init : Bool × Array PlayerId) :
    firstTurnTeammateFold g sp [.engine turn (.restartGame v keep) b?] init = (true, #[]) := rfl

/-- Predicate: `ev` is neither a `.startingPlayer`/`.restartGame` reset nor a
`.turnBegan` event, so `firstTurnTeammateFold` leaves its accumulator unchanged. -/
def isNonTurnBoundaryEvent (ev : GameEvent) : Prop :=
  (∀ v, ev.change ≠ .engine (.startingPlayer v)) ∧
  (∀ v keep, ev.change ≠ .engine (.restartGame v keep)) ∧
  (∀ q extra, ev.change ≠ .rules (.turn (.turnBegan q extra)))

private theorem firstTurnTeammateFold_noop_of_nonBoundary (g : Game) (sp : PlayerId)
    (evs : List GameEvent) (hnb : ∀ ev ∈ evs, isNonTurnBoundaryEvent ev)
    (init : Bool × Array PlayerId) :
    firstTurnTeammateFold g sp evs init = init := by
  induction evs generalizing init with
  | nil => rfl
  | cons ev rest ih =>
    unfold firstTurnTeammateFold
    simp only [List.foldl_cons]
    have h1 := hnb ev (by simp)
    have hstep : (match ev.change with
        | .engine (.startingPlayer _)
        | .engine (.restartGame _ _) => (true, (#[] : Array PlayerId))
        | .rules (.turn (.turnBegan q extra)) =>
          if init.1 && !extra && g.areTeammates sp q && !init.2.contains q then
            (true, init.2.push q)
          else (false, init.2)
        | _ => init) = init := by
      rcases h1 with ⟨hsp, hrg, htb⟩
      cases hc : ev.change with
      | engine ec =>
        cases ec with
        | startingPlayer v => exact absurd hc (hsp v)
        | restartGame v keep => exact absurd hc (hrg v keep)
        | _ => rfl
      | rules re =>
        cases re with
        | turn te =>
          cases te with
          | turnBegan q extra => exact absurd hc (htb q extra)
          | _ => rfl
        | _ => rfl
    rw [hstep]
    exact ih (fun e he => hnb e (by simp [he])) init

private theorem firstTurnTeammateFold_false_sticky (g : Game) (sp : PlayerId)
    (evs : List GameEvent) (hnoReset : ∀ ev ∈ evs,
      (∀ v, ev.change ≠ .engine (.startingPlayer v)) ∧
      (∀ v keep, ev.change ≠ .engine (.restartGame v keep)))
    (seen : Array PlayerId) :
    (firstTurnTeammateFold g sp evs (false, seen)).1 = false := by
  induction evs generalizing seen with
  | nil => rfl
  | cons ev rest ih =>
    unfold firstTurnTeammateFold
    simp only [List.foldl_cons]
    rcases hnoReset ev (by simp) with ⟨hsp, hrg⟩
    cases hc : ev.change with
    | engine ec =>
      cases ec with
      | startingPlayer v => exact absurd hc (hsp v)
      | restartGame v keep => exact absurd hc (hrg v keep)
      | _ => exact ih (fun e he => hnoReset e (by simp [he])) seen
    | rules re =>
      cases re with
      | turn te =>
        cases te with
        | turnBegan q extra =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih (fun e he => hnoReset e (by simp [he])) seen
        | _ => exact ih (fun e he => hnoReset e (by simp [he])) seen
      | _ => exact ih (fun e he => hnoReset e (by simp [he])) seen

private theorem skipsFirstDraw_of_two_reps_ft (g : Game) (r0 r1 : PlayerId)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hreps : g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[r0, r1]) :
    g.skipsFirstDraw =
      if g.players.size > 2 && (g.teamMembers r0).size != (g.teamMembers r1).size then false
      else
        let sp := g.startingPlayer
        if g.activePlayer == sp then g.isFirstTurn
        else if g.areTeammates sp g.activePlayer then
          let p := firstTurnTeammateFold g sp g.events.toList (true, #[])
          p.1 && !p.2.isEmpty
        else false := by
  have h2 : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = 2 := by rw [hreps]; rfl
  have hr0 : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[])[0]'(by omega) = r0 := by simp only [hreps]; rfl
  have hr1 : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[])[1]'(by omega) = r1 := by simp only [hreps]; rfl
  unfold skipsFirstDraw
  simp only [hnoExtra, hnoCombatExtra, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [dite_eq_left h2, hr0, hr1]
  simp only [← Array.foldl_toList, firstTurnTeammateFold]
  rfl

/-- CR 103.8b / 810.6: In a Two-Headed Giant game, the starting team's first
seat (`activePlayer = startingPlayer`, `isFirstTurn = true`, outside an extra
beginning phase) skips the draw step of their first turn. -/
theorem skipsFirstDraw_2hg_starting_firstSeat (g : Game)
    (h2hg : g.IsTwoHeadedGiant)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hact : g.activePlayer = g.startingPlayer)
    (hfirst : g.isFirstTurn = true) :
    g.skipsFirstDraw = true := by
  rw [skipsFirstDraw_of_two_reps_ft g ⟨0⟩ ⟨2⟩ hnoExtra hnoCombatExtra h2hg.teamReps_eq]
  rw [h2hg.size_eq, h2hg.teamMembers_size ⟨0⟩ (by decide), h2hg.teamMembers_size ⟨2⟩ (by decide)]
  simp [hact, hfirst]

/-- CR 103.8b / 810.6: In a Two-Headed Giant game, the starting team's second
seat (`activePlayer = mate`, `areTeammates startingPlayer mate = true`, outside
an extra beginning phase) also skips the draw step of the team's shared first
turn when the sole `turnBegan` since `.startingPlayer` is that teammate's
regular (`extra = false`) shared sub-turn. -/
theorem skipsFirstDraw_2hg_starting_secondSeat_of_shared_firstTurn (g : Game)
    (h2hg : g.IsTwoHeadedGiant)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hsp : g.startingPlayer.idx < 4)
    (hmate : g.areTeammates g.startingPlayer g.activePlayer = true)
    (pre mid post : List GameEvent) (t0 t1 : Nat) (v : PlayerId) (b0? : Option BatchId)
    (cause : EventCause) (b1? : Option BatchId)
    (hevs : g.events.toList =
      pre ++ [.engine t0 (.startingPlayer v) b0?] ++ mid ++
        [.rules t1 (.turn (.turnBegan g.activePlayer false)) cause b1?] ++
        post)
    (hmid : ∀ ev ∈ mid, isNonTurnBoundaryEvent ev)
    (hpost : ∀ ev ∈ post, isNonTurnBoundaryEvent ev) :
    g.skipsFirstDraw = true := by
  have hne : g.activePlayer ≠ g.startingPlayer := by
    intro heq
    rw [heq] at hmate
    have := (h2hg.areTeammates_iff g.startingPlayer g.startingPlayer hsp).mp hmate
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)
  have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hne
  have hfold : firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[]) =
      (true, #[g.activePlayer]) := by
    rw [hevs]
    simp only [firstTurnTeammateFold_append, firstTurnTeammateFold_reset_startingPlayer]
    rw [firstTurnTeammateFold_noop_of_nonBoundary g g.startingPlayer mid hmid]
    have hstep : firstTurnTeammateFold g g.startingPlayer
        [.rules t1 (.turn (.turnBegan g.activePlayer false)) cause b1?]
        (true, #[]) = (true, #[g.activePlayer]) := by
      unfold firstTurnTeammateFold
      simp only [List.foldl_cons, List.foldl_nil, GameEvent.change,
        Bool.not_false, Bool.true_and, hmate, Array.contains_empty, ↓reduceIte]
      rfl
    rw [hstep]
    exact firstTurnTeammateFold_noop_of_nonBoundary g g.startingPlayer post hpost _
  rw [skipsFirstDraw_of_two_reps_ft g ⟨0⟩ ⟨2⟩ hnoExtra hnoCombatExtra h2hg.teamReps_eq]
  rw [h2hg.size_eq, h2hg.teamMembers_size ⟨0⟩ (by decide), h2hg.teamMembers_size ⟨2⟩ (by decide)]
  simp only [show (4 : Nat) > 2 by decide, decide_true, bne_self_eq_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hbeq, hmate, hfold]
  rfl

/-- CR 103.8b / 728.1: In a restarted Two-Headed Giant game (`EngineChange.restartGame`),
the starting team's second seat also skips the draw step of the restarted game's
shared first turn (ignoring pre-restart `turnBegan` events). -/
theorem skipsFirstDraw_2hg_starting_secondSeat_after_restart (g : Game)
    (h2hg : g.IsTwoHeadedGiant)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hsp : g.startingPlayer.idx < 4)
    (hmate : g.areTeammates g.startingPlayer g.activePlayer = true)
    (pre mid post : List GameEvent) (t0 t1 : Nat) (v : PlayerId)
    (keep : Array (ObjectId × PlayerId)) (b0? : Option BatchId)
    (cause : EventCause) (b1? : Option BatchId)
    (hevs : g.events.toList =
      pre ++ [.engine t0 (.restartGame v keep) b0?] ++ mid ++
        [.rules t1 (.turn (.turnBegan g.activePlayer false)) cause b1?] ++
        post)
    (hmid : ∀ ev ∈ mid, isNonTurnBoundaryEvent ev)
    (hpost : ∀ ev ∈ post, isNonTurnBoundaryEvent ev) :
    g.skipsFirstDraw = true := by
  have hne : g.activePlayer ≠ g.startingPlayer := by
    intro heq
    rw [heq] at hmate
    have := (h2hg.areTeammates_iff g.startingPlayer g.startingPlayer hsp).mp hmate
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.symm.trans h2) (by decide)
  have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hne
  have hfold : firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[]) =
      (true, #[g.activePlayer]) := by
    rw [hevs]
    simp only [firstTurnTeammateFold_append, firstTurnTeammateFold_reset_restartGame]
    rw [firstTurnTeammateFold_noop_of_nonBoundary g g.startingPlayer mid hmid]
    have hstep : firstTurnTeammateFold g g.startingPlayer
        [.rules t1 (.turn (.turnBegan g.activePlayer false)) cause b1?]
        (true, #[]) = (true, #[g.activePlayer]) := by
      unfold firstTurnTeammateFold
      simp only [List.foldl_cons, List.foldl_nil, GameEvent.change,
        Bool.not_false, Bool.true_and, hmate, Array.contains_empty, ↓reduceIte]
      rfl
    rw [hstep]
    exact firstTurnTeammateFold_noop_of_nonBoundary g g.startingPlayer post hpost _
  rw [skipsFirstDraw_of_two_reps_ft g ⟨0⟩ ⟨2⟩ hnoExtra hnoCombatExtra h2hg.teamReps_eq]
  rw [h2hg.size_eq, h2hg.teamMembers_size ⟨0⟩ (by decide), h2hg.teamMembers_size ⟨2⟩ (by decide)]
  simp only [show (4 : Nat) > 2 by decide, decide_true, bne_self_eq_false, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, hbeq, hmate, hfold]
  rfl

/-- CR 103.8b / 810.6: In a Two-Headed Giant game, neither player on the
opposing team skips their first draw step. -/
theorem skipsFirstDraw_2hg_opposing_team_false (g : Game)
    (hne : g.activePlayer ≠ g.startingPlayer)
    (hnotMate : g.areTeammates g.startingPlayer g.activePlayer = false) :
    g.skipsFirstDraw = false := by
  have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hne
  unfold skipsFirstDraw
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rfl
      · simp [hbeq, hnotMate]
    · rfl
  · rfl
  · rfl
  · rfl

/-- CR 103.8b / 810.6: On any subsequent turn (or extra turn) of the starting
team's first seat (`isFirstTurn = false`), `skipsFirstDraw = false`. -/
theorem skipsFirstDraw_2hg_starting_firstSeat_laterTurn_false (g : Game)
    (hact : g.activePlayer = g.startingPlayer) (hnf : g.isFirstTurn = false) :
    g.skipsFirstDraw = false := by
  unfold skipsFirstDraw
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rfl
      · simp [hact, hnf]
    · rfl
  · rfl
  · rfl
  · rfl

/-- CR 103.8b / 500.7: Once an extra turn (`extra = true`) begins without a
subsequent `.startingPlayer`/`.restartGame` reset, the starting team's second
seat does not skip their draw step (`skipsFirstDraw = false`). -/
theorem skipsFirstDraw_2hg_starting_secondSeat_extraTurn_false (g : Game)
    (hne : g.activePlayer ≠ g.startingPlayer)
    (pre post : List GameEvent) (t : Nat) (q : PlayerId) (cause : EventCause) (b? : Option BatchId)
    (hevs : g.events.toList = pre ++ [.rules t (.turn (.turnBegan q true)) cause b?] ++ post)
    (hnoReset : ∀ ev ∈ post,
      (∀ v, ev.change ≠ .engine (.startingPlayer v)) ∧
      (∀ v keep, ev.change ≠ .engine (.restartGame v keep))) :
    g.skipsFirstDraw = false := by
  have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hne
  have hfoldFalse : (firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[])).1 = false := by
    rw [hevs]
    simp only [firstTurnTeammateFold_append]
    have hstep : firstTurnTeammateFold g g.startingPlayer
        [.rules t (.turn (.turnBegan q true)) cause b?]
        (firstTurnTeammateFold g g.startingPlayer pre (true, #[])) =
        (false, (firstTurnTeammateFold g g.startingPlayer pre (true, #[])).2) := by
      unfold firstTurnTeammateFold
      simp [GameEvent.change]
    rw [hstep]
    exact firstTurnTeammateFold_false_sticky g g.startingPlayer post hnoReset _
  unfold skipsFirstDraw
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rfl
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        split
        · rw [← Array.foldl_toList]
          change (let p := firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[])
                  p.1 && !p.2.isEmpty) = false
          simp [hfoldFalse]
        · rfl
    · rfl
  · rfl
  · rfl
  · rfl

/-- CR 103.8b / 810.6: Once an opposing-team turn (or non-teammate `turnBegan`,
including the starting seat's own Turn 3) begins without a subsequent reset,
the starting team's second seat does not skip their draw step. -/
theorem skipsFirstDraw_2hg_starting_secondSeat_after_opponent_turn_false (g : Game)
    (hne : g.activePlayer ≠ g.startingPlayer)
    (pre post : List GameEvent) (t : Nat) (q : PlayerId) (extra : Bool)
    (cause : EventCause) (b? : Option BatchId)
    (hnotMate : g.areTeammates g.startingPlayer q = false)
    (hevs : g.events.toList = pre ++ [.rules t (.turn (.turnBegan q extra)) cause b?] ++ post)
    (hnoReset : ∀ ev ∈ post,
      (∀ v, ev.change ≠ .engine (.startingPlayer v)) ∧
      (∀ v keep, ev.change ≠ .engine (.restartGame v keep))) :
    g.skipsFirstDraw = false := by
  have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hne
  have hfoldFalse : (firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[])).1 = false := by
    rw [hevs]
    simp only [firstTurnTeammateFold_append]
    have hstep : firstTurnTeammateFold g g.startingPlayer
        [.rules t (.turn (.turnBegan q extra)) cause b?]
        (firstTurnTeammateFold g g.startingPlayer pre (true, #[])) =
        (false, (firstTurnTeammateFold g g.startingPlayer pre (true, #[])).2) := by
      unfold firstTurnTeammateFold
      simp [GameEvent.change, hnotMate]
    rw [hstep]
    exact firstTurnTeammateFold_false_sticky g g.startingPlayer post hnoReset _
  unfold skipsFirstDraw
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rfl
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        split
        · rw [← Array.foldl_toList]
          change (let p := firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[])
                  p.1 && !p.2.isEmpty) = false
          simp [hfoldFalse]
        · rfl
    · rfl
  · rfl
  · rfl
  · rfl

/-- CR 103.8b / 805.4: When the starting team's second seat `mate` enters the
second half of the team's shared first turn (`currentSharedTurnState = (#[sp], false)`,
`areTeammates sp mate = true`, `extra = false`, `isFirstTurn = true`),
`applyTurnBeganEvent` keeps `sameShared = true`, preserving `isFirstTurn = true`
and `turnNumber` while setting `activePlayer := mate`. -/
theorem applyTurnBeganEvent_2hg_shared_firstTurn_preserves_isFirstTurn (g : Game)
    (priorLimit : Nat) (sp mate : PlayerId)
    (hfirst : g.isFirstTurn = true)
    (hstate : g.currentSharedTurnState (some priorLimit) = (#[sp], false))
    (hmate : g.areTeammates sp mate = true)
    (hne : sp ≠ mate) :
    let g' := g.applyTurnBeganEvent priorLimit mate false
    g'.isFirstTurn = true ∧
    g'.activePlayer = mate ∧
    g'.turnNumber = g.turnNumber := by
  have hnc : (#[sp] : Array PlayerId).contains mate = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have hm := (array_contains_playerId_iff_ft #[sp] mate).mp hc
    simp at hm
    exact hne hm.symm
  have hpos : 0 < (#[sp] : Array PlayerId).size := by simp
  have h0 : (#[sp] : Array PlayerId)[0]'hpos = sp := rfl
  unfold applyTurnBeganEvent
  rw [hstate]
  dsimp only
  rw [dite_eq_left hpos, h0]
  simp only [beq_self_eq_true, hmate, hnc, Bool.not_false, ↓reduceIte, hfirst, Bool.and_self, and_self]

/-- CR 103.8b / 805.4: When a new turn begins that is NOT part of the current
shared turn (e.g., the opposing team's Turn 2 or an extra turn),
`applyTurnBeganEvent` clears `isFirstTurn := false` and increments `turnNumber`. -/
theorem applyTurnBeganEvent_2hg_nonShared_clears_isFirstTurn (g : Game)
    (priorLimit : Nat) (player : PlayerId) (extra : Bool)
    (hnotSame : (if hseats : 0 < (g.currentSharedTurnState (some priorLimit)).1.size then
        extra == (g.currentSharedTurnState (some priorLimit)).2 &&
          g.areTeammates ((g.currentSharedTurnState (some priorLimit)).1[0]'hseats) player &&
          !(g.currentSharedTurnState (some priorLimit)).1.contains player
      else false) = false) :
    let g' := g.applyTurnBeganEvent priorLimit player extra
    g'.isFirstTurn = false ∧
    g'.activePlayer = player ∧
    g'.turnNumber = g.turnNumber + 1 := by
  unfold applyTurnBeganEvent
  dsimp only
  simp only [hnotSame, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  unfold clearSummoningSickFor
  exact ⟨rfl, rfl, rfl⟩

/-- Canonical six-player Three-Headed Giant layout (CR 810.11 / 103.8b):
two equally sized teams of three players (`{0, 1, 2}` and `{3, 4, 5}`). -/
structure IsThreeHeadedGiant (g : Game) : Prop where
  size_eq : g.players.size = 6
  aligned : PlayerSeatsAligned g.players
  tm0 : (g.players[0]'(by omega)).teammate = some ⟨1⟩
  tm1 : (g.players[1]'(by omega)).teammate = some ⟨2⟩
  tm2 : (g.players[2]'(by omega)).teammate = some ⟨0⟩
  tm3 : (g.players[3]'(by omega)).teammate = some ⟨4⟩
  tm4 : (g.players[4]'(by omega)).teammate = some ⟨5⟩
  tm5 : (g.players[5]'(by omega)).teammate = some ⟨3⟩

private theorem IsThreeHeadedGiant.playersLinked_eq {g : Game} (h : g.IsThreeHeadedGiant)
    (a b : PlayerId) (ha : a.idx < 6) (hb : b.idx < 6) :
    playersLinked g.players a b =
      (a != b &&
        (((a.idx < 3 && b.idx < 3) || (a.idx ≥ 3 && b.idx ≥ 3)))) := by
  have hsz := h.size_eq
  unfold playersLinked
  have ha' : a.idx < g.players.size := by omega
  have hb' : b.idx < g.players.size := by omega
  simp only [ha', hb', ↓reduceDIte]
  cases a with | mk i =>
  cases b with | mk j =>
  dsimp only at ha hb
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
    simp [h.tm0, h.tm1, h.tm2, h.tm3, h.tm4, h.tm5]; try decide

private theorem IsThreeHeadedGiant.teamMembers_0_3 {g : Game} (h : g.IsThreeHeadedGiant) :
    g.teamMembers ⟨0⟩ = #[⟨0⟩, ⟨1⟩, ⟨2⟩] ∧
    g.teamMembers ⟨3⟩ = #[⟨3⟩, ⟨4⟩, ⟨5⟩] := by
  have hsz := h.size_eq
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [h.tm0]⟩
  have hlist := array_toList_of_size6 g.players hsz
  have hid0 : (g.players[0]'(by omega)).id = ⟨0⟩ := player_id_eq_of_aligned_ft h.aligned 0 (by omega)
  have hid1 : (g.players[1]'(by omega)).id = ⟨1⟩ := player_id_eq_of_aligned_ft h.aligned 1 (by omega)
  have hid2 : (g.players[2]'(by omega)).id = ⟨2⟩ := player_id_eq_of_aligned_ft h.aligned 2 (by omega)
  have hid3 : (g.players[3]'(by omega)).id = ⟨3⟩ := player_id_eq_of_aligned_ft h.aligned 3 (by omega)
  have hid4 : (g.players[4]'(by omega)).id = ⟨4⟩ := player_id_eq_of_aligned_ft h.aligned 4 (by omega)
  have hid5 : (g.players[5]'(by omega)).id = ⟨5⟩ := player_id_eq_of_aligned_ft h.aligned 5 (by omega)
  have hexp : ∀ (u : PlayerId) (hu : u.idx < 6) (comp : Array PlayerId),
      teamMembersExpand g.players u comp =
        ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
          if !acc.contains pid &&
            (u != pid && ((u.idx < 3 && pid.idx < 3) || (u.idx ≥ 3 && pid.idx ≥ 3)))
          then acc.push pid else acc) comp := by
    intro u hu comp
    unfold teamMembersExpand
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2, hid3, hid4, hid5,
      h.playersLinked_eq u ⟨0⟩ hu (by decide),
      h.playersLinked_eq u ⟨1⟩ hu (by decide),
      h.playersLinked_eq u ⟨2⟩ hu (by decide),
      h.playersLinked_eq u ⟨3⟩ hu (by decide),
      h.playersLinked_eq u ⟨4⟩ hu (by decide),
      h.playersLinked_eq u ⟨5⟩ hu (by decide)]
  have hfilt : ∀ (comp : Array PlayerId),
      g.players.filterMap (fun pl => if comp.contains pl.id then some pl.id else none) =
        (([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).filterMap
          (fun pid => if comp.contains pid then some pid else none)).toArray := by
    intro comp
    rw [array_filterMap_eq_of_toList g.players _ _ hlist]
    simp only [List.filterMap_cons, List.filterMap_nil, hid0, hid1, hid2, hid3, hid4, hid5]
  constructor
  · rw [teamMembers_eq_of_any_ft g ⟨0⟩ 6 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨0⟩] 0 6 (by decide) ⟨0⟩ rfl, hexp ⟨0⟩ (by decide) #[⟨0⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (⟨0⟩ != pid && (((0 : Nat) < 3 && pid.idx < 3) || ((0 : Nat) ≥ 3 && pid.idx ≥ 3)))
        then acc.push pid else acc) #[⟨0⟩] = #[⟨0⟩, ⟨1⟩, ⟨2⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_step_ft g.players #[⟨0⟩, ⟨1⟩, ⟨2⟩] 1 5 (by decide) ⟨1⟩ rfl, hexp ⟨1⟩ (by decide) #[⟨0⟩, ⟨1⟩, ⟨2⟩]]
    have c2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (⟨1⟩ != pid && (((1 : Nat) < 3 && pid.idx < 3) || ((1 : Nat) ≥ 3 && pid.idx ≥ 3)))
        then acc.push pid else acc) #[⟨0⟩, ⟨1⟩, ⟨2⟩] = #[⟨0⟩, ⟨1⟩, ⟨2⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c2, teamMembersLoop_step_ft g.players #[⟨0⟩, ⟨1⟩, ⟨2⟩] 2 4 (by decide) ⟨2⟩ rfl, hexp ⟨2⟩ (by decide) #[⟨0⟩, ⟨1⟩, ⟨2⟩]]
    have c3 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (⟨2⟩ != pid && (((2 : Nat) < 3 && pid.idx < 3) || ((2 : Nat) ≥ 3 && pid.idx ≥ 3)))
        then acc.push pid else acc) #[⟨0⟩, ⟨1⟩, ⟨2⟩] = #[⟨0⟩, ⟨1⟩, ⟨2⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c3, teamMembersLoop_stop_ft g.players #[⟨0⟩, ⟨1⟩, ⟨2⟩] 3 3 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  · rw [teamMembers_eq_of_any_ft g ⟨3⟩ 6 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨3⟩] 0 6 (by decide) ⟨3⟩ rfl, hexp ⟨3⟩ (by decide) #[⟨3⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (⟨3⟩ != pid && (((3 : Nat) < 3 && pid.idx < 3) || ((3 : Nat) ≥ 3 && pid.idx ≥ 3)))
        then acc.push pid else acc) #[⟨3⟩] = #[⟨3⟩, ⟨4⟩, ⟨5⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_step_ft g.players #[⟨3⟩, ⟨4⟩, ⟨5⟩] 1 5 (by decide) ⟨4⟩ rfl, hexp ⟨4⟩ (by decide) #[⟨3⟩, ⟨4⟩, ⟨5⟩]]
    have c2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (⟨4⟩ != pid && (((4 : Nat) < 3 && pid.idx < 3) || ((4 : Nat) ≥ 3 && pid.idx ≥ 3)))
        then acc.push pid else acc) #[⟨3⟩, ⟨4⟩, ⟨5⟩] = #[⟨3⟩, ⟨4⟩, ⟨5⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c2, teamMembersLoop_step_ft g.players #[⟨3⟩, ⟨4⟩, ⟨5⟩] 2 4 (by decide) ⟨5⟩ rfl, hexp ⟨5⟩ (by decide) #[⟨3⟩, ⟨4⟩, ⟨5⟩]]
    have c3 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (⟨5⟩ != pid && (((5 : Nat) < 3 && pid.idx < 3) || ((5 : Nat) ≥ 3 && pid.idx ≥ 3)))
        then acc.push pid else acc) #[⟨3⟩, ⟨4⟩, ⟨5⟩] = #[⟨3⟩, ⟨4⟩, ⟨5⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c3, teamMembersLoop_stop_ft g.players #[⟨3⟩, ⟨4⟩, ⟨5⟩] 3 3 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide

private theorem IsThreeHeadedGiant.teamReps_eq {g : Game} (h : g.IsThreeHeadedGiant) :
    g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[⟨0⟩, ⟨3⟩] := by
  rcases h.teamMembers_0_3 with ⟨htm0, htm3⟩
  have hsz := h.size_eq
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [h.tm0]⟩
  have hlist := array_toList_of_size6 g.players hsz
  have hid0 : (g.players[0]'(by omega)).id = ⟨0⟩ := player_id_eq_of_aligned_ft h.aligned 0 (by omega)
  have hid1 : (g.players[1]'(by omega)).id = ⟨1⟩ := player_id_eq_of_aligned_ft h.aligned 1 (by omega)
  have hid2 : (g.players[2]'(by omega)).id = ⟨2⟩ := player_id_eq_of_aligned_ft h.aligned 2 (by omega)
  have hid3 : (g.players[3]'(by omega)).id = ⟨3⟩ := player_id_eq_of_aligned_ft h.aligned 3 (by omega)
  have hid4 : (g.players[4]'(by omega)).id = ⟨4⟩ := player_id_eq_of_aligned_ft h.aligned 4 (by omega)
  have hid5 : (g.players[5]'(by omega)).id = ⟨5⟩ := player_id_eq_of_aligned_ft h.aligned 5 (by omega)
  have h01 : g.areTeammates ⟨0⟩ ⟨1⟩ = true := by unfold areTeammates; simp [hany, htm0]
  have h02 : g.areTeammates ⟨0⟩ ⟨2⟩ = true := by unfold areTeammates; simp [hany, htm0]
  have h03 : g.areTeammates ⟨0⟩ ⟨3⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have h04 : g.areTeammates ⟨0⟩ ⟨4⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have h05 : g.areTeammates ⟨0⟩ ⟨5⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have h34 : g.areTeammates ⟨3⟩ ⟨4⟩ = true := by unfold areTeammates; simp [hany, htm3]
  have h35 : g.areTeammates ⟨3⟩ ⟨5⟩ = true := by unfold areTeammates; simp [hany, htm3]
  have a1 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨1⟩ || g.areTeammates r ⟨1⟩) = true := by
    rw [← Array.any_toList]; simp [h01]
  have a2 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨2⟩ || g.areTeammates r ⟨2⟩) = true := by
    rw [← Array.any_toList]; simp [h02]
  have a3 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨3⟩ || g.areTeammates r ⟨3⟩) = false := by
    rw [← Array.any_toList]; simp [h03]
  have a4 : ((#[⟨0⟩, ⟨3⟩] : Array PlayerId).any fun r => r == ⟨4⟩ || g.areTeammates r ⟨4⟩) = true := by
    rw [← Array.any_toList]; simp [h04, h34]
  have a5 : ((#[⟨0⟩, ⟨3⟩] : Array PlayerId).any fun r => r == ⟨5⟩ || g.areTeammates r ⟨5⟩) = true := by
    rw [← Array.any_toList]; simp [h05, h35]
  rw [← Array.foldl_toList, hlist]
  simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2, hid3, hid4, hid5,
    Array.any_empty, Bool.false_eq_true, ↓reduceIte, array_push_toArray_ft,
    List.nil_append, List.cons_append, a1, a2, a3, a4, a5]

private theorem firstTurnTeammateFold_distinct_teammate_turns (g : Game) (sp : PlayerId)
    (segs : List (PlayerId × Nat × EventCause × Option BatchId × List GameEvent))
    (seen : Array PlayerId)
    (hmates : ∀ s ∈ segs, g.areTeammates sp s.1 = true)
    (hnodup : (segs.map (·.1)).Nodup)
    (hdisj : ∀ s ∈ segs, s.1 ∉ seen.toList)
    (hnb : ∀ s ∈ segs, ∀ ev ∈ s.2.2.2.2, isNonTurnBoundaryEvent ev) :
    firstTurnTeammateFold g sp
      (segs.flatMap (fun s =>
        [.rules s.2.1 (.turn (.turnBegan s.1 false)) s.2.2.1 s.2.2.2.1] ++ s.2.2.2.2))
      (true, seen) =
    (true, seen ++ (segs.map (·.1)).toArray) := by
  induction segs generalizing seen with
  | nil =>
    simp [firstTurnTeammateFold]
  | cons s rest ih =>
    rcases s with ⟨q, t, cause, b?, post⟩
    simp only [List.flatMap_cons, List.map_cons, List.nodup_cons] at hnodup ⊢
    have hqMate : g.areTeammates sp q = true := hmates (q, t, cause, b?, post) (by simp)
    have hqNotMem : q ∉ seen.toList := hdisj (q, t, cause, b?, post) (by simp)
    have hqNotCont : seen.contains q = false := by
      apply Bool.eq_false_iff.mpr
      intro hc
      exact hqNotMem ((array_contains_playerId_iff_ft seen q).mp hc)
    have hstep : firstTurnTeammateFold g sp
        [.rules t (.turn (.turnBegan q false)) cause b?] (true, seen) =
        (true, seen.push q) := by
      unfold firstTurnTeammateFold
      simp only [List.foldl_cons, List.foldl_nil, GameEvent.change,
        Bool.not_false, Bool.true_and, hqMate, hqNotCont, ↓reduceIte]
    rw [List.append_assoc, firstTurnTeammateFold_append, hstep,
        firstTurnTeammateFold_append,
        firstTurnTeammateFold_noop_of_nonBoundary g sp post (hnb (q, t, cause, b?, post) (by simp))]
    have hrec := ih (seen.push q)
      (fun s' hs' => hmates s' (by simp [hs']))
      hnodup.2
      (fun s' hs' hmem => by
        rw [Array.toList_push] at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hdisj s' (by simp [hs']) h1
        · exact hnodup.1 (h2 ▸ List.mem_map_of_mem hs'))
      (fun s' hs' => hnb s' (by simp [hs']))
    rw [hrec]
    congr 1
    apply Array.toList_inj.mp
    simp [Array.toList_append]

/-- CR 103.8b / 810.11: In any two-team N-Headed Giant game with equally sized
teams (`teamReps = #[r0, r1]` and `(teamMembers r0).size = (teamMembers r1).size`),
the starting team's first seat skips the draw step of their first turn. -/
theorem skipsFirstDraw_equal_two_teams_starting_firstSeat (g : Game)
    (r0 r1 : PlayerId)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hreps : g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[r0, r1])
    (heqSz : (g.teamMembers r0).size = (g.teamMembers r1).size)
    (hact : g.activePlayer = g.startingPlayer)
    (hfirst : g.isFirstTurn = true) :
    g.skipsFirstDraw = true := by
  rw [skipsFirstDraw_of_two_reps_ft g r0 r1 hnoExtra hnoCombatExtra hreps, heqSz]
  simp [hact, hfirst]

/-- CR 103.8b / 810.11 / 728.1: In any two-team N-Headed Giant game with
equally sized teams (`teamReps = #[r0, r1]` and `(teamMembers r0).size = (teamMembers r1).size`),
every non-starting member of the starting team (`activePlayer ≠ startingPlayer`,
`areTeammates startingPlayer activePlayer = true`) skips their first draw step
after any `.startingPlayer` or `.restartGame` reset followed by a non-empty
duplicate-free sequence of regular (`extra = false`) starting-team teammate
`turnBegan` events interleaved with arbitrary non-turn-boundary events
(`isNonTurnBoundaryEvent`). -/
theorem skipsFirstDraw_equal_two_teams_starting_teammate_firstTurn (g : Game)
    (r0 r1 : PlayerId)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hreps : g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[r0, r1])
    (heqSz : (g.teamMembers r0).size = (g.teamMembers r1).size)
    (hne : g.activePlayer ≠ g.startingPlayer)
    (hmate : g.areTeammates g.startingPlayer g.activePlayer = true)
    (pre mid : List GameEvent) (resetEv : GameEvent)
    (segs : List (PlayerId × Nat × EventCause × Option BatchId × List GameEvent))
    (hreset : (∃ v, resetEv.change = .engine (.startingPlayer v)) ∨
      (∃ v keep, resetEv.change = .engine (.restartGame v keep)))
    (hmid : ∀ ev ∈ mid, isNonTurnBoundaryEvent ev)
    (hsegsNe : segs ≠ [])
    (hmates : ∀ s ∈ segs, g.areTeammates g.startingPlayer s.1 = true)
    (hnodup : (segs.map (·.1)).Nodup)
    (hnb : ∀ s ∈ segs, ∀ ev ∈ s.2.2.2.2, isNonTurnBoundaryEvent ev)
    (hevs : g.events.toList =
      pre ++ [resetEv] ++ mid ++
        segs.flatMap (fun s =>
          [.rules s.2.1 (.turn (.turnBegan s.1 false)) s.2.2.1 s.2.2.2.1] ++ s.2.2.2.2)) :
    g.skipsFirstDraw = true := by
  have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hne
  have hresetFold : ∀ init, firstTurnTeammateFold g g.startingPlayer [resetEv] init = (true, #[]) := by
    intro init
    unfold firstTurnTeammateFold
    simp only [List.foldl_cons, List.foldl_nil]
    rcases hreset with ⟨v, hch⟩ | ⟨v, keep, hch⟩ <;> simp [hch]
  have hfold : firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[]) =
      (true, (segs.map (·.1)).toArray) := by
    rw [hevs]
    simp only [firstTurnTeammateFold_append, hresetFold]
    rw [firstTurnTeammateFold_noop_of_nonBoundary g g.startingPlayer mid hmid]
    have hf := firstTurnTeammateFold_distinct_teammate_turns g g.startingPlayer segs #[]
      hmates hnodup (fun _ _ h => by cases h) hnb
    simpa using hf
  have hneEmp : ((segs.map (·.1)).toArray).isEmpty = false := by
    cases segs with
    | nil => exact absurd rfl hsegsNe
    | cons s rest => rfl
  rw [skipsFirstDraw_of_two_reps_ft g r0 r1 hnoExtra hnoCombatExtra hreps, heqSz]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hbeq, hmate, hfold, hneEmp]
  rfl

/-- CR 103.8b / 810.11: In Three-Headed Giant (two equally sized teams of 3),
the starting team's first seat skips the first draw step. -/
theorem skipsFirstDraw_3hg_starting_firstSeat (g : Game)
    (h3hg : g.IsThreeHeadedGiant)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hact : g.activePlayer = g.startingPlayer)
    (hfirst : g.isFirstTurn = true) :
    g.skipsFirstDraw = true := by
  rcases h3hg.teamMembers_0_3 with ⟨htm0, htm3⟩
  exact skipsFirstDraw_equal_two_teams_starting_firstSeat g ⟨0⟩ ⟨3⟩ hnoExtra hnoCombatExtra
    h3hg.teamReps_eq (by rw [htm0, htm3]; rfl) hact hfirst

/-- CR 103.8b / 810.11: In Three-Headed Giant, the starting team's second seat
(`⟨1⟩`) skips the draw step of the starting team's shared first turn across
arbitrary intervening non-turn-boundary events (`isNonTurnBoundaryEvent`). -/
theorem skipsFirstDraw_3hg_starting_secondSeat_of_shared_firstTurn (g : Game)
    (h3hg : g.IsThreeHeadedGiant)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hsp : g.startingPlayer = ⟨0⟩)
    (hact : g.activePlayer = ⟨1⟩)
    (pre mid post : List GameEvent) (t0 t1 : Nat) (v : PlayerId)
    (b0? b1? : Option BatchId) (c1 : EventCause)
    (hevs : g.events.toList =
      pre ++ [.engine t0 (.startingPlayer v) b0?] ++ mid ++
        [.rules t1 (.turn (.turnBegan ⟨1⟩ false)) c1 b1?] ++ post)
    (hmid : ∀ ev ∈ mid, isNonTurnBoundaryEvent ev)
    (hpost : ∀ ev ∈ post, isNonTurnBoundaryEvent ev) :
    g.skipsFirstDraw = true := by
  rcases h3hg.teamMembers_0_3 with ⟨htm0, htm3⟩
  have hsz := h3hg.size_eq
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [h3hg.tm0]⟩
  have h01 : g.areTeammates ⟨0⟩ ⟨1⟩ = true := by unfold areTeammates; simp [hany, htm0]
  exact skipsFirstDraw_equal_two_teams_starting_teammate_firstTurn g ⟨0⟩ ⟨3⟩ hnoExtra hnoCombatExtra
    h3hg.teamReps_eq (by rw [htm0, htm3]; rfl)
    (by rw [hsp, hact]; decide) (by rw [hsp, hact]; exact h01)
    pre mid (.engine t0 (.startingPlayer v) b0?) [(⟨1⟩, t1, c1, b1?, post)]
    (Or.inl ⟨v, rfl⟩) hmid (by simp)
    (by intro s hs; simp only [List.mem_singleton] at hs; subst hs; rw [hsp]; exact h01)
    (by simp)
    (by intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hpost)
    (by simpa [List.append_assoc] using hevs)

/-- CR 103.8b / 810.11: In Three-Headed Giant, the starting team's third seat
(`⟨2⟩`, after `⟨1⟩` and `⟨2⟩` both entered shared Turn 1) also skips the draw
step of the starting team's first turn across arbitrary intervening
non-turn-boundary events (`isNonTurnBoundaryEvent`). -/
theorem skipsFirstDraw_3hg_starting_teammate_firstTurn (g : Game)
    (h3hg : g.IsThreeHeadedGiant)
    (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hsp : g.startingPlayer = ⟨0⟩)
    (hact : g.activePlayer = ⟨2⟩)
    (pre mid1 mid2 post : List GameEvent) (t0 t1 t2 : Nat) (v : PlayerId)
    (b0? b1? b2? : Option BatchId) (c1 c2 : EventCause)
    (hevs : g.events.toList =
      pre ++ [.engine t0 (.startingPlayer v) b0?] ++ mid1 ++
        [.rules t1 (.turn (.turnBegan ⟨1⟩ false)) c1 b1?] ++ mid2 ++
        [.rules t2 (.turn (.turnBegan ⟨2⟩ false)) c2 b2?] ++ post)
    (hmid1 : ∀ ev ∈ mid1, isNonTurnBoundaryEvent ev)
    (hmid2 : ∀ ev ∈ mid2, isNonTurnBoundaryEvent ev)
    (hpost : ∀ ev ∈ post, isNonTurnBoundaryEvent ev) :
    g.skipsFirstDraw = true := by
  rcases h3hg.teamMembers_0_3 with ⟨htm0, htm3⟩
  have hsz := h3hg.size_eq
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [h3hg.tm0]⟩
  have h01 : g.areTeammates ⟨0⟩ ⟨1⟩ = true := by unfold areTeammates; simp [hany, htm0]
  have h02 : g.areTeammates ⟨0⟩ ⟨2⟩ = true := by unfold areTeammates; simp [hany, htm0]
  exact skipsFirstDraw_equal_two_teams_starting_teammate_firstTurn g ⟨0⟩ ⟨3⟩ hnoExtra hnoCombatExtra
    h3hg.teamReps_eq (by rw [htm0, htm3]; rfl)
    (by rw [hsp, hact]; decide) (by rw [hsp, hact]; exact h02)
    pre mid1 (.engine t0 (.startingPlayer v) b0?)
    [(⟨1⟩, t1, c1, b1?, mid2), (⟨2⟩, t2, c2, b2?, post)]
    (Or.inl ⟨v, rfl⟩) hmid1 (by simp)
    (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> rw [hsp]
      · exact h01
      · exact h02)
    (by simp)
    (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact hmid2
      · exact hpost)
    (by simpa [List.append_assoc] using hevs)

/-- CR 103.8b / 810.11: In Three-Headed Giant, no player on the opposing team
skips their first draw step. -/
theorem skipsFirstDraw_3hg_opposing_team_false (g : Game)
    (h3hg : g.IsThreeHeadedGiant)
    (hsp : g.startingPlayer = ⟨0⟩)
    (hopp : g.activePlayer = ⟨3⟩ ∨ g.activePlayer = ⟨4⟩ ∨ g.activePlayer = ⟨5⟩) :
    g.skipsFirstDraw = false := by
  rcases h3hg.teamMembers_0_3 with ⟨htm0, _⟩
  have hsz := h3hg.size_eq
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [h3hg.tm0]⟩
  apply skipsFirstDraw_2hg_opposing_team_false g
  · rcases hopp with h | h | h <;> rw [h, hsp] <;> decide
  · rcases hopp with h | h | h <;> rw [h, hsp] <;> (unfold areTeammates; simp [hany, htm0])

/-! ## Section 4: CR 103.8c — All Other Multiplayer Games Never Skip the First Draw Step -/

/-- CR 103.8a–c: Universal necessity — whenever `g.skipsFirstDraw = true`, the
deduplicated team count is strictly `2`. -/
theorem skipsFirstDraw_implies_teamCount_two (g : Game)
    (hsk : g.skipsFirstDraw = true) :
    (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = 2 := by
  have hnoExtra := skipsFirstDraw_implies_not_inExtraBeginningPhase g hsk
  have hnoCombatExtra := skipsFirstDraw_implies_not_inCombatExtraBeginningPhase g hsk
  unfold skipsFirstDraw at hsk
  simp only [hnoExtra, hnoCombatExtra, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hsk
  by_cases h2 : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = 2
  · exact h2
  · rw [dite_eq_right h2] at hsk
    exact absurd hsk (by decide)

/-- CR 103.8b–c / 810.1 / 810.11: Universal necessity — whenever a multiplayer
game (`players.size > 2`) has `g.skipsFirstDraw = true`, its two teams must
have equal sizes (ruling out every asymmetric 2-team multiplayer setup such as
2v1 or 3v1). -/
theorem skipsFirstDraw_implies_equal_team_sizes (g : Game)
    (hsk : g.skipsFirstDraw = true) (hmp : g.players.size > 2) :
    let reps := g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]
    have h2 : reps.size = 2 := skipsFirstDraw_implies_teamCount_two g hsk
    (g.teamMembers (reps[0]'(by omega))).size = (g.teamMembers (reps[1]'(by omega))).size := by
  have hnoExtra := skipsFirstDraw_implies_not_inExtraBeginningPhase g hsk
  have hnoCombatExtra := skipsFirstDraw_implies_not_inCombatExtraBeginningPhase g hsk
  have h2 := skipsFirstDraw_implies_teamCount_two g hsk
  unfold skipsFirstDraw at hsk
  simp only [hnoExtra, hnoCombatExtra, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hsk
  rw [dite_eq_left h2] at hsk
  dsimp only at hsk ⊢
  by_cases heq :
      (g.teamMembers ((g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
        if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
        else reps.push pl.id) #[])[0]'(by omega))).size =
      (g.teamMembers ((g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
        if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
        else reps.push pl.id) #[])[1]'(by omega))).size
  · exact heq
  · have hbne : ((g.teamMembers ((g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
        if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
        else reps.push pl.id) #[])[0]'(by omega))).size !=
        (g.teamMembers ((g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
        if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
        else reps.push pl.id) #[])[1]'(by omega))).size) = true := bne_iff_ne.mpr heq
    simp only [hmp, decide_true, Bool.true_and, hbne, ↓reduceIte] at hsk
    exact absurd hsk (by decide)

/-- CR 103.8a–b: Universal necessity — whenever `g.skipsFirstDraw = true`, the
active player is either the starting player or a teammate of the starting
player. -/
theorem skipsFirstDraw_implies_starting_or_teammate (g : Game)
    (hsk : g.skipsFirstDraw = true) :
    g.activePlayer = g.startingPlayer ∨ g.areTeammates g.startingPlayer g.activePlayer = true := by
  by_cases hact : g.activePlayer = g.startingPlayer
  · exact Or.inl hact
  · cases hm : g.areTeammates g.startingPlayer g.activePlayer with
    | true => exact Or.inr rfl
    | false =>
      have hf := skipsFirstDraw_2hg_opposing_team_false g hact hm
      exact absurd (hf.symm.trans hsk) (by decide)

/-- CR 103.8c: Whenever the deduplicated team count is not `2` (3+ solo players,
3+ teams, or degenerate `< 2` teams), `skipsFirstDraw = false` unconditionally. -/
theorem skipsFirstDraw_false_of_teamCount_ne_two (g : Game)
    (hne : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size ≠ 2) :
    g.skipsFirstDraw = false := by
  unfold skipsFirstDraw
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_right hne]
  · rfl
  · rfl
  · rfl

/-- CR 103.8c / 800.7: In any aligned solo multiplayer game (`players.size ≥ 3`,
no teammates), no player skips the draw step of their first turn. -/
theorem skipsFirstDraw_solo_multiplayer_ge_three_false (g : Game)
    (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (hge : g.players.size ≥ 3) :
    g.skipsFirstDraw = false := by
  apply skipsFirstDraw_false_of_teamCount_ne_two g
  rw [solo_teamReps_size_ft g halign hsolo]
  omega

/-- Six-player, three-team Two-Headed Giant multiplayer layout (`{0, 1}`,
`{2, 3}`, `{4, 5}`, CR 103.8c). -/
structure IsThreeTeam2HG (g : Game) : Prop where
  size_eq : g.players.size = 6
  aligned : PlayerSeatsAligned g.players
  tm0 : (g.players[0]'(by omega)).teammate = some ⟨1⟩
  tm1 : (g.players[1]'(by omega)).teammate = some ⟨0⟩
  tm2 : (g.players[2]'(by omega)).teammate = some ⟨3⟩
  tm3 : (g.players[3]'(by omega)).teammate = some ⟨2⟩
  tm4 : (g.players[4]'(by omega)).teammate = some ⟨5⟩
  tm5 : (g.players[5]'(by omega)).teammate = some ⟨4⟩

private theorem IsThreeTeam2HG.playersLinked_eq {g : Game} (h : g.IsThreeTeam2HG)
    (a b : PlayerId) (ha : a.idx < 6) (hb : b.idx < 6) :
    playersLinked g.players a b =
      ((a == ⟨0⟩ && b == ⟨1⟩) || (a == ⟨1⟩ && b == ⟨0⟩) ||
       (a == ⟨2⟩ && b == ⟨3⟩) || (a == ⟨3⟩ && b == ⟨2⟩) ||
       (a == ⟨4⟩ && b == ⟨5⟩) || (a == ⟨5⟩ && b == ⟨4⟩)) := by
  have hsz := h.size_eq
  unfold playersLinked
  have ha' : a.idx < g.players.size := by omega
  have hb' : b.idx < g.players.size := by omega
  simp only [ha', hb', ↓reduceDIte]
  cases a with | mk i =>
  cases b with | mk j =>
  dsimp only at ha hb
  match i, j with
  | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
    simp [h.tm0, h.tm1, h.tm2, h.tm3, h.tm4, h.tm5]; try decide

/-- CR 103.8c / 800.7: In a 3-team multiplayer game (`{0, 1}`, `{2, 3}`,
`{4, 5}`), `teamCount = 3 ≠ 2`, so no player skips their first draw step. -/
theorem skipsFirstDraw_three_team_2hg_false (g : Game) (h : g.IsThreeTeam2HG) :
    g.skipsFirstDraw = false := by
  have hsz := h.size_eq
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [h.tm0]⟩
  have hlist := array_toList_of_size6 g.players hsz
  have hid0 : (g.players[0]'(by omega)).id = ⟨0⟩ := player_id_eq_of_aligned_ft h.aligned 0 (by omega)
  have hid1 : (g.players[1]'(by omega)).id = ⟨1⟩ := player_id_eq_of_aligned_ft h.aligned 1 (by omega)
  have hid2 : (g.players[2]'(by omega)).id = ⟨2⟩ := player_id_eq_of_aligned_ft h.aligned 2 (by omega)
  have hid3 : (g.players[3]'(by omega)).id = ⟨3⟩ := player_id_eq_of_aligned_ft h.aligned 3 (by omega)
  have hid4 : (g.players[4]'(by omega)).id = ⟨4⟩ := player_id_eq_of_aligned_ft h.aligned 4 (by omega)
  have hid5 : (g.players[5]'(by omega)).id = ⟨5⟩ := player_id_eq_of_aligned_ft h.aligned 5 (by omega)
  have hexp : ∀ (u : PlayerId) (hu : u.idx < 6) (comp : Array PlayerId),
      teamMembersExpand g.players u comp =
        ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
          if !acc.contains pid &&
            ((u == ⟨0⟩ && pid == ⟨1⟩) || (u == ⟨1⟩ && pid == ⟨0⟩) ||
             (u == ⟨2⟩ && pid == ⟨3⟩) || (u == ⟨3⟩ && pid == ⟨2⟩) ||
             (u == ⟨4⟩ && pid == ⟨5⟩) || (u == ⟨5⟩ && pid == ⟨4⟩))
          then acc.push pid else acc) comp := by
    intro u hu comp
    unfold teamMembersExpand
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2, hid3, hid4, hid5,
      h.playersLinked_eq u ⟨0⟩ hu (by decide),
      h.playersLinked_eq u ⟨1⟩ hu (by decide),
      h.playersLinked_eq u ⟨2⟩ hu (by decide),
      h.playersLinked_eq u ⟨3⟩ hu (by decide),
      h.playersLinked_eq u ⟨4⟩ hu (by decide),
      h.playersLinked_eq u ⟨5⟩ hu (by decide)]
  have hfilt : ∀ (comp : Array PlayerId),
      g.players.filterMap (fun pl => if comp.contains pl.id then some pl.id else none) =
        (([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).filterMap
          (fun pid => if comp.contains pid then some pid else none)).toArray := by
    intro comp
    rw [array_filterMap_eq_of_toList g.players _ _ hlist]
    simp only [List.filterMap_cons, List.filterMap_nil, hid0, hid1, hid2, hid3, hid4, hid5]
  have htm0 : g.teamMembers ⟨0⟩ = #[⟨0⟩, ⟨1⟩] := by
    rw [teamMembers_eq_of_any_ft g ⟨0⟩ 6 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨0⟩] 0 6 (by decide) ⟨0⟩ rfl, hexp ⟨0⟩ (by decide) #[⟨0⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨0⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨0⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨0⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨0⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩) ||
           ((⟨0⟩ : PlayerId) == ⟨4⟩ && pid == ⟨5⟩) || ((⟨0⟩ : PlayerId) == ⟨5⟩ && pid == ⟨4⟩))
        then acc.push pid else acc) #[⟨0⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_step_ft g.players #[⟨0⟩, ⟨1⟩] 1 5 (by decide) ⟨1⟩ rfl, hexp ⟨1⟩ (by decide) #[⟨0⟩, ⟨1⟩]]
    have c2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨1⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨1⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨1⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨1⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩) ||
           ((⟨1⟩ : PlayerId) == ⟨4⟩ && pid == ⟨5⟩) || ((⟨1⟩ : PlayerId) == ⟨5⟩ && pid == ⟨4⟩))
        then acc.push pid else acc) #[⟨0⟩, ⟨1⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c2, teamMembersLoop_stop_ft g.players #[⟨0⟩, ⟨1⟩] 2 4 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  have htm2 : g.teamMembers ⟨2⟩ = #[⟨2⟩, ⟨3⟩] := by
    rw [teamMembers_eq_of_any_ft g ⟨2⟩ 6 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨2⟩] 0 6 (by decide) ⟨2⟩ rfl, hexp ⟨2⟩ (by decide) #[⟨2⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨2⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨2⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨2⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨2⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩) ||
           ((⟨2⟩ : PlayerId) == ⟨4⟩ && pid == ⟨5⟩) || ((⟨2⟩ : PlayerId) == ⟨5⟩ && pid == ⟨4⟩))
        then acc.push pid else acc) #[⟨2⟩] = #[⟨2⟩, ⟨3⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_step_ft g.players #[⟨2⟩, ⟨3⟩] 1 5 (by decide) ⟨3⟩ rfl, hexp ⟨3⟩ (by decide) #[⟨2⟩, ⟨3⟩]]
    have c2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨3⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨3⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨3⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨3⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩) ||
           ((⟨3⟩ : PlayerId) == ⟨4⟩ && pid == ⟨5⟩) || ((⟨3⟩ : PlayerId) == ⟨5⟩ && pid == ⟨4⟩))
        then acc.push pid else acc) #[⟨2⟩, ⟨3⟩] = #[⟨2⟩, ⟨3⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c2, teamMembersLoop_stop_ft g.players #[⟨2⟩, ⟨3⟩] 2 4 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  have htm4 : g.teamMembers ⟨4⟩ = #[⟨4⟩, ⟨5⟩] := by
    rw [teamMembers_eq_of_any_ft g ⟨4⟩ 6 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨4⟩] 0 6 (by decide) ⟨4⟩ rfl, hexp ⟨4⟩ (by decide) #[⟨4⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨4⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨4⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨4⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨4⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩) ||
           ((⟨4⟩ : PlayerId) == ⟨4⟩ && pid == ⟨5⟩) || ((⟨4⟩ : PlayerId) == ⟨5⟩ && pid == ⟨4⟩))
        then acc.push pid else acc) #[⟨4⟩] = #[⟨4⟩, ⟨5⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_step_ft g.players #[⟨4⟩, ⟨5⟩] 1 5 (by decide) ⟨5⟩ rfl, hexp ⟨5⟩ (by decide) #[⟨4⟩, ⟨5⟩]]
    have c2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid &&
          (((⟨5⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨5⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩) ||
           ((⟨5⟩ : PlayerId) == ⟨2⟩ && pid == ⟨3⟩) || ((⟨5⟩ : PlayerId) == ⟨3⟩ && pid == ⟨2⟩) ||
           ((⟨5⟩ : PlayerId) == ⟨4⟩ && pid == ⟨5⟩) || ((⟨5⟩ : PlayerId) == ⟨5⟩ && pid == ⟨4⟩))
        then acc.push pid else acc) #[⟨4⟩, ⟨5⟩] = #[⟨4⟩, ⟨5⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c2, teamMembersLoop_stop_ft g.players #[⟨4⟩, ⟨5⟩] 2 4 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  have h01 : g.areTeammates ⟨0⟩ ⟨1⟩ = true := by unfold areTeammates; simp [hany, htm0]
  have h02 : g.areTeammates ⟨0⟩ ⟨2⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have h03 : g.areTeammates ⟨0⟩ ⟨3⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have h04 : g.areTeammates ⟨0⟩ ⟨4⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have h05 : g.areTeammates ⟨0⟩ ⟨5⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have h23 : g.areTeammates ⟨2⟩ ⟨3⟩ = true := by unfold areTeammates; simp [hany, htm2]
  have h24 : g.areTeammates ⟨2⟩ ⟨4⟩ = false := by unfold areTeammates; simp [hany, htm2]
  have h25 : g.areTeammates ⟨2⟩ ⟨5⟩ = false := by unfold areTeammates; simp [hany, htm2]
  have h45 : g.areTeammates ⟨4⟩ ⟨5⟩ = true := by unfold areTeammates; simp [hany, htm4]
  have hreps : g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[⟨0⟩, ⟨2⟩, ⟨4⟩] := by
    have a1 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨1⟩ || g.areTeammates r ⟨1⟩) = true := by
      rw [← Array.any_toList]; simp [h01]
    have a2 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨2⟩ || g.areTeammates r ⟨2⟩) = false := by
      rw [← Array.any_toList]; simp [h02]
    have a3 : ((#[⟨0⟩, ⟨2⟩] : Array PlayerId).any fun r => r == ⟨3⟩ || g.areTeammates r ⟨3⟩) = true := by
      rw [← Array.any_toList]; simp [h03, h23]
    have a4 : ((#[⟨0⟩, ⟨2⟩] : Array PlayerId).any fun r => r == ⟨4⟩ || g.areTeammates r ⟨4⟩) = false := by
      rw [← Array.any_toList]; simp [h04, h24]
    have a5 : ((#[⟨0⟩, ⟨2⟩, ⟨4⟩] : Array PlayerId).any fun r => r == ⟨5⟩ || g.areTeammates r ⟨5⟩) = true := by
      rw [← Array.any_toList]; simp [h05, h25, h45]
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2, hid3, hid4, hid5,
      Array.any_empty, Bool.false_eq_true, ↓reduceIte, array_push_toArray_ft,
      List.nil_append, List.cons_append, a1, a2, a3, a4, a5]
  apply skipsFirstDraw_false_of_teamCount_ne_two g
  rw [hreps]
  decide

/-- Three-player asymmetric multiplayer layout (`{0, 1}` vs. solo `{2}`): two
unequal teams, so NOT Two-Headed Giant (CR 103.8c / 810.1 / 810.11). -/
structure IsUnequalTwoTeam2v1 (g : Game) : Prop where
  size_eq : g.players.size = 3
  aligned : PlayerSeatsAligned g.players
  tm0 : (g.players[0]'(by omega)).teammate = some ⟨1⟩
  tm1 : (g.players[1]'(by omega)).teammate = some ⟨0⟩
  tm2 : (g.players[2]'(by omega)).teammate = none

/-- CR 103.8c: In an asymmetric 3-player 2v1 multiplayer game (not Two-Headed
Giant because the two teams have unequal sizes `2 ≠ 1`), no player skips their
first draw step. -/
theorem skipsFirstDraw_unequal_2v1_false (g : Game) (h : g.IsUnequalTwoTeam2v1) :
    g.skipsFirstDraw = false := by
  have hsz := h.size_eq
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [h.tm0]⟩
  have hlist := array_toList_of_size3 g.players hsz
  have hid0 : (g.players[0]'(by omega)).id = ⟨0⟩ := player_id_eq_of_aligned_ft h.aligned 0 (by omega)
  have hid1 : (g.players[1]'(by omega)).id = ⟨1⟩ := player_id_eq_of_aligned_ft h.aligned 1 (by omega)
  have hid2 : (g.players[2]'(by omega)).id = ⟨2⟩ := player_id_eq_of_aligned_ft h.aligned 2 (by omega)
  have hlink : ∀ (a b : PlayerId), a.idx < 3 → b.idx < 3 →
      playersLinked g.players a b = ((a == ⟨0⟩ && b == ⟨1⟩) || (a == ⟨1⟩ && b == ⟨0⟩)) := by
    intro a b ha hb
    unfold playersLinked
    have ha' : a.idx < g.players.size := by omega
    have hb' : b.idx < g.players.size := by omega
    simp only [ha', hb', ↓reduceDIte]
    cases a with | mk i =>
    cases b with | mk j =>
    dsimp only at ha hb
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp [h.tm0, h.tm1, h.tm2]; try decide
  have hexp : ∀ (u : PlayerId) (hu : u.idx < 3) (comp : Array PlayerId),
      teamMembersExpand g.players u comp =
        ([⟨0⟩, ⟨1⟩, ⟨2⟩] : List PlayerId).foldl (fun acc pid =>
          if !acc.contains pid && ((u == ⟨0⟩ && pid == ⟨1⟩) || (u == ⟨1⟩ && pid == ⟨0⟩))
          then acc.push pid else acc) comp := by
    intro u hu comp
    unfold teamMembersExpand
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2,
      hlink u ⟨0⟩ hu (by decide), hlink u ⟨1⟩ hu (by decide), hlink u ⟨2⟩ hu (by decide)]
  have hfilt : ∀ (comp : Array PlayerId),
      g.players.filterMap (fun pl => if comp.contains pl.id then some pl.id else none) =
        (([⟨0⟩, ⟨1⟩, ⟨2⟩] : List PlayerId).filterMap
          (fun pid => if comp.contains pid then some pid else none)).toArray := by
    intro comp
    rw [array_filterMap_eq_of_toList g.players _ _ hlist]
    simp only [List.filterMap_cons, List.filterMap_nil, hid0, hid1, hid2]
  have htm0 : g.teamMembers ⟨0⟩ = #[⟨0⟩, ⟨1⟩] := by
    rw [teamMembers_eq_of_any_ft g ⟨0⟩ 3 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨0⟩] 0 3 (by decide) ⟨0⟩ rfl, hexp ⟨0⟩ (by decide) #[⟨0⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (((⟨0⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨0⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩))
        then acc.push pid else acc) #[⟨0⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_step_ft g.players #[⟨0⟩, ⟨1⟩] 1 2 (by decide) ⟨1⟩ rfl, hexp ⟨1⟩ (by decide) #[⟨0⟩, ⟨1⟩]]
    have c2 : ([⟨0⟩, ⟨1⟩, ⟨2⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (((⟨1⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨1⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩))
        then acc.push pid else acc) #[⟨0⟩, ⟨1⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c2, teamMembersLoop_stop_ft g.players #[⟨0⟩, ⟨1⟩] 2 1 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  have htm2 : g.teamMembers ⟨2⟩ = #[⟨2⟩] := by
    rw [teamMembers_eq_of_any_ft g ⟨2⟩ 3 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨2⟩] 0 3 (by decide) ⟨2⟩ rfl, hexp ⟨2⟩ (by decide) #[⟨2⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩, ⟨2⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (((⟨2⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨2⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩))
        then acc.push pid else acc) #[⟨2⟩] = #[⟨2⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_stop_ft g.players #[⟨2⟩] 1 2 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  have h01 : g.areTeammates ⟨0⟩ ⟨1⟩ = true := by unfold areTeammates; simp [hany, htm0]
  have h02 : g.areTeammates ⟨0⟩ ⟨2⟩ = false := by unfold areTeammates; simp [hany, htm0]
  have hreps : g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[⟨0⟩, ⟨2⟩] := by
    have a1 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨1⟩ || g.areTeammates r ⟨1⟩) = true := by
      rw [← Array.any_toList]; simp [h01]
    have a2 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨2⟩ || g.areTeammates r ⟨2⟩) = false := by
      rw [← Array.any_toList]; simp [h02]
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1, hid2,
      Array.any_empty, Bool.false_eq_true, ↓reduceIte, array_push_toArray_ft,
      List.nil_append, List.cons_append, a1, a2]
  cases hex : g.inExtraBeginningPhase with
  | true => exact skipsFirstDraw_false_of_inExtraBeginningPhase g hex
  | false =>
    cases hcex : g.inCombatExtraBeginningPhase with
    | true => exact skipsFirstDraw_false_of_inCombatExtraBeginningPhase g hcex
    | false =>
      rw [skipsFirstDraw_of_two_reps_ft g ⟨0⟩ ⟨2⟩ hex hcex hreps, hsz, htm0, htm2]
      simp only [show (3 : Nat) > 2 by decide, decide_true, Bool.true_and,
        show (#[⟨0⟩, ⟨1⟩] : Array PlayerId).size = 2 from rfl,
        show (#[⟨2⟩] : Array PlayerId).size = 1 from rfl,
        show ((2 : Nat) != 1) = true by decide, ↓reduceIte]

/-- Degenerate 1-team two-player configuration (`⟨0⟩ ↔ ⟨1⟩`) has `teamCount = 1 ≠ 2`,
so `skipsFirstDraw = false`. -/
theorem skipsFirstDraw_single_team_two_player_false (g : Game)
    (hsz : g.players.size = 2) (halign : PlayerSeatsAligned g.players)
    (htm0 : (g.players[0]'(by omega)).teammate = some ⟨1⟩)
    (htm1 : (g.players[1]'(by omega)).teammate = some ⟨0⟩) :
    g.skipsFirstDraw = false := by
  have hany : g.players.any (·.teammate.isSome) = true := by
    rw [Array.any_eq_true]; exact ⟨0, by omega, by simp [htm0]⟩
  have hlist := array_toList_of_size2 g.players hsz
  have hid0 : (g.players[0]'(by omega)).id = ⟨0⟩ := player_id_eq_of_aligned_ft halign 0 (by omega)
  have hid1 : (g.players[1]'(by omega)).id = ⟨1⟩ := player_id_eq_of_aligned_ft halign 1 (by omega)
  have hlink : ∀ (a b : PlayerId), a.idx < 2 → b.idx < 2 →
      playersLinked g.players a b = ((a == ⟨0⟩ && b == ⟨1⟩) || (a == ⟨1⟩ && b == ⟨0⟩)) := by
    intro a b ha hb
    unfold playersLinked
    have ha' : a.idx < g.players.size := by omega
    have hb' : b.idx < g.players.size := by omega
    simp only [ha', hb', ↓reduceDIte]
    cases a with | mk i =>
    cases b with | mk j =>
    dsimp only at ha hb
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [htm0, htm1]; try decide
  have hexp : ∀ (u : PlayerId) (hu : u.idx < 2) (comp : Array PlayerId),
      teamMembersExpand g.players u comp =
        ([⟨0⟩, ⟨1⟩] : List PlayerId).foldl (fun acc pid =>
          if !acc.contains pid && ((u == ⟨0⟩ && pid == ⟨1⟩) || (u == ⟨1⟩ && pid == ⟨0⟩))
          then acc.push pid else acc) comp := by
    intro u hu comp
    unfold teamMembersExpand
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1,
      hlink u ⟨0⟩ hu (by decide), hlink u ⟨1⟩ hu (by decide)]
  have hfilt : ∀ (comp : Array PlayerId),
      g.players.filterMap (fun pl => if comp.contains pl.id then some pl.id else none) =
        (([⟨0⟩, ⟨1⟩] : List PlayerId).filterMap
          (fun pid => if comp.contains pid then some pid else none)).toArray := by
    intro comp
    rw [array_filterMap_eq_of_toList g.players _ _ hlist]
    simp only [List.filterMap_cons, List.filterMap_nil, hid0, hid1]
  have htm0' : g.teamMembers ⟨0⟩ = #[⟨0⟩, ⟨1⟩] := by
    rw [teamMembers_eq_of_any_ft g ⟨0⟩ 2 hsz (by decide) hany, hfilt]
    rw [teamMembersLoop_step_ft g.players #[⟨0⟩] 0 2 (by decide) ⟨0⟩ rfl, hexp ⟨0⟩ (by decide) #[⟨0⟩]]
    have c1 : ([⟨0⟩, ⟨1⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (((⟨0⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨0⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩))
        then acc.push pid else acc) #[⟨0⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c1, teamMembersLoop_step_ft g.players #[⟨0⟩, ⟨1⟩] 1 1 (by decide) ⟨1⟩ rfl, hexp ⟨1⟩ (by decide) #[⟨0⟩, ⟨1⟩]]
    have c2 : ([⟨0⟩, ⟨1⟩] : List PlayerId).foldl (fun acc pid =>
        if !acc.contains pid && (((⟨1⟩ : PlayerId) == ⟨0⟩ && pid == ⟨1⟩) || ((⟨1⟩ : PlayerId) == ⟨1⟩ && pid == ⟨0⟩))
        then acc.push pid else acc) #[⟨0⟩, ⟨1⟩] = #[⟨0⟩, ⟨1⟩] :=
      (foldl_expand_toArray_ft _ _ _).trans (by decide)
    rw [c2, teamMembersLoop_stop_ft g.players #[⟨0⟩, ⟨1⟩] 2 0 (by decide)]
    simp only [array_contains_playerId_toArray_eq]; decide
  have h01 : g.areTeammates ⟨0⟩ ⟨1⟩ = true := by unfold areTeammates; simp [hany, htm0']
  have hreps : g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[] = #[⟨0⟩] := by
    have a1 : ((#[⟨0⟩] : Array PlayerId).any fun r => r == ⟨1⟩ || g.areTeammates r ⟨1⟩) = true := by
      rw [← Array.any_toList]; simp [h01]
    rw [← Array.foldl_toList, hlist]
    simp only [List.foldl_cons, List.foldl_nil, hid0, hid1,
      Array.any_empty, Bool.false_eq_true, ↓reduceIte, array_push_toArray_ft,
      List.nil_append, a1]
  apply skipsFirstDraw_false_of_teamCount_ne_two g
  rw [hreps]
  decide

private theorem foldl_teamReps_size_le_ft (g : Game) (xs : List Player) (reps : Array PlayerId) :
    (xs.foldl (fun (acc : Array PlayerId) (pl : Player) =>
      if acc.any (fun r => r == pl.id || g.areTeammates r pl.id) then acc
      else acc.push pl.id) reps).size ≤ reps.size + xs.length := by
  induction xs generalizing reps with
  | nil => simp
  | cons pl rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    split
    · have := ih reps; omega
    · have := ih (reps.push pl.id); simp only [Array.size_push] at this; omega

/-- Degenerate states with fewer than `2` players have `teamCount < 2`, so
`skipsFirstDraw = false`. -/
theorem skipsFirstDraw_lt_two_players_false (g : Game) (hlt : g.players.size < 2) :
    g.skipsFirstDraw = false := by
  apply skipsFirstDraw_false_of_teamCount_ne_two g
  have hle : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size ≤ g.players.size := by
    rw [← Array.foldl_toList]
    have := foldl_teamReps_size_le_ft g g.players.toList #[]
    simpa using this
  omega

/-! ## Section 5: CR 103.8 / CR 500.11 / CR 504 / CR 614.10 — Runtime Priority,
Step-Began Suppression, Turn-Machine & Trampoline Semantics -/

/-- CR 103.8a–b / 500.11 / 504.2: When `g.step = .draw` and `g.skipsFirstDraw = true`,
no player receives priority (`playersReceivePriority = false`). -/
theorem playersReceivePriority_draw_of_skipsFirstDraw (g : Game)
    (hstep : g.step = .draw) (hsk : g.skipsFirstDraw = true) :
    g.playersReceivePriority = false := by
  unfold playersReceivePriority
  simp [hstep, hsk]

/-- CR 103.8a–c / 504.2: When `g.step = .draw`, `g.skipsFirstDraw = false`, and
no rule effect skips the draw step, players receive priority during the draw step. -/
theorem playersReceivePriority_draw_of_not_skipped (g : Game)
    (hstep : g.step = .draw) (hnoFirst : g.skipsFirstDraw = false)
    (hnoRule : g.skipsStepByRule .draw = false) :
    g.playersReceivePriority = true := by
  unfold playersReceivePriority
  simp [hstep, hnoFirst, hnoRule, Step.playersReceivePriority]

/-- CR 103.8a–b / 117.3a: `Game.pass` rejects priority passing during a
skipped first draw step. -/
theorem pass_draw_skipsFirstDraw_error (g : Game) (p : PlayerId)
    (hover : g.over = false) (hpend : g.pending = .none)
    (hstep : g.step = .draw) (hsk : g.skipsFirstDraw = true) :
    g.pass p = .error "No player receives priority right now (CR 117.3a / 514.3)" := by
  have hpne : (Pending.none != Pending.none) = false := rfl
  unfold pass
  rw [playersReceivePriority_draw_of_skipsFirstDraw g hstep hsk]
  simp [hover, hpend, hpne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

private theorem change_preserves_over_of_nonBoundary (g : Game) (c : EngineChange)
    (hc : isFirstTurnPreservingPregameChange c = true) :
    (g.change c).over = g.over := by
  cases c <;> simp [isFirstTurnPreservingPregameChange] at hc <;>
  · unfold Game.over change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_ft (·.result) (fun _ _ _ _ _ _ => rfl)]
    simp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
      applyTurnPregameChangeB, applyQueueLogPfeChange, applyQueueLogChange,
      applyProposalOrScopeChange, applyTaskOrBatchChange, applyTaskChange]
    first | rfl | (split <;> rfl)

private theorem change_preserves_skipsFirstDraw_of_nonBoundary (g : Game) (c : EngineChange)
    (hc : isFirstTurnPreservingPregameChange c = true) :
    (g.change c).skipsFirstDraw = g.skipsFirstDraw := by
  have hft : firstTurnFields (g.change c) = firstTurnFields g :=
    change_pregame_firstTurnFields g c hc
  have hin : (g.change c).inExtraBeginningPhase = g.inExtraBeginningPhase :=
    congrArg FirstTurnFields.inExtraBeginningPhase hft
  have hcin : (g.change c).inCombatExtraBeginningPhase = g.inCombatExtraBeginningPhase :=
    congrArg FirstTurnFields.inCombatExtraBeginningPhase hft
  have hpl : (g.change c).players = g.players :=
    congrArg FirstTurnFields.players hft
  have hsp : (g.change c).startingPlayer = g.startingPlayer :=
    congrArg FirstTurnFields.startingPlayer hft
  have hap : (g.change c).activePlayer = g.activePlayer :=
    congrArg FirstTurnFields.activePlayer hft
  have hftb : (g.change c).isFirstTurn = g.isFirstTurn :=
    congrArg FirstTurnFields.isFirstTurn hft
  have htm : ∀ q, (g.change c).teamMembers q = g.teamMembers q := by
    intro q; unfold teamMembers; rw [hpl]
  have hare : ∀ a b, (g.change c).areTeammates a b = g.areTeammates a b := by
    intro a b; unfold areTeammates; rw [hpl, htm a]
  have hevs : (g.change c).events = g.events.push (GameEvent.engine g.turnNumber c) := by
    cases c <;> simp [isFirstTurnPreservingPregameChange] at hc <;>
    · unfold change applyEngineEvent; dsimp only [GameEvent.change]
      rw [applyChange_proj_ft (·.events) (fun _ _ _ _ _ _ => rfl)]
      simp only [applyEngineChange, applyTurnPregameChange, applyTurnPregameChangeA,
        applyTurnPregameChangeB, applyQueueLogPfeChange, applyQueueLogChange,
        applyProposalOrScopeChange, applyTaskOrBatchChange, applyTaskChange]
      first | rfl | (split <;> rfl)
  have hfoldEq :
      firstTurnTeammateFold g g.startingPlayer (g.change c).events.toList (true, #[]) =
        firstTurnTeammateFold g g.startingPlayer g.events.toList (true, #[]) := by
    rw [hevs, Array.toList_push, firstTurnTeammateFold_append]
    cases c <;> simp [isFirstTurnPreservingPregameChange] at hc <;> rfl
  unfold skipsFirstDraw
  simp only [hin, hcin, hpl, hsp, hap, hftb, hare, htm, ← Array.foldl_toList]
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rfl
      · split
        · rfl
        · split
          · exact congrArg (fun p : Bool × Array PlayerId => p.1 && !p.2.isEmpty) hfoldEq
          · rfl
    · rfl
  · rfl
  · rfl
  · rfl

/-- CR 103.8: Appending a log message via `Game.logMsg` preserves
`Game.skipsFirstDraw` identically. -/
theorem logMsg_preserves_skipsFirstDraw (g : Game) (msg : String) :
    (g.logMsg msg).skipsFirstDraw = g.skipsFirstDraw :=
  change_preserves_skipsFirstDraw_of_nonBoundary g (.logMsg msg) rfl

private theorem clearProposalScopesFuel_firstTurnFields (g : Game) (fuel : Nat) :
    firstTurnFields (g.clearProposalScopesFuel fuel) = firstTurnFields g ∧
    (g.clearProposalScopesFuel fuel).skipsFirstDraw = g.skipsFirstDraw ∧
    (g.clearProposalScopesFuel fuel).over = g.over := by
  induction fuel generalizing g with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ f ih =>
    unfold clearProposalScopesFuel
    split
    · have h1 := change_pregame_firstTurnFields g .clearProposalScope rfl
      have hsk1 := change_preserves_skipsFirstDraw_of_nonBoundary g .clearProposalScope rfl
      have hover1 := change_preserves_over_of_nonBoundary g .clearProposalScope rfl
      have hrec := ih (g.change .clearProposalScope)
      exact ⟨hrec.1.trans h1, hrec.2.1.trans hsk1, hrec.2.2.trans hover1⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- CR 103.8 / 500.4 / 502: On Turn 1 with no active turn-start effects
(`g.activeEffects = #[]`) and `g.over = false`, stepping `.beginTurnAfterStartExpiry`
schedules the untap step followed by the upkeep step while preserving `activePlayer`,
`startingPlayer`, `turnNumber`, `isFirstTurn`, and `skipsFirstDraw` (without emitting
a `turnBegan` event that would clear `isFirstTurn`). -/
theorem stepTurnMachineWith_beginTurnAfterStartExpiry_firstTurn (g : Game)
    (drain : TrampolineDrain) (hover : g.over = false) (heff : g.activeEffects = #[]) :
    g.stepTurnMachineWith drain .beginTurnAfterStartExpiry =
      (g.chainTask (.driver (.turnStep (.beginStep .untap)))).chainTask
        (.driver (.turnStep (.beginStepCont .upkeep))) := by
  have hnoDef : ((g.teamMembers g.activePlayer).any (fun _ => false)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rcases Array.any_eq_true.mp h with ⟨_, _, hc⟩
    cases hc
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, heff, Array.any_empty, hnoDef, Bool.and_false]

/-- CR 103.8a–b / 500.11 / 614.10: Stepping `.beginStep .draw` when
`g.skipsFirstDraw = true` (and `g.over = false`) does not record `phaseBegan`,
leaves `players` unchanged (no draw), and chains `.beginStepAfterPhaseBegan .draw`. -/
theorem stepTurnMachineWith_beginStep_draw_skipsFirstDraw (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) (hsk : g.skipsFirstDraw = true) :
    let g1 := (g.clearProposalScopesFuel g.tasks.size).changes #[
      .pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]
    g.stepTurnMachineWith drain (.beginStep .draw) =
      g1.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))) ∧
    g1.skipsFirstDraw = true ∧
    g1.players = g.players := by
  have hcl := clearProposalScopesFuel_firstTurnFields g g.tasks.size
  let g0 := g.clearProposalScopesFuel g.tasks.size
  let g1 := g0.changes #[.pending .none, .consecutivePasses 0, .cleanupGivesPriority false, .proposedSpell none]
  have hg1Eq : g1 = (((g0.change (.pending .none)).change (.consecutivePasses 0)).change
      (.cleanupGivesPriority false)).change (.proposedSpell none) := by
    dsimp only [g1]; unfold changes; rw [← Array.foldl_toList]; rfl
  have hsk1 : g1.skipsFirstDraw = true := by
    rw [hg1Eq]
    rw [change_preserves_skipsFirstDraw_of_nonBoundary _ (.proposedSpell none) rfl,
        change_preserves_skipsFirstDraw_of_nonBoundary _ (.cleanupGivesPriority false) rfl,
        change_preserves_skipsFirstDraw_of_nonBoundary _ (.consecutivePasses 0) rfl,
        change_preserves_skipsFirstDraw_of_nonBoundary _ (.pending .none) rfl]
    exact hcl.2.1.trans hsk
  have hpl1 : g1.players = g.players := by
    have hft1 : firstTurnFields g1 = firstTurnFields g := by
      rw [hg1Eq]
      exact (change_pregame_firstTurnFields _ _ rfl).trans <|
        (change_pregame_firstTurnFields _ _ rfl).trans <|
        (change_pregame_firstTurnFields _ _ rfl).trans <|
        (change_pregame_firstTurnFields _ _ rfl).trans hcl.1
    exact congrArg FirstTurnFields.players hft1
  have hover1 : g1.over = false := by
    rw [hg1Eq]
    rw [change_preserves_over_of_nonBoundary _ (.proposedSpell none) rfl,
        change_preserves_over_of_nonBoundary _ (.cleanupGivesPriority false) rfl,
        change_preserves_over_of_nonBoundary _ (.consecutivePasses 0) rfl,
        change_preserves_over_of_nonBoundary _ (.pending .none) rfl]
    exact hcl.2.2.trans hover
  refine ⟨?_, hsk1, hpl1⟩
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  change (let g := g1
    if (Step.draw == .beginningOfCombat && g.skipsAllCombatThisTurn) = true then _
    else if (Step.draw == .untap && g.skipsStepByRule .untap) = true then _
    else
      let skipsDraw := Step.draw == .draw && (g.skipsFirstDraw || g.skipsStepByRule .draw)
      let g := if skipsDraw then g else if isPhaseStartStep .draw then g.recordPhaseBegan Step.draw.phase
               else if Step.draw == .upkeep && g.pendingAfterPhaseStack.back? == some .upkeepOnlyBeginning
               then g.recordPhaseBegan .beginning else g
      if g.over then g else g.chainTask (.driver (.turnStep (.beginStepAfterPhaseBegan .draw)))) = _
  simp only [show (Step.draw == .beginningOfCombat) = false by decide,
    show (Step.draw == .untap) = false by decide, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, hsk1, Bool.true_or, Bool.and_self, hover1]
  rfl

/-- CR 103.8a–b / 500.11 / 614.10: Stepping `.beginStepAfterPhaseBegan .draw`
when `g.skipsFirstDraw = true` (and `g.over = false`) does NOT call
`recordStepBegan .draw` (so no beginning-of-draw-step triggers fire and `g.step`
does not become `.draw`), leaves `players` unchanged, and chains
`.beginStepBody .draw`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_draw_skipsFirstDraw
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false) (hsk : g.skipsFirstDraw = true) :
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .draw) =
      g.chainTask (.driver (.turnStep (.beginStepBody .draw))) := by
  unfold stepTurnMachineWith
  simp [hover, hsk]

/-- CR 103.8a–c / 504: Conversely, when `g.skipsFirstDraw = false` and
`g.skipsStepByRule .draw = false` (covering 2P non-starting player, 2P Turn 2+,
2HG opposing team, 3+-player FFA, 3+-team multiplayer, and extra beginning
phases), `.beginStepAfterPhaseBegan .draw` DOES record `TurnEvent.stepBegan .draw`
before chaining `.beginStepBody .draw`. -/
theorem stepTurnMachineWith_beginStepAfterPhaseBegan_draw_not_skipped
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoFirst : g.skipsFirstDraw = false)
    (hnoRule : g.skipsStepByRule .draw = false) :
    let g1 := g.recordStepBegan .draw
    g.stepTurnMachineWith drain (.beginStepAfterPhaseBegan .draw) =
      if g1.over then g1 else g1.chainTask (.driver (.turnStep (.beginStepBody .draw))) := by
  unfold stepTurnMachineWith
  simp [hover, hnoFirst, hnoRule]

/-- CR 103.8a / 500.11 / 504 / 614.10: Stepping `.beginStepBody .draw` when
`g.skipsFirstDraw = true` for a solo player (`(g.teamMembers g.activePlayer).size ≤ 1`)
logs `"<activePlayer> skips their first draw step (CR 103.8a)"`, never calls
`g.draw`, never grants draw-step priority, emits `recordPhaseEnded .beginning`,
and advances directly to `.beginStepCont .precombatMain`. -/
theorem stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_solo
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hsk : g.skipsFirstDraw = true)
    (hsoloTeam : (g.teamMembers g.activePlayer).size ≤ 1) :
    let g1 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
    let g2 := g1.logMsg s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8a)"
    let g3 := g2.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain (.beginStepBody .draw) =
      if g3.over then g3 else g3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain))) := by
  have hnoExtra : g.inExtraBeginningPhase = false :=
    skipsFirstDraw_implies_not_inExtraBeginningPhase g hsk
  let g1 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
  have hft1 : firstTurnFields g1 = firstTurnFields g :=
    change_pregame_firstTurnFields g (.logMsg _) rfl
  have hsk1 : g1.skipsFirstDraw = true := (logMsg_preserves_skipsFirstDraw g _).trans hsk
  have htm1 : (g1.teamMembers g1.activePlayer).size ≤ 1 := by
    have hpl : g1.players = g.players := congrArg FirstTurnFields.players hft1
    have hap : g1.activePlayer = g.activePlayer := congrArg FirstTurnFields.activePlayer hft1
    rw [hap]; unfold teamMembers; rw [hpl]; exact hsoloTeam
  have hnotGt : ¬((g1.teamMembers g1.activePlayer).size > 1) := by omega
  let g2 := g1.logMsg s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8a)"
  have hft2 : firstTurnFields g2 = firstTurnFields g :=
    (change_pregame_firstTurnFields g1 (.logMsg _) rfl).trans hft1
  have hnoExtra2 : g2.inExtraBeginningPhase = false :=
    (congrArg FirstTurnFields.inExtraBeginningPhase hft2).trans hnoExtra
  have hmsg :
      s!"{g1.playerName g1.activePlayer} skips their first draw step ({"CR 103.8a"})" =
        s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8a)" := by
    simp only [toString, String.append_assoc]; rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  change (if (g1.skipsFirstDraw || g1.skipsStepByRule .draw) = true then
      let msg :=
        if g1.skipsFirstDraw then
          let crRef := if (g1.teamMembers g1.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
          s!"{g1.playerName g1.activePlayer} skips their first draw step ({crRef})"
        else s!"{g1.playerName g1.activePlayer} skips their draw step (CR 614.10)"
      let g2' := g1.logMsg msg
      let wasExtraBeg := g2'.inExtraBeginningPhase
      let g3' := g2'.recordPhaseEnded .beginning
      if g3'.over then g3'
      else if wasExtraBeg then
        if g3'.pendingExtraBeginningPhases > 0 then
          let g4 := g3'.logMsg "An additional beginning phase begins"
          let g4 := g4.chainTask (.driver (.turnStep (.beginStep .untap)))
          g4.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
        else g3'.chainTask (.driver (.turnStep (.beginStepCont .end)))
      else g3'.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))
    else _) = _
  simp only [hsk1, Bool.true_or, ↓reduceIte, hnotGt, hmsg]
  change (let g3 := g2.recordPhaseEnded .beginning
      if g3.over then g3
      else if g2.inExtraBeginningPhase = true then _
      else g3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) = _
  simp only [hnoExtra2, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 103.8b / 810.6 / 500.11 / 504 / 614.10: Stepping `.beginStepBody .draw`
when `g.skipsFirstDraw = true` for a team player (`(g.teamMembers g.activePlayer).size > 1`,
as in Two-Headed Giant / N-Headed Giant) logs
`"<activePlayer> skips their first draw step (CR 103.8b / 810.6)"`, never calls
`g.draw`, never grants draw-step priority, emits `recordPhaseEnded .beginning`,
and advances directly to `.beginStepCont .precombatMain`. -/
theorem stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_team
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hsk : g.skipsFirstDraw = true)
    (hteam : (g.teamMembers g.activePlayer).size > 1) :
    let g1 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
    let g2 := g1.logMsg s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8b / 810.6)"
    let g3 := g2.recordPhaseEnded .beginning
    g.stepTurnMachineWith drain (.beginStepBody .draw) =
      if g3.over then g3 else g3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain))) := by
  have hnoExtra : g.inExtraBeginningPhase = false :=
    skipsFirstDraw_implies_not_inExtraBeginningPhase g hsk
  let g1 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
  have hft1 : firstTurnFields g1 = firstTurnFields g :=
    change_pregame_firstTurnFields g (.logMsg _) rfl
  have hsk1 : g1.skipsFirstDraw = true := (logMsg_preserves_skipsFirstDraw g _).trans hsk
  have htm1 : (g1.teamMembers g1.activePlayer).size > 1 := by
    have hpl : g1.players = g.players := congrArg FirstTurnFields.players hft1
    have hap : g1.activePlayer = g.activePlayer := congrArg FirstTurnFields.activePlayer hft1
    rw [hap]; unfold teamMembers; rw [hpl]; exact hteam
  let g2 := g1.logMsg s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8b / 810.6)"
  have hft2 : firstTurnFields g2 = firstTurnFields g :=
    (change_pregame_firstTurnFields g1 (.logMsg _) rfl).trans hft1
  have hnoExtra2 : g2.inExtraBeginningPhase = false :=
    (congrArg FirstTurnFields.inExtraBeginningPhase hft2).trans hnoExtra
  have hmsg :
      s!"{g1.playerName g1.activePlayer} skips their first draw step ({"CR 103.8b / 810.6"})" =
        s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8b / 810.6)" := by
    simp only [toString, String.append_assoc]; rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  change (if (g1.skipsFirstDraw || g1.skipsStepByRule .draw) = true then
      let msg :=
        if g1.skipsFirstDraw then
          let crRef := if (g1.teamMembers g1.activePlayer).size > 1 then "CR 103.8b / 810.6" else "CR 103.8a"
          s!"{g1.playerName g1.activePlayer} skips their first draw step ({crRef})"
        else s!"{g1.playerName g1.activePlayer} skips their draw step (CR 614.10)"
      let g2' := g1.logMsg msg
      let wasExtraBeg := g2'.inExtraBeginningPhase
      let g3' := g2'.recordPhaseEnded .beginning
      if g3'.over then g3'
      else if wasExtraBeg then
        if g3'.pendingExtraBeginningPhases > 0 then
          let g4 := g3'.logMsg "An additional beginning phase begins"
          let g4 := g4.chainTask (.driver (.turnStep (.beginStep .untap)))
          g4.chainTask (.driver (.turnStep (.beginStepCont .upkeep)))
        else g3'.chainTask (.driver (.turnStep (.beginStepCont .end)))
      else g3'.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))
    else _) = _
  simp only [hsk1, Bool.true_or, ↓reduceIte, htm1, hmsg]
  change (let g3 := g2.recordPhaseEnded .beginning
      if g3.over then g3
      else if g2.inExtraBeginningPhase = true then _
      else g3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) = _
  simp only [hnoExtra2, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- CR 103.8a–c / 504.1–504.2: Conversely, when the draw step is NOT skipped
(`g1.skipsFirstDraw = false ∧ g1.skipsStepByRule .draw = false`),
`.beginStepBody .draw` executes the turn-based draw
`g1.draw g1.activePlayer 1 (cause := some (.turnBased .drawStepDraw))` and
chains `.receivePriority g1.activePlayer`. -/
theorem stepTurnMachineWith_beginStepBody_draw_not_skipped_draws
    (g : Game) (drain : TrampolineDrain)
    (hover : g.over = false)
    (hnoFirst : g.skipsFirstDraw = false)
    (hnoRule : (g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —").skipsStepByRule .draw = false) :
    let g1 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
    let g2 := g1.draw g1.activePlayer 1 (cause := some (.turnBased .drawStepDraw))
    g.stepTurnMachineWith drain (.beginStepBody .draw) =
      if g2.over then g2 else g2.chainTask (.driver (.receivePriority g2.activePlayer)) := by
  let g1 := g.logMsg s!"— Turn {g.turnNumber}, {g.playerName g.activePlayer}: {Step.draw} —"
  have hsk1 : g1.skipsFirstDraw = false := (logMsg_preserves_skipsFirstDraw g _).trans hnoFirst
  have hor : (g1.skipsFirstDraw || g1.skipsStepByRule .draw) = false := by rw [hsk1, hnoRule]; rfl
  unfold stepTurnMachineWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte]
  change (if (g1.skipsFirstDraw || g1.skipsStepByRule .draw) = true then _
    else
      let g2 := g1.draw g1.activePlayer 1 (cause := some (.turnBased .drawStepDraw))
      if g2.over then g2 else g2.chainTask (.driver (.receivePriority g2.activePlayer))) = _
  rw [hor]
  rfl

private theorem change_popTask_preserves_ft (g : Game) :
    let g' := g.change .popTask
    g'.over = g.over ∧
    g'.pending = g.pending ∧
    g'.players = g.players ∧
    g'.step = g.step ∧
    g'.skipsFirstDraw = g.skipsFirstDraw ∧
    g'.tasks = g.tasks.pop := by
  have h1 := change_pregame_firstTurnFields g .popTask rfl
  have hov := change_preserves_over_of_nonBoundary g .popTask rfl
  have hsk := change_preserves_skipsFirstDraw_of_nonBoundary g .popTask rfl
  have hpend : (g.change .popTask).pending = g.pending := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_ft (·.pending) (fun _ _ _ _ _ _ => rfl)]; rfl
  have hst : (g.change .popTask).step = g.step := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_ft (·.step) (fun _ _ _ _ _ _ => rfl)]; rfl
  have hts : (g.change .popTask).tasks = g.tasks.pop := by
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    rw [applyChange_proj_ft (·.tasks) (fun _ _ _ _ _ _ => rfl)]; rfl
  have hpl : (g.change .popTask).players = g.players := congrArg FirstTurnFields.players h1
  exact ⟨hov, hpend, hpl, hst, hsk, hts⟩

private theorem popEmptyTopContinuationFrames_empty_ft (g : Game)
    (hcont : g.continuations = #[]) :
    g.popEmptyTopContinuationFrames = g := by
  unfold popEmptyTopContinuationFrames
  rw [hcont]
  rfl

private theorem foldl_newlyDeparted_same_players_ft (gBefore : Game)
    (halign : PlayerSeatsAligned gBefore.players) :
    gBefore.players.foldl (fun (acc : Array PlayerId) (pl : Player) =>
      if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
          !acc.contains pl.id then
        acc.push pl.id
      else acc) #[] = #[] := by
  have hmem : ∀ pl ∈ gBefore.players,
      (pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame)) = false := by
    intro pl hpl
    rcases Array.mem_iff_getElem.mp hpl with ⟨i, hi, rfl⟩
    have hid : (gBefore.players[i]'hi).id = ⟨i⟩ := player_id_eq_of_aligned_ft halign i hi
    have hfind : gBefore.findPlayer? (gBefore.players[i]'hi).id = some (gBefore.players[i]'hi) := by
      rw [hid]; unfold findPlayer?
      have hhas : gBefore.HasPlayer ⟨i⟩ := hi
      rw [dite_eq_left hhas]
      rfl
    rw [hfind]
    cases hlt : (gBefore.players[i]'hi).leftTheGame <;> simp [Option.any, hlt]
  rw [← Array.foldl_toList]
  have hloop : ∀ (ls : List Player),
      (∀ pl ∈ ls, pl ∈ gBefore.players) →
      ls.foldl (fun (acc : Array PlayerId) (pl : Player) =>
        if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
            !acc.contains pl.id then
          acc.push pl.id
        else acc) #[] = #[] := by
    intro ls hsub
    induction ls with
    | nil => rfl
    | cons pl rest ih =>
      simp only [List.foldl_cons, hmem pl (hsub pl (by simp)), Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => hsub q (by simp [hq]))
  exact hloop gBefore.players.toList (fun pl hpl => Array.mem_toList_iff.mp hpl)

/-- CR 103.8a–b / 500.11: Single-step trampoline lift for a skipped
`.beginStepAfterPhaseBegan .draw`: pops the frame, suppresses `stepBegan .draw`,
preserves `step` and `players`, and pushes `.beginStepBody .draw`. -/
theorem stepTrampolineOnceWith_beginStepAfterPhaseBegan_draw_skipsFirstDraw
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (hover : g.over = false) (hpend : g.pending = .none)
    (hafter : g.afterRandom = .none) (hstop : g.taskStopDepths = #[])
    (hcont : g.continuations = #[])
    (halign : PlayerSeatsAligned g.players)
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))))
    (hsk : g.skipsFirstDraw = true) :
    let res := g.stepTrampolineOnceWith drain
    res.2 = false ∧
    res.1.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .draw))) ∧
    res.1.step = g.step ∧
    res.1.players = g.players := by
  have hpopC := popEmptyTopContinuationFrames_empty_ft g hcont
  have hpt := change_popTask_preserves_ft g
  have hstop0 : g.activeStopDepth = 0 := by unfold activeStopDepth; rw [hstop]; rfl
  have htasksPop : (g.change .popTask).tasks = baseTasks := by
    rw [hpt.2.2.2.2.2, htasks, Array.pop_push]
  have hszGt : ¬(g.tasks.size ≤ 0) := by rw [htasks, Array.size_push]; omega
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStepAfterPhaseBegan .draw))) := by
    rw [htasks, Array.back?_push]
  have hpne : (Pending.none != Pending.none) = false := rfl
  have hane : (AfterRandom.none != AfterRandom.none) = false := rfl
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpend, hpne,
    hstop0, hszGt, hafter, hane, decide_false, Bool.false_and, Bool.false_or, hback, hpopC,
    withFreshTaskScope, stepTaskFrameWith]
  have hstep : ({ g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }).stepTurnMachineWith
      drain (.beginStepAfterPhaseBegan .draw) =
      ({ g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }).chainTask
        (.driver (.turnStep (.beginStepBody .draw))) :=
    stepTurnMachineWith_beginStepAfterPhaseBegan_draw_skipsFirstDraw _ drain (hpt.1.trans hover) (hpt.2.2.2.2.1.trans hsk)
  simp only [hstep]
  have hch' :
      (({ g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }).chainTask
        (.driver (.turnStep (.beginStepBody .draw)))).tasks =
          baseTasks.push (.driver (.turnStep (.beginStepBody .draw))) ∧
      (({ g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }).chainTask
        (.driver (.turnStep (.beginStepBody .draw)))).step = g.step ∧
      (({ g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }).chainTask
        (.driver (.turnStep (.beginStepBody .draw)))).players = g.players := by
    unfold chainTask
    simp only [Nat.min_self, Nat.lt_irrefl, ↓reduceIte]
    unfold change applyEngineEvent; dsimp only [GameEvent.change]
    refine ⟨?_, ?_, ?_⟩
    · rw [applyChange_proj_ft (·.tasks) (fun _ _ _ _ _ _ => rfl)]
      dsimp only [applyEngineChange, applyTaskOrBatchChange, applyTaskChange, pushEvent]
      change (g.change .popTask).tasks.push _ = _
      rw [htasksPop]
    · rw [applyChange_proj_ft (·.step) (fun _ _ _ _ _ _ => rfl)]; exact hpt.2.2.2.1
    · rw [applyChange_proj_ft (·.players) (fun _ _ _ _ _ _ => rfl)]; exact hpt.2.2.1
  have hdep :
      ((({ g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }).chainTask
        (.driver (.turnStep (.beginStepBody .draw)))).players.foldl
        (fun (acc : Array PlayerId) (pl : Player) =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any Player.leftTheGame && !acc.contains pl.id then
            acc.push pl.id
          else acc) #[]) = #[] := by
    rw [hch'.2.2]
    exact foldl_newlyDeparted_same_players_ft g halign
  simp only [hdep, Array.isEmpty_empty, ↓reduceIte]
  exact ⟨trivial, hch'.1, hch'.2.1, hch'.2.2⟩

/-- CR 103.8a / 500.11 / 504: Single-step trampoline lift for a skipped solo
`.beginStepBody .draw`: pops the frame, logs the CR 103.8a skip message without
drawing a card or granting priority, ends the beginning phase, and schedules
`.beginStepCont .precombatMain`. -/
theorem stepTrampolineOnceWith_beginStepBody_draw_skipsFirstDraw_solo
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (hover : g.over = false) (hpend : g.pending = .none)
    (hafter : g.afterRandom = .none) (hstop : g.taskStopDepths = #[])
    (hcont : g.continuations = #[])
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .draw))))
    (hsk : g.skipsFirstDraw = true)
    (hsoloTeam : (g.teamMembers g.activePlayer).size ≤ 1) :
    let gPop := { g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }
    let g1 := gPop.logMsg s!"— Turn {gPop.turnNumber}, {gPop.playerName gPop.activePlayer}: {Step.draw} —"
    let g2 := g1.logMsg s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8a)"
    let g3 := g2.recordPhaseEnded .beginning
    let gOut := if g3.over then g3 else g3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))
    (g.stepTrampolineOnceWith drain).2 = false ∧
    (g.stepTrampolineOnceWith drain).1 =
      let gRest := { gOut with taskInsertBase :=
        (g.change .popTask).taskInsertBase.map (Game.remapTaskInsertBase (g.change .popTask).tasks gOut.tasks) }
      let newlyDeparted :=
        gRest.players.foldl (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id
          else acc) #[]
      if newlyDeparted.isEmpty then gRest else gRest.appendDepartedManyToTasks newlyDeparted := by
  have hpopC := popEmptyTopContinuationFrames_empty_ft g hcont
  have hpt := change_popTask_preserves_ft g
  have hftPop := change_pregame_firstTurnFields g .popTask rfl
  have hsoloPop : ((g.change .popTask).teamMembers (g.change .popTask).activePlayer).size ≤ 1 := by
    have hpl : (g.change .popTask).players = g.players := congrArg FirstTurnFields.players hftPop
    have hap : (g.change .popTask).activePlayer = g.activePlayer := congrArg FirstTurnFields.activePlayer hftPop
    rw [hap]; unfold teamMembers; rw [hpl]; exact hsoloTeam
  have hstop0 : g.activeStopDepth = 0 := by unfold activeStopDepth; rw [hstop]; rfl
  have hszGt : ¬(g.tasks.size ≤ 0) := by rw [htasks, Array.size_push]; omega
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStepBody .draw))) := by
    rw [htasks, Array.back?_push]
  have hpne : (Pending.none != Pending.none) = false := rfl
  have hane : (AfterRandom.none != AfterRandom.none) = false := rfl
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpend, hpne,
    hstop0, hszGt, hafter, hane, decide_false, Bool.false_and, Bool.false_or, hback, hpopC,
    withFreshTaskScope, stepTaskFrameWith]
  have hstep := stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_solo
    { g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }
    drain (hpt.1.trans hover) (hpt.2.2.2.2.1.trans hsk) hsoloPop
  simp only [hstep, and_self]

/-- CR 103.8b / 500.11 / 504 / 810.6: Single-step trampoline lift for a skipped
Two-Headed Giant (or N-Headed Giant) `.beginStepBody .draw`: pops the frame,
logs the CR 103.8b / 810.6 skip message without drawing a card or granting
priority, ends the beginning phase, and schedules `.beginStepCont .precombatMain`. -/
theorem stepTrampolineOnceWith_beginStepBody_draw_skipsFirstDraw_team
    (g : Game) (drain : TrampolineDrain) (baseTasks : Array TaskFrame)
    (hover : g.over = false) (hpend : g.pending = .none)
    (hafter : g.afterRandom = .none) (hstop : g.taskStopDepths = #[])
    (hcont : g.continuations = #[])
    (htasks : g.tasks = baseTasks.push (.driver (.turnStep (.beginStepBody .draw))))
    (hsk : g.skipsFirstDraw = true)
    (hteam : (g.teamMembers g.activePlayer).size > 1) :
    let gPop := { g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }
    let g1 := gPop.logMsg s!"— Turn {gPop.turnNumber}, {gPop.playerName gPop.activePlayer}: {Step.draw} —"
    let g2 := g1.logMsg s!"{g1.playerName g1.activePlayer} skips their first draw step (CR 103.8b / 810.6)"
    let g3 := g2.recordPhaseEnded .beginning
    let gOut := if g3.over then g3 else g3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))
    (g.stepTrampolineOnceWith drain).2 = false ∧
    (g.stepTrampolineOnceWith drain).1 =
      let gRest := { gOut with taskInsertBase :=
        (g.change .popTask).taskInsertBase.map (Game.remapTaskInsertBase (g.change .popTask).tasks gOut.tasks) }
      let newlyDeparted :=
        gRest.players.foldl (fun acc pl =>
          if pl.leftTheGame && !(g.findPlayer? pl.id).any (·.leftTheGame) && !acc.contains pl.id then
            acc.push pl.id
          else acc) #[]
      if newlyDeparted.isEmpty then gRest else gRest.appendDepartedManyToTasks newlyDeparted := by
  have hpopC := popEmptyTopContinuationFrames_empty_ft g hcont
  have hpt := change_popTask_preserves_ft g
  have hftPop := change_pregame_firstTurnFields g .popTask rfl
  have hteamPop : ((g.change .popTask).teamMembers (g.change .popTask).activePlayer).size > 1 := by
    have hpl : (g.change .popTask).players = g.players := congrArg FirstTurnFields.players hftPop
    have hap : (g.change .popTask).activePlayer = g.activePlayer := congrArg FirstTurnFields.activePlayer hftPop
    rw [hap]; unfold teamMembers; rw [hpl]; exact hteam
  have hstop0 : g.activeStopDepth = 0 := by unfold activeStopDepth; rw [hstop]; rfl
  have hszGt : ¬(g.tasks.size ≤ 0) := by rw [htasks, Array.size_push]; omega
  have hback : g.tasks.back? = some (.driver (.turnStep (.beginStepBody .draw))) := by
    rw [htasks, Array.back?_push]
  have hpne : (Pending.none != Pending.none) = false := rfl
  have hane : (AfterRandom.none != AfterRandom.none) = false := rfl
  unfold stepTrampolineOnceWith
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hpend, hpne,
    hstop0, hszGt, hafter, hane, decide_false, Bool.false_and, Bool.false_or, hback, hpopC,
    withFreshTaskScope, stepTaskFrameWith]
  have hstep := stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_team
    { g.change .popTask with taskInsertBase := some (g.change .popTask).tasks.size }
    drain (hpt.1.trans hover) (hpt.2.2.2.2.1.trans hsk) hteamPop
  simp only [hstep, and_self]

/-! ## Section 6: Concrete End-to-End Non-Vacuity Witnesses (CR 103.8, 103.8a, 103.8b, 103.8c, 728.1) -/

private def cr103_8_player (i : Nat) (nm : String) (tm : Option PlayerId := none)
    (kept : Bool := true) : Player :=
  { id := ⟨i⟩, name := nm, life := if tm.isSome then 30 else 20,
    teammate := tm, keptOpeningHand := kept }

private def cr103_8_twoPlayerGame (active : PlayerId := ⟨0⟩) (sp : PlayerId := ⟨0⟩)
    (first : Bool := true) (extraBeg : Bool := false) (step : Step := .upkeep) : Game :=
  { players := #[cr103_8_player 0 "Alice", cr103_8_player 1 "Bob"]
    activePlayer := active
    startingPlayer := sp
    priority := active
    step := step
    turnNumber := if first then 1 else 2
    isFirstTurn := first
    inExtraBeginningPhase := extraBeg }

private def cr103_8_2hgGame (active : PlayerId := ⟨0⟩) (sp : PlayerId := ⟨0⟩)
    (first : Bool := true) (evs : Array GameEvent := #[]) : Game :=
  { players := #[
      cr103_8_player 0 "Alice" (some ⟨1⟩),
      cr103_8_player 1 "Bob" (some ⟨0⟩),
      cr103_8_player 2 "Carol" (some ⟨3⟩),
      cr103_8_player 3 "Dave" (some ⟨2⟩)]
    activePlayer := active
    startingPlayer := sp
    priority := active
    step := .upkeep
    turnNumber := if first then 1 else 2
    isFirstTurn := first
    events := evs }

private def cr103_8_3pFfaGame : Game :=
  { players := #[cr103_8_player 0 "Alice", cr103_8_player 1 "Bob", cr103_8_player 2 "Carol"]
    activePlayer := ⟨0⟩
    startingPlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .upkeep
    turnNumber := 1
    isFirstTurn := true }

private def cr103_8_3team2hgGame : Game :=
  { players := #[
      cr103_8_player 0 "P0" (some ⟨1⟩),
      cr103_8_player 1 "P1" (some ⟨0⟩),
      cr103_8_player 2 "P2" (some ⟨3⟩),
      cr103_8_player 3 "P3" (some ⟨2⟩),
      cr103_8_player 4 "P4" (some ⟨5⟩),
      cr103_8_player 5 "P5" (some ⟨4⟩)]
    activePlayer := ⟨0⟩
    startingPlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .upkeep
    turnNumber := 1
    isFirstTurn := true }

private def cr103_8_unequal2v1Game : Game :=
  { players := #[
      cr103_8_player 0 "Alice" (some ⟨1⟩),
      cr103_8_player 1 "Bob" (some ⟨0⟩),
      cr103_8_player 2 "Carol" none]
    activePlayer := ⟨0⟩
    startingPlayer := ⟨0⟩
    priority := ⟨0⟩
    step := .upkeep
    turnNumber := 1
    isFirstTurn := true }

private def cr103_8_noDrain : TrampolineDrain := fun g _ => g

private theorem cr103_8_twoPlayer_aligned (active sp : PlayerId) (first extraBeg : Bool) (step : Step) :
    PlayerSeatsAligned (cr103_8_twoPlayerGame active sp first extraBeg step).players := by
  intro i hi
  change i < 2 at hi
  match i with
  | 0 => rfl
  | 1 => rfl

private theorem cr103_8_twoPlayer_solo (active sp : PlayerId) (first extraBeg : Bool) (step : Step) :
    ∀ pl ∈ (cr103_8_twoPlayerGame active sp first extraBeg step).players, pl.teammate = none := by
  intro pl hmem
  rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
  change i < 2 at hi
  match i with
  | 0 => rfl
  | 1 => rfl

private theorem cr103_8_2hg_valid (active sp : PlayerId) (first : Bool) (evs : Array GameEvent) :
    (cr103_8_2hgGame active sp first evs).IsTwoHeadedGiant :=
  { size_eq := rfl
    aligned := fun i hi => by
      change i < 4 at hi
      match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl
    tm0 := rfl, tm1 := rfl, tm2 := rfl, tm3 := rfl }

private theorem skipsStepByRule_empty_ft (g : Game) (st : Step)
    (hobj : g.objects = #[]) (heff : g.activeEffects = #[]) (hidx : g.stateIndex = {}) :
    g.skipsStepByRule st = false := by
  have hzBf : g.zoneObjects .battlefield = #[] := by
    unfold zoneObjects
    simp [hidx, hobj, StateIndex.zoneIds?]
  have hzCmd : g.zoneObjects .command = #[] := by
    unfold zoneObjects
    simp [hidx, hobj, StateIndex.zoneIds?]
  have hbe : g.battlefieldAndEmblems = #[] := by
    unfold battlefieldAndEmblems battlefield
    rw [hzBf, hzCmd]
    rfl
  unfold skipsStepByRule
  rw [hbe, heff]
  simp only [Array.any_empty, Bool.or_self]

private theorem openingBeginCandidates_empty_of_empty_hands_ft (g : Game)
    (hhand : ∀ (i : Nat) (hi : i < g.players.size), (g.players[i]'hi).hand = #[]) :
    g.openingBeginCandidates = #[] := by
  unfold openingBeginCandidates
  dsimp only [Id.run]
  have houter : ∀ (xs : List PlayerId),
      (forIn (m := Id) xs (#[] : Array ObjectId) fun pid r =>
        do
          let r ← forIn (m := Id) (((g.findPlayer? pid).map (·.hand)).getD #[]) r fun id r =>
            match g.findObject? id with
            | some o =>
              match g.openingBeginSpec? o with
              | some (notStarting, _, _) =>
                if !notStarting || pid != g.startingPlayer then pure (ForInStep.yield (r.push id))
                else pure (ForInStep.yield r)
              | none =>
                if (g.openingRevealUpkeepSpec? o).isSome then pure (ForInStep.yield (r.push id))
                else pure (ForInStep.yield r)
            | none => pure (ForInStep.yield r)
          pure (ForInStep.yield r)) = #[] := by
    intro xs
    induction xs with
    | nil => rfl
    | cons pid rest ih =>
      simp only [List.forIn_cons, Bind.bind]
      have hempty : (((g.findPlayer? pid).map (·.hand)).getD #[]) = #[] := by
        unfold findPlayer?
        split
        · rename_i hhas
          exact hhand pid.idx hhas
        · rfl
      rw [hempty]
      exact ih
  rw [← Array.forIn_toList]
  exact houter _

/-- Concrete non-vacuity witness for CR 103.8: once all players have kept
opening hands with no opening-hand actions, `beginMulliganRoundWith` completes
into `finishOpeningHandsWith`, logs `"Alice takes the first turn"`, and enters
`beginTurnWith` with `activePlayer = ⟨0⟩ = startingPlayer`, `turnNumber = 1`,
and `isFirstTurn = true`. -/
theorem concrete_cr103_8_firstTurn_entry_witness :
    let g0 := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .untap
    let gPre := g0.changes #[.pending .none, .mulliganToDeclare #[], .willMulligan #[],
      .mulliganToBottom #[], .awaitingOpeningBegin true]
    let g1 := gPre.change (.awaitingOpeningBegin false)
    let g2 := g1.logMsg s!"{g1.playerName g1.startingPlayer} takes the first turn"
    g0.beginMulliganRoundWith cr103_8_noDrain = g2.beginTurnWith cr103_8_noDrain ∧
    g2.startingPlayer = ⟨0⟩ ∧
    g2.activePlayer = ⟨0⟩ ∧
    g2.turnNumber = 1 ∧
    g2.isFirstTurn = true := by
  let g0 := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .untap
  have hnone : g0.playersStillDecidingMulligan = #[] := by
    unfold playersStillDecidingMulligan playersInOrderFrom
    simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
      g0, cr103_8_twoPlayerGame, List.size_toArray, List.length_cons, List.length_nil,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, List.range'_succ, List.range'_zero,
      List.forIn'_cons, List.forIn'_nil, Id.run, Pure.pure, Bind.bind]
    rfl
  have hnoCand : (g0.changes #[.pending .none, .mulliganToDeclare #[], .willMulligan #[],
      .mulliganToBottom #[], .awaitingOpeningBegin true]).openingBeginCandidates = #[] := by
    let gPre := g0.changes #[.pending .none, .mulliganToDeclare #[], .willMulligan #[],
      .mulliganToBottom #[], .awaitingOpeningBegin true]
    have hpreEq : gPre =
        ((((g0.change (.pending .none)).change (.mulliganToDeclare #[])).change (.willMulligan #[])).change
          (.mulliganToBottom #[])).change (.awaitingOpeningBegin true) := by
      dsimp only [gPre]; unfold changes; rw [← Array.foldl_toList]; rfl
    have hpl : gPre.players = g0.players := by
      have hft : firstTurnFields gPre = firstTurnFields g0 := by
        rw [hpreEq]
        exact (change_pregame_firstTurnFields _ _ rfl).trans <|
          (change_pregame_firstTurnFields _ _ rfl).trans <|
          (change_pregame_firstTurnFields _ _ rfl).trans <|
          (change_pregame_firstTurnFields _ _ rfl).trans
          (change_pregame_firstTurnFields _ _ rfl)
      exact congrArg FirstTurnFields.players hft
    apply openingBeginCandidates_empty_of_empty_hands_ft
    intro i hi
    have hi0 : i < 2 := by rw [hpl] at hi; exact hi
    have hget : (gPre.players[i]'hi) = (g0.players[i]'hi0) := by simp only [hpl]; rfl
    rw [hget]
    match i with
    | 0 => rfl
    | 1 => rfl
  have h1 := beginMulliganRoundWith_all_kept_starts_firstTurn g0 cr103_8_noDrain rfl hnone
  have h2 := finishOpeningHandsWith_no_candidates_starts_firstTurn g0 cr103_8_noDrain rfl rfl rfl hnoCand
  exact ⟨h1.trans h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.2, h2.2.2.2.1⟩

/-- Concrete non-vacuity witness for CR 103.8a:
- Turn 1 (`Alice`, starting player): `skipsFirstDraw = true`,
  `playersReceivePriority = false` on `.draw`, `pass` rejected on `.draw`,
  `.beginStepAfterPhaseBegan .draw` emits no `stepBegan .draw`, and
  `.beginStepBody .draw` logs `"Alice skips their first draw step (CR 103.8a)"`
  without drawing and queues `.beginStepCont .precombatMain`.
- Turn 1 extra beginning phase: `skipsFirstDraw = false`.
- Turn 2 (`Bob`, after `turnBegan ⟨1⟩ false`): `isFirstTurn = false`,
  `skipsFirstDraw = false`, and `playersReceivePriority = true` on `.draw`.
- Turn 3 (`Alice`, after `turnBegan ⟨0⟩ false`): `isFirstTurn = false`,
  `skipsFirstDraw = false`. -/
theorem concrete_cr103_8a_twoPlayer_skips_first_draw_witness :
    let gT1 := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .upkeep
    let gT1Draw := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .draw
    let gT1Extra := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true true .upkeep
    let gT2 := gT1.applyTurnEvent (.turnBegan ⟨1⟩ false)
    let gT3 := gT2.applyTurnEvent (.turnBegan ⟨0⟩ false)
    gT1.skipsFirstDraw = true ∧
    gT1Draw.playersReceivePriority = false ∧
    gT1Draw.pass ⟨0⟩ = .error "No player receives priority right now (CR 117.3a / 514.3)" ∧
    gT1.stepTurnMachineWith cr103_8_noDrain (.beginStepAfterPhaseBegan .draw) =
      gT1.chainTask (.driver (.turnStep (.beginStepBody .draw))) ∧
    (let m1 := gT1.logMsg s!"— Turn {gT1.turnNumber}, {gT1.playerName gT1.activePlayer}: {Step.draw} —"
     let m2 := m1.logMsg s!"{m1.playerName m1.activePlayer} skips their first draw step (CR 103.8a)"
     let m3 := m2.recordPhaseEnded .beginning
     gT1.stepTurnMachineWith cr103_8_noDrain (.beginStepBody .draw) =
       if m3.over then m3 else m3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) ∧
    gT1Extra.skipsFirstDraw = false ∧
    gT2.isFirstTurn = false ∧
    gT2.skipsFirstDraw = false ∧
    ({ gT2 with step := .draw }).playersReceivePriority = true ∧
    gT3.isFirstTurn = false ∧
    gT3.skipsFirstDraw = false := by
  let gT1 := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .upkeep
  let gT1Draw := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .draw
  let gT1Extra := cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true true .upkeep
  let gT2 := gT1.applyTurnEvent (.turnBegan ⟨1⟩ false)
  let gT3 := gT2.applyTurnEvent (.turnBegan ⟨0⟩ false)
  have halign1 : PlayerSeatsAligned gT1.players := cr103_8_twoPlayer_aligned ⟨0⟩ ⟨0⟩ true false .upkeep
  have hsolo1 : ∀ pl ∈ gT1.players, pl.teammate = none := cr103_8_twoPlayer_solo ⟨0⟩ ⟨0⟩ true false .upkeep
  have halign1D : PlayerSeatsAligned gT1Draw.players := cr103_8_twoPlayer_aligned ⟨0⟩ ⟨0⟩ true false .draw
  have hsolo1D : ∀ pl ∈ gT1Draw.players, pl.teammate = none := cr103_8_twoPlayer_solo ⟨0⟩ ⟨0⟩ true false .draw
  have hsk1 : gT1.skipsFirstDraw = true :=
    (skipsFirstDraw_two_player_solo_iff gT1 halign1 hsolo1 rfl).mpr ⟨rfl, rfl, rfl, rfl⟩
  have hsk1Draw : gT1Draw.skipsFirstDraw = true :=
    (skipsFirstDraw_two_player_solo_iff gT1Draw halign1D hsolo1D rfl).mpr ⟨rfl, rfl, rfl, rfl⟩
  have hsoloTm : (gT1.teamMembers gT1.activePlayer).size ≤ 1 := by
    change ((cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .upkeep).teamMembers ⟨0⟩).size ≤ 1
    unfold teamMembers
    have hno : (cr103_8_twoPlayerGame ⟨0⟩ ⟨0⟩ true false .upkeep).players.any (·.teammate.isSome) = false := by
      rw [← Array.any_toList]; rfl
    simp [hno]
  have ht2 := applyTurnEvent_turnBegan_solo_clears_isFirstTurn gT1 hsolo1 ⟨1⟩ false
  have hsk2 : gT2.skipsFirstDraw = false :=
    skipsFirstDraw_after_solo_turnBegan_false gT1 halign1 hsolo1 rfl ⟨1⟩ false
  have hsk2Draw : ({ gT2 with step := .draw }).skipsFirstDraw = false := hsk2
  have hns : (if hseats : 0 < (gT1.currentSharedTurnState (some 0)).1.size then
      false == (gT1.currentSharedTurnState (some 0)).2 &&
        gT1.areTeammates ((gT1.currentSharedTurnState (some 0)).1[0]'hseats) ⟨1⟩ &&
        !(gT1.currentSharedTurnState (some 0)).1.contains ⟨1⟩
    else false) = false := by
    split
    · rw [areTeammates_false_of_solo_ft gT1 hsolo1]; simp
    · rfl
  have hT2Eq : gT2.players = gT1.players.map (fun p =>
      if p.id == ⟨1⟩ || gT1.areTeammates ⟨1⟩ p.id then
        { p with skipAllCombatThisTurn := p.skipAllCombatNextTurn, skipAllCombatNextTurn := false }
      else if p.skipAllCombatThisTurn then { p with skipAllCombatThisTurn := false } else p) ∧
      gT2.objects = #[] ∧ gT2.activeEffects = #[] ∧ gT2.stateIndex = {} := by
    dsimp only [gT2]; unfold applyTurnEvent applyTurnBeganEvent
    dsimp only
    have hback : gT1.events.back? = none := rfl
    rw [hback]
    dsimp only
    simp only [hns, Bool.false_eq_true, ↓reduceIte]
    unfold clearSummoningSickFor
    exact ⟨rfl, by simp [gT1, cr103_8_twoPlayerGame], rfl, rfl⟩
  have hnoRule2 : ({ gT2 with step := .draw }).skipsStepByRule .draw = false :=
    skipsStepByRule_empty_ft { gT2 with step := .draw } .draw hT2Eq.2.1 hT2Eq.2.2.1 hT2Eq.2.2.2
  have ht3 : gT3.isFirstTurn = false :=
    applyTurnEvent_turnBegan_preserves_isFirstTurn_false gT2 ht2.1 ⟨0⟩ false
  have hsk3 : gT3.skipsFirstDraw = false := by
    have hsolo2 : ∀ pl ∈ gT2.players, pl.teammate = none := by
      intro pl hmem
      rw [hT2Eq.1] at hmem
      rcases Array.mem_map.mp hmem with ⟨orig, horig, rfl⟩
      have ho := hsolo1 orig horig
      split
      · exact ho
      · split <;> exact ho
    have halign2 : PlayerSeatsAligned gT2.players := by
      intro i hi
      have hi0 : i < gT1.players.size := by rw [hT2Eq.1, Array.size_map] at hi; exact hi
      have hget : gT2.players[i]'hi =
          (fun p => if p.id == ⟨1⟩ || gT1.areTeammates ⟨1⟩ p.id then
              { p with skipAllCombatThisTurn := p.skipAllCombatNextTurn, skipAllCombatNextTurn := false }
            else if p.skipAllCombatThisTurn then { p with skipAllCombatThisTurn := false } else p) (gT1.players[i]'hi0) := by
        simp only [hT2Eq.1, Array.getElem_map]
      rw [hget]
      dsimp only
      split
      · exact halign1 i hi0
      · split <;> exact halign1 i hi0
    have h2_2 : gT2.players.size = 2 := by rw [hT2Eq.1, Array.size_map]; rfl
    exact skipsFirstDraw_after_solo_turnBegan_false gT2 halign2 hsolo2 h2_2 ⟨0⟩ false
  exact ⟨hsk1,
    playersReceivePriority_draw_of_skipsFirstDraw gT1Draw rfl hsk1Draw,
    pass_draw_skipsFirstDraw_error gT1Draw ⟨0⟩ rfl rfl rfl hsk1Draw,
    stepTurnMachineWith_beginStepAfterPhaseBegan_draw_skipsFirstDraw gT1 cr103_8_noDrain rfl hsk1,
    stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_solo gT1 cr103_8_noDrain rfl hsk1 hsoloTm,
    skipsFirstDraw_false_of_inExtraBeginningPhase gT1Extra rfl,
    ht2.1, hsk2,
    playersReceivePriority_draw_of_not_skipped { gT2 with step := .draw } rfl hsk2Draw hnoRule2,
    ht3, hsk3⟩

private def cr103_8_2hg_gA1 : Game :=
  cr103_8_2hgGame ⟨0⟩ ⟨0⟩ true #[GameEvent.engine 1 (.startingPlayer ⟨0⟩)]

private def cr103_8_2hg_gB1 : Game :=
  cr103_8_2hgGame ⟨1⟩ ⟨0⟩ true #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false)]

private def cr103_8_2hg_gBRestart : Game :=
  cr103_8_2hgGame ⟨1⟩ ⟨0⟩ true #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.turnBegan 2 ⟨2⟩ (extra := false),
    GameEvent.engine 2 (.restartGame ⟨0⟩ #[]),
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false)]

private def cr103_8_2hg_gC2 : Game :=
  cr103_8_2hgGame ⟨2⟩ ⟨0⟩ false #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false),
    GameEvent.turnBegan 2 ⟨2⟩ (extra := false)]

private def cr103_8_2hg_gD2 : Game :=
  cr103_8_2hgGame ⟨3⟩ ⟨0⟩ false #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false),
    GameEvent.turnBegan 2 ⟨2⟩ (extra := false),
    GameEvent.turnBegan 2 ⟨3⟩ (extra := false)]

private def cr103_8_2hg_gA3 : Game :=
  cr103_8_2hgGame ⟨0⟩ ⟨0⟩ false #[]

private def cr103_8_2hg_gB3 : Game :=
  cr103_8_2hgGame ⟨1⟩ ⟨0⟩ false #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false),
    GameEvent.turnBegan 2 ⟨2⟩ (extra := false),
    GameEvent.turnBegan 3 ⟨0⟩ (extra := false),
    GameEvent.turnBegan 3 ⟨1⟩ (extra := false)]

private def cr103_8_2hg_gBExtra : Game :=
  cr103_8_2hgGame ⟨1⟩ ⟨0⟩ false #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false),
    GameEvent.turnBegan 2 ⟨0⟩ (extra := true),
    GameEvent.turnBegan 2 ⟨1⟩ (extra := true)]

/-- Concrete non-vacuity witness for CR 103.8b (and CR 728.1 restart):
- Team 0 Seat 1 (`Alice`) on Turn 1: `skipsFirstDraw = true`, `.beginStepBody .draw`
  logs `"Alice skips their first draw step (CR 103.8b / 810.6)"` and advances to
  `.beginStepCont .precombatMain`.
- Team 0 Seat 2 (`Bob`) on shared Turn 1 (`turnBegan 1 ⟨1⟩ false` after
  `.startingPlayer ⟨0⟩`): `skipsFirstDraw = true`, `.beginStepBody .draw` logs
  `"Bob skips their first draw step (CR 103.8b / 810.6)"`.
- Restarted 2HG game (`restartGame ⟨0⟩ #[]` after a prior Turn 2, followed by
  `turnBegan 1 ⟨1⟩ false`): `Bob` still has `skipsFirstDraw = true`.
- Opposing Team 1 (`Carol` and `Dave`): `skipsFirstDraw = false`.
- Team 0 Turn 3 (`Alice` with `isFirstTurn = false`, `Bob` after `Carol`'s turn)
  and Team 0 extra turn (`turnBegan 2 ⟨1⟩ true`): `skipsFirstDraw = false`. -/
theorem concrete_cr103_8b_twoHeadedGiant_witness :
    cr103_8_2hg_gA1.skipsFirstDraw = true ∧
    (let m1 := cr103_8_2hg_gA1.logMsg s!"— Turn {cr103_8_2hg_gA1.turnNumber}, {cr103_8_2hg_gA1.playerName cr103_8_2hg_gA1.activePlayer}: {Step.draw} —"
     let m2 := m1.logMsg s!"{m1.playerName m1.activePlayer} skips their first draw step (CR 103.8b / 810.6)"
     let m3 := m2.recordPhaseEnded .beginning
     cr103_8_2hg_gA1.stepTurnMachineWith cr103_8_noDrain (.beginStepBody .draw) =
       if m3.over then m3 else m3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) ∧
    cr103_8_2hg_gB1.skipsFirstDraw = true ∧
    (let m1 := cr103_8_2hg_gB1.logMsg s!"— Turn {cr103_8_2hg_gB1.turnNumber}, {cr103_8_2hg_gB1.playerName cr103_8_2hg_gB1.activePlayer}: {Step.draw} —"
     let m2 := m1.logMsg s!"{m1.playerName m1.activePlayer} skips their first draw step (CR 103.8b / 810.6)"
     let m3 := m2.recordPhaseEnded .beginning
     cr103_8_2hg_gB1.stepTurnMachineWith cr103_8_noDrain (.beginStepBody .draw) =
       if m3.over then m3 else m3.chainTask (.driver (.turnStep (.beginStepCont .precombatMain)))) ∧
    cr103_8_2hg_gBRestart.skipsFirstDraw = true ∧
    cr103_8_2hg_gC2.skipsFirstDraw = false ∧
    cr103_8_2hg_gD2.skipsFirstDraw = false ∧
    cr103_8_2hg_gA3.skipsFirstDraw = false ∧
    cr103_8_2hg_gB3.skipsFirstDraw = false ∧
    cr103_8_2hg_gBExtra.skipsFirstDraw = false := by
  have h2A1 : cr103_8_2hg_gA1.IsTwoHeadedGiant := cr103_8_2hg_valid ⟨0⟩ ⟨0⟩ true _
  have h2B1 : cr103_8_2hg_gB1.IsTwoHeadedGiant := cr103_8_2hg_valid ⟨1⟩ ⟨0⟩ true _
  have h2BR : cr103_8_2hg_gBRestart.IsTwoHeadedGiant := cr103_8_2hg_valid ⟨1⟩ ⟨0⟩ true _
  have h2C2 : cr103_8_2hg_gC2.IsTwoHeadedGiant := cr103_8_2hg_valid ⟨2⟩ ⟨0⟩ false _
  have h2D2 : cr103_8_2hg_gD2.IsTwoHeadedGiant := cr103_8_2hg_valid ⟨3⟩ ⟨0⟩ false _
  have h2B3 : cr103_8_2hg_gB3.IsTwoHeadedGiant := cr103_8_2hg_valid ⟨1⟩ ⟨0⟩ false _
  have hskA1 : cr103_8_2hg_gA1.skipsFirstDraw = true := skipsFirstDraw_2hg_starting_firstSeat cr103_8_2hg_gA1 h2A1 rfl rfl rfl rfl
  have hmateB1 : cr103_8_2hg_gB1.areTeammates cr103_8_2hg_gB1.startingPlayer cr103_8_2hg_gB1.activePlayer = true :=
    (h2B1.areTeammates_iff ⟨0⟩ ⟨1⟩ (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)
  have hskB1 : cr103_8_2hg_gB1.skipsFirstDraw = true :=
    skipsFirstDraw_2hg_starting_secondSeat_of_shared_firstTurn cr103_8_2hg_gB1 h2B1 rfl rfl (by decide) hmateB1
      [] [] [] 1 1 ⟨0⟩ none (.gameRule .stepAdvance) none rfl (by simp) (by simp)
  have hmateBR : cr103_8_2hg_gBRestart.areTeammates cr103_8_2hg_gBRestart.startingPlayer cr103_8_2hg_gBRestart.activePlayer = true :=
    (h2BR.areTeammates_iff ⟨0⟩ ⟨1⟩ (by decide)).mpr (Or.inl ⟨rfl, rfl⟩)
  have hskBR : cr103_8_2hg_gBRestart.skipsFirstDraw = true :=
    skipsFirstDraw_2hg_starting_secondSeat_after_restart cr103_8_2hg_gBRestart h2BR rfl rfl (by decide) hmateBR
      [GameEvent.engine 1 (.startingPlayer ⟨0⟩), GameEvent.turnBegan 2 ⟨2⟩ (extra := false)] [] []
      2 1 ⟨0⟩ #[] none (.gameRule .stepAdvance) none rfl (by simp) (by simp)
  have hnotC2 : cr103_8_2hg_gC2.areTeammates cr103_8_2hg_gC2.startingPlayer cr103_8_2hg_gC2.activePlayer = false := by
    apply Bool.eq_false_iff.mpr; intro ht; have := (h2C2.areTeammates_iff ⟨0⟩ ⟨2⟩ (by decide)).mp ht; simp at this
  have hnotD2 : cr103_8_2hg_gD2.areTeammates cr103_8_2hg_gD2.startingPlayer cr103_8_2hg_gD2.activePlayer = false := by
    apply Bool.eq_false_iff.mpr; intro ht; have := (h2D2.areTeammates_iff ⟨0⟩ ⟨3⟩ (by decide)).mp ht; simp at this
  have hnotC_B3 : cr103_8_2hg_gB3.areTeammates cr103_8_2hg_gB3.startingPlayer ⟨2⟩ = false := by
    apply Bool.eq_false_iff.mpr; intro ht; have := (h2B3.areTeammates_iff ⟨0⟩ ⟨2⟩ (by decide)).mp ht; simp at this
  have htmA1 : (cr103_8_2hg_gA1.teamMembers cr103_8_2hg_gA1.activePlayer).size > 1 := by
    change (cr103_8_2hg_gA1.teamMembers ⟨0⟩).size > 1
    rw [h2A1.teamMembers_size ⟨0⟩ (by decide)]; decide
  have htmB1 : (cr103_8_2hg_gB1.teamMembers cr103_8_2hg_gB1.activePlayer).size > 1 := by
    change (cr103_8_2hg_gB1.teamMembers ⟨1⟩).size > 1
    rw [h2B1.teamMembers_size ⟨1⟩ (by decide)]; decide
  exact ⟨hskA1,
    stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_team cr103_8_2hg_gA1 cr103_8_noDrain rfl hskA1 htmA1,
    hskB1,
    stepTurnMachineWith_beginStepBody_draw_skipsFirstDraw_team cr103_8_2hg_gB1 cr103_8_noDrain rfl hskB1 htmB1,
    hskBR,
    skipsFirstDraw_2hg_opposing_team_false cr103_8_2hg_gC2 (by decide) hnotC2,
    skipsFirstDraw_2hg_opposing_team_false cr103_8_2hg_gD2 (by decide) hnotD2,
    skipsFirstDraw_2hg_starting_firstSeat_laterTurn_false cr103_8_2hg_gA3 rfl rfl,
    skipsFirstDraw_2hg_starting_secondSeat_after_opponent_turn_false cr103_8_2hg_gB3 (by decide)
      [GameEvent.engine 1 (.startingPlayer ⟨0⟩), GameEvent.turnBegan 1 ⟨1⟩ (extra := false)]
      [GameEvent.turnBegan 3 ⟨0⟩ (extra := false), GameEvent.turnBegan 3 ⟨1⟩ (extra := false)]
      2 ⟨2⟩ false (.gameRule .stepAdvance) none hnotC_B3 rfl (by
        intro ev hev; simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl <;> exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩),
    skipsFirstDraw_2hg_starting_secondSeat_extraTurn_false cr103_8_2hg_gBExtra (by decide)
      [GameEvent.engine 1 (.startingPlayer ⟨0⟩), GameEvent.turnBegan 1 ⟨1⟩ (extra := false)]
      [GameEvent.turnBegan 2 ⟨1⟩ (extra := true)]
      2 ⟨0⟩ (.gameRule .stepAdvance) none rfl (by
        intro ev hev; simp only [List.mem_singleton] at hev
        subst hev; exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩)⟩

private def cr103_8_3hgGame (active : PlayerId := ⟨0⟩) (first : Bool := true)
    (evs : Array GameEvent := #[]) : Game :=
  { players := #[
      cr103_8_player 0 "P0" (some ⟨1⟩),
      cr103_8_player 1 "P1" (some ⟨2⟩),
      cr103_8_player 2 "P2" (some ⟨0⟩),
      cr103_8_player 3 "P3" (some ⟨4⟩),
      cr103_8_player 4 "P4" (some ⟨5⟩),
      cr103_8_player 5 "P5" (some ⟨3⟩)]
    activePlayer := active
    startingPlayer := ⟨0⟩
    priority := active
    step := .upkeep
    turnNumber := if first then 1 else 2
    isFirstTurn := first
    events := evs }

private theorem cr103_8_3hg_valid (active : PlayerId) (first : Bool) (evs : Array GameEvent) :
    (cr103_8_3hgGame active first evs).IsThreeHeadedGiant :=
  { size_eq := rfl
    aligned := fun i hi => by
      change i < 6 at hi
      match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
    tm0 := rfl, tm1 := rfl, tm2 := rfl, tm3 := rfl, tm4 := rfl, tm5 := rfl }

private def cr103_8_3hg_g0 : Game :=
  cr103_8_3hgGame ⟨0⟩ true #[GameEvent.engine 1 (.startingPlayer ⟨0⟩)]

private def cr103_8_3hg_g1 : Game :=
  cr103_8_3hgGame ⟨1⟩ true #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none,
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false),
    GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none]

private def cr103_8_3hg_g2 : Game :=
  cr103_8_3hgGame ⟨2⟩ true #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none,
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false),
    GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none,
    GameEvent.turnBegan 1 ⟨2⟩ (extra := false),
    GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none]

private def cr103_8_3hg_g3 : Game :=
  cr103_8_3hgGame ⟨3⟩ false #[
    GameEvent.engine 1 (.startingPlayer ⟨0⟩),
    GameEvent.turnBegan 1 ⟨1⟩ (extra := false),
    GameEvent.turnBegan 1 ⟨2⟩ (extra := false),
    GameEvent.turnBegan 2 ⟨3⟩ (extra := false)]

/-- Concrete non-vacuity witness for CR 103.8b / 810.11 Three-Headed Giant:
all three seats on the starting team (`P0`, `P1`, `P2`, with realistic
intervening `stepBegan` non-boundary events) skip their first draw step, while
opposing-team seat `P3` does not. -/
theorem concrete_cr103_8b_threeHeadedGiant_witness :
    cr103_8_3hg_g0.skipsFirstDraw = true ∧
    cr103_8_3hg_g1.skipsFirstDraw = true ∧
    cr103_8_3hg_g2.skipsFirstDraw = true ∧
    cr103_8_3hg_g3.skipsFirstDraw = false := by
  have hnbStep : isNonTurnBoundaryEvent
      (GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none) :=
    ⟨fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
  exact ⟨
    skipsFirstDraw_3hg_starting_firstSeat cr103_8_3hg_g0 (cr103_8_3hg_valid _ _ _) rfl rfl rfl rfl,
    skipsFirstDraw_3hg_starting_secondSeat_of_shared_firstTurn cr103_8_3hg_g1
      (cr103_8_3hg_valid _ _ _) rfl rfl rfl rfl
      [] [GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none]
      [GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none]
      1 1 ⟨0⟩ none none (.gameRule .stepAdvance) rfl
      (by intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact hnbStep)
      (by intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact hnbStep),
    skipsFirstDraw_3hg_starting_teammate_firstTurn cr103_8_3hg_g2
      (cr103_8_3hg_valid _ _ _) rfl rfl rfl rfl
      [] [GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none]
      [GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none]
      [GameEvent.rules 1 (.turn (.stepBegan .upkeep)) (.gameRule .stepAdvance) none]
      1 1 1 ⟨0⟩ none none none (.gameRule .stepAdvance) (.gameRule .stepAdvance) rfl
      (by intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact hnbStep)
      (by intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact hnbStep)
      (by intro ev hev; simp only [List.mem_singleton] at hev; subst hev; exact hnbStep),
    skipsFirstDraw_3hg_opposing_team_false cr103_8_3hg_g3 (cr103_8_3hg_valid _ _ _) rfl (Or.inl rfl)⟩

/-- Concrete non-vacuity witness for CR 103.8c:
- 3-player Free-for-All (`Alice`, `Bob`, `Carol`): `skipsFirstDraw = false`,
  `playersReceivePriority = true` on `.draw`, and `.beginStepAfterPhaseBegan .draw`
  records `stepBegan .draw` before chaining `.beginStepBody .draw`.
- 6-player 3-team 2HG (`{P0,P1}`, `{P2,P3}`, `{P4,P5}`): `skipsFirstDraw = false`.
- 3-player unequal 2v1 (`{Alice,Bob}` vs. `{Carol}`): `skipsFirstDraw = false`. -/
theorem concrete_cr103_8c_multiplayer_no_skip_witness :
    let g3 := cr103_8_3pFfaGame
    g3.skipsFirstDraw = false ∧
    ({ g3 with step := .draw }).playersReceivePriority = true ∧
    (let gStep := g3.recordStepBegan .draw
     g3.stepTurnMachineWith cr103_8_noDrain (.beginStepAfterPhaseBegan .draw) =
       if gStep.over then gStep else gStep.chainTask (.driver (.turnStep (.beginStepBody .draw)))) ∧
    cr103_8_3team2hgGame.skipsFirstDraw = false ∧
    cr103_8_unequal2v1Game.skipsFirstDraw = false := by
  let g3 := cr103_8_3pFfaGame
  have halign3 : PlayerSeatsAligned g3.players := by
    intro i hi; change i < 3 at hi; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have hsolo3 : ∀ pl ∈ g3.players, pl.teammate = none := by
    intro pl hmem; rcases Array.mem_iff_getElem.mp hmem with ⟨i, hi, rfl⟩
    change i < 3 at hi; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have hsk3 : g3.skipsFirstDraw = false :=
    skipsFirstDraw_solo_multiplayer_ge_three_false g3 halign3 hsolo3 (by decide)
  have hnoRule3 : g3.skipsStepByRule .draw = false :=
    skipsStepByRule_empty_ft g3 .draw rfl rfl rfl
  have hnoRule3Draw : ({ g3 with step := .draw }).skipsStepByRule .draw = false :=
    skipsStepByRule_empty_ft { g3 with step := .draw } .draw rfl rfl rfl
  have h3t : cr103_8_3team2hgGame.IsThreeTeam2HG :=
    { size_eq := rfl
      aligned := fun i hi => by
        change i < 6 at hi
        match i with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl
      tm0 := rfl, tm1 := rfl, tm2 := rfl, tm3 := rfl, tm4 := rfl, tm5 := rfl }
  have h2v1 : cr103_8_unequal2v1Game.IsUnequalTwoTeam2v1 :=
    { size_eq := rfl
      aligned := fun i hi => by
        change i < 3 at hi
        match i with | 0 => rfl | 1 => rfl | 2 => rfl
      tm0 := rfl, tm1 := rfl, tm2 := rfl }
  exact ⟨hsk3,
    playersReceivePriority_draw_of_not_skipped { g3 with step := .draw } rfl hsk3 hnoRule3Draw,
    stepTurnMachineWith_beginStepAfterPhaseBegan_draw_not_skipped g3 cr103_8_noDrain rfl hsk3 hnoRule3,
    skipsFirstDraw_three_team_2hg_false cr103_8_3team2hgGame h3t,
    skipsFirstDraw_unequal_2v1_false cr103_8_unequal2v1Game h2v1⟩

end Game
end Mtg.Engine
