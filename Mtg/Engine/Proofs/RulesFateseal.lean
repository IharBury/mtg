import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Card.Effect
import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Proofs.CardAstExprFold
import Mtg.Engine.Proofs.RulesDecisions

/-!
# CR 701.29 Fateseal Contracts (`Mtg.Engine.Proofs.RulesFateseal`)

Non-precompiled Tier-B kernel-checked theorem suite covering **CR 701.29**
(sole subrule **CR 701.29a**: *"To 'fateseal N' means to look at the top N cards
of an opponent's library, then put any number of them on the bottom of that
library in any order and the rest on top of that library in any order."*):

- **Card AST, `AstTransform`, Layer-3 `HasTextChange`, & CR 605.1a**:
  - `fateseal_applyTextChanges`, `fateseal_applyTextChanges_empty`: functorial
    Layer-3 text-change propagation into `who` and `amount` (CR 612.2 / 613.1c).
  - `mapPlayerOp_fateseal`, `substX_mapPlayerOp_fateseal`: functorial AST
    transformation and `ValueExpr.chosenX` substitution.
  - `movesToOrFromLibrary_fateseal`: `Instruction.movesToOrFromLibrary` returns
    `false` because fateseal reorders within a library without moving cards to or
    from it (CR 605.1a).
  - `fateseal_doesNothing_false`: `Instruction.doesNothing` returns `false`.
- **CR 102.1–102.3 / CR 104.5 / CR 800.4 Opponent Eligibility (`Game.livingOpponents`)**:
  - `fateseal_mem_livingOpponents_iff`: exact biconditional characterizing eligible opponents.
  - `self_not_mem_livingOpponents`, `teammate_not_mem_livingOpponents`,
    `departed_not_mem_livingOpponents`.
- **CR 701.29a Top-`N` Looked-At Cards (`Game.scryLookedIds`)**:
  - `scryLookedIds_size`, `scryLookedIds_zero`, `scryLookedIds_eq_extract`,
    `scryLookedIds_top_last`.
- **CR 701.29a `beginFatesealWithOpponent` & `beginFateseal` State-Transition Contracts**:
  - `beginFatesealWithOpponent_not_stillInGame_actor`,
    `beginFatesealWithOpponent_not_stillInGame_opp`,
    `beginFatesealWithOpponent_self`,
    `beginFatesealWithOpponent_teammate`,
    `beginFatesealWithOpponent_zero_state`,
    `beginFatesealWithOpponent_empty_library`,
    `beginFatesealWithOpponent_nonempty_library`.
  - `beginFateseal_not_stillInGame`, `beginFateseal_zero_state`,
    `beginFateseal_no_opponents_state`, `beginFateseal_single_opponent`,
    `beginFateseal_multi_opponents` (CR 115.10a non-targeting opponent choice).
- **CR 701.29a `checkLookedPiles` & `finishFateseal` Validation Contracts**:
  - `checkLookedPiles_fateseal_ok_iff`, `finishFateseal_err_of_pending_none`,
    `finishFateseal_err_of_pending_scry`, `finishFateseal_err_of_pending_surveil`,
    `finishFateseal_err_of_wrong_player`, `finishFateseal_err_of_not_perm`.
- **CR 701.29a `PlayerEvent.fatesealed` Library-Reordering Reducer Contracts**:
  - `applyPlayerEvent_fatesealed_players_size`, `applyPlayerEvent_fatesealed_eq`,
    `applyPlayerEvent_fatesealed_other_player_unchanged`,
    `applyPlayerEvent_fatesealed_objects_unchanged`, `applyPlayerEvent_fatesealed_empty_noop`,
    `applyPlayerEvent_fatesealed_lower_eq_prefix`, `applyPlayerEvent_fatesealed_library_exact`,
    `applyPlayerEvent_fatesealed_library_perm`, `applyPlayerEvent_fatesealed_new_top`,
    `applyPlayerEvent_fatesealed_new_bottom`.
- **CR 701.29a APNAP Multi-Player Loop & Scry/Surveil Separation**:
  - `execFatesealLoopStep_empty`, `execFatesealLoopStep_skips_departed`,
    `scried_ignores_fatesealed`, `surveilled_ignores_fatesealed`,
    `fatesealedThisTurn_singleton`, `fatesealedThisTurn_zero_asked_false`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqObjectIdFS : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

private local instance instLawfulBEqPlayerIdFS : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i r1 r2
    change (r1 == r2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk r => exact beq_self_eq_true r

/-! ### 1. Card AST, `AstTransform`, Layer-3 `HasTextChange`, & CR 605.1a -/

/-- CR 612.2 / 613.1c: Layer-3 `HasTextChange` propagates functorially into `who`
and `amount` of `PlayerOp.fateseal`. -/
theorem fateseal_applyTextChanges (tcs : Array TextChange) (who : PlayerExpr) (amt : ValueExpr) :
    HasTextChange.applyTextChanges tcs (PlayerOp.fateseal who amt) =
      PlayerOp.fateseal (HasTextChange.applyTextChanges tcs who)
        (HasTextChange.applyTextChanges tcs amt) := by
  change (if tcs.isEmpty then PlayerOp.fateseal who amt
          else PlayerOp.fateseal (HasTextChange.applyTextChanges tcs who)
            (HasTextChange.applyTextChanges tcs amt)) = _
  split
  · rename_i hemp
    simp [HasTextChange.applyTextChanges, hemp]
  · rfl

theorem fateseal_applyTextChanges_empty (who : PlayerExpr) (amt : ValueExpr) :
    HasTextChange.applyTextChanges #[] (PlayerOp.fateseal who amt) =
      PlayerOp.fateseal who amt := rfl

theorem mapPlayerOp_fateseal (tr : AstTransform) (who : PlayerExpr) (amt : ValueExpr) :
    tr.mapPlayerOp (.fateseal who amt) =
      .fateseal (tr.expr.mapPlayerExpr who) (tr.expr.mapValueExpr amt) := rfl

theorem substX_mapPlayerOp_fateseal (xVal : ValueExpr) :
    ({ expr := { onValueExpr := fun | .chosenX => xVal | v => v } } : AstTransform).mapPlayerOp
        (.fateseal .you .chosenX) =
      .fateseal .you xVal := by
  simp [AstTransform.mapPlayerOp, ExprTransform.mapPlayerExpr, ExprTransform.mapValueExpr,
    ExprTransform.mapPlayerExprLeaf, ExprTransform.mapValueExprLeaf, ExprFold.valueExprSingleObj?]

/-- CR 605.1a / 701.29a: Fateseal reorders cards within an opponent's library without
moving any card to or from a library, so `Instruction.movesToOrFromLibrary` is `false`. -/
theorem movesToOrFromLibrary_fateseal (who : PlayerExpr) (amt : ValueExpr) :
    Instruction.movesToOrFromLibrary (.player (.fateseal who amt)) = false := by
  have hpres : Instruction.movesToOrFromLibraryFold.expr.Preserves Eq :=
    { refl := fun _ => rfl
      trans := fun _ _ _ h1 h2 => h1.trans h2
      onVar := fun _ _ => rfl
      onObjectRef := fun _ _ => rfl
      onPlayerExpr := fun _ _ => rfl
      onObjectPred := fun _ _ => rfl
      onObjectExpr := fun _ _ => rfl
      onValueExpr := fun _ _ => rfl
      onManaSpentPred := fun _ _ => rfl
      onEventHistoryPred := fun _ _ => rfl
      onCondition := fun _ _ => rfl }
  unfold Instruction.movesToOrFromLibrary
  simp only [AstFold.foldInstruction, AstFold.foldInstructionLeaf,
    Instruction.movesToOrFromLibraryFold, AstFold.foldPlayerOp, Bool.false_or]
  have hw : false = ({ shortCircuit := id } : ExprFold Bool).foldPlayerExpr false who :=
    ExprFold.foldPlayerExpr_rel hpres false who
  rw [← hw]
  change (if false then false else ({ shortCircuit := id } : ExprFold Bool).foldValueExpr false amt) = false
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact (ExprFold.foldValueExpr_rel hpres false amt).symm

theorem fateseal_doesNothing_false (who : PlayerExpr) (amt : ValueExpr) :
    Instruction.doesNothing (.player (.fateseal who amt)) = false := by
  simp [Instruction.doesNothing]

namespace Game

/-! ### 2. CR 102.1–102.3 / CR 104.5 / CR 800.4 Opponent Eligibility -/

/-- Exact membership characterization of `Game.livingOpponents` (CR 102.1 / 102.2 / 102.3 / 104.5 / 800.4). -/
theorem fateseal_mem_livingOpponents_iff (g : Game) (p : PlayerId) (pl : Player) :
    pl ∈ g.livingOpponents p ↔
      pl ∈ g.players ∧ !pl.lost = true ∧ !pl.leftTheGame = true ∧
      pl.id ≠ p ∧ g.areTeammates p pl.id = false := by
  unfold livingOpponents livingPlayers
  simp only [Array.mem_filter, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hmem, hnl, hng⟩, hne, hnt⟩
    exact ⟨hmem, by simp [hnl], by simp [hng], hne, hnt⟩
  · rintro ⟨hmem, hnl, hng, hne, hnt⟩
    exact ⟨⟨hmem, by simpa using hnl, by simpa using hng⟩, hne, hnt⟩

/-- CR 102.2: A player is never their own opponent. -/
theorem self_not_mem_livingOpponents (g : Game) (p : PlayerId) (pl : Player) (hid : pl.id = p) :
    pl ∉ g.livingOpponents p := by
  intro hmem
  exact ((fateseal_mem_livingOpponents_iff g p pl).mp hmem).2.2.2.1 hid

/-- CR 102.3: A Two-Headed Giant teammate is never an opponent. -/
theorem teammate_not_mem_livingOpponents (g : Game) (p : PlayerId) (pl : Player)
    (ht : g.areTeammates p pl.id = true) :
    pl ∉ g.livingOpponents p := by
  intro hmem
  have hnt := ((fateseal_mem_livingOpponents_iff g p pl).mp hmem).2.2.2.2
  rw [ht] at hnt
  cases hnt

/-- CR 102.1 / 104.5 / 800.4: A player who has lost or left the game is excluded from `livingOpponents`. -/
theorem departed_not_mem_livingOpponents (g : Game) (p : PlayerId) (pl : Player)
    (hdead : pl.lost = true ∨ pl.leftTheGame = true) :
    pl ∉ g.livingOpponents p := by
  intro hmem
  have ⟨_, hnl, hng, _, _⟩ := (fateseal_mem_livingOpponents_iff g p pl).mp hmem
  rcases hdead with hl | hg
  · rw [hl] at hnl; cases hnl
  · rw [hg] at hng; cases hng

/-! ### 3. CR 701.29a Top-`N` Looked-At Cards (`Game.scryLookedIds`) -/

theorem scryLookedIds_zero (g : Game) (opp : PlayerId) :
    g.scryLookedIds opp 0 = #[] := by
  unfold scryLookedIds
  simp

theorem scryLookedIds_eq_extract (g : Game) (opp : PlayerId) (n : Nat) (oppPl : Player)
    (hpl : g.findPlayer? opp = some oppPl) :
    g.scryLookedIds opp n =
      oppPl.library.extract (oppPl.library.size - min n oppPl.library.size) oppPl.library.size := by
  unfold scryLookedIds
  simp [hpl]

theorem scryLookedIds_size (g : Game) (opp : PlayerId) (n : Nat) (oppPl : Player)
    (hpl : g.findPlayer? opp = some oppPl) :
    (g.scryLookedIds opp n).size = min n oppPl.library.size := by
  rw [scryLookedIds_eq_extract g opp n oppPl hpl, Array.size_extract]
  omega

/-- CR 701.29a: When `n > 0` and `opp`'s library is non-empty, the last element of
`g.scryLookedIds opp n` is the top card of `opp`'s library. -/
theorem scryLookedIds_top_last (g : Game) (opp : PlayerId) (n : Nat) (oppPl : Player)
    (hpl : g.findPlayer? opp = some oppPl) (hn : 0 < n) (hlib : 0 < oppPl.library.size) :
    let looked := g.scryLookedIds opp n
    have hpos : 0 < looked.size := by
      change 0 < (g.scryLookedIds opp n).size
      rw [scryLookedIds_size g opp n oppPl hpl]
      omega
    looked[looked.size - 1] = oppPl.library[oppPl.library.size - 1] := by
  intro looked hpos
  have heq : looked = oppPl.library.extract (oppPl.library.size - min n oppPl.library.size) oppPl.library.size :=
    scryLookedIds_eq_extract g opp n oppPl hpl
  simp only [heq, Array.getElem_extract]
  congr 1
  simp only [Array.size_extract]
  omega

/-! ### 4. CR 701.29a `beginFatesealWithOpponent` & `beginFateseal` Contracts -/

private theorem withContinuationFrame_id_of_nonempty (g : Game) (f : Game → Game)
    (hne : g.continuations.isEmpty = false) :
    g.withContinuationFrame f = f g := by
  unfold withContinuationFrame
  simp [hne]

private theorem logMsg_state (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending ∧
    (g.logMsg msg).players = g.players ∧
    (g.logMsg msg).objects = g.objects := by
  have heq : g.logMsg msg =
      { g.pushEvent (GameEvent.engine g.turnNumber (.logMsg msg)) with log := g.log.push msg } := by
    unfold logMsg change applyEngineEvent applyChange; rfl
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

private theorem change_pending_state (g : Game) (pend : Pending) :
    (g.change (.pending pend)).pending = pend ∧
    (g.change (.pending pend)).players = g.players ∧
    (g.change (.pending pend)).objects = g.objects := by
  have heq : g.change (.pending pend) =
      { g.pushEvent (GameEvent.engine g.turnNumber (.pending pend)) with pending := pend } := by
    unfold change applyEngineEvent applyChange; rfl
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

private theorem change_surveilReturnMvAtMost_state (g : Game) (v : Option Nat) :
    (g.change (.surveilReturnMvAtMost v)).pending = g.pending ∧
    (g.change (.surveilReturnMvAtMost v)).players = g.players ∧
    (g.change (.surveilReturnMvAtMost v)).objects = g.objects := by
  have heq : g.change (.surveilReturnMvAtMost v) =
      (g.pushEvent (GameEvent.engine g.turnNumber (.surveilReturnMvAtMost v))).modifyTopFrame
        (applyContinuationChange · (.surveilReturnMvAtMost v)) := by
    unfold change applyEngineEvent applyChange applyEngineChange applyTaskOrBatchChange applyBatchOrContChange
    rfl
  rw [heq]
  unfold modifyTopFrame
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem beginFatesealWithOpponent_not_stillInGame_actor (g : Game) (p opp : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) (hp : g.stillInGame p = false) :
    g.beginFatesealWithOpponent p opp n = g := by
  unfold beginFatesealWithOpponent
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  simp [hp]

theorem beginFatesealWithOpponent_not_stillInGame_opp (g : Game) (p opp : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) (hopp : g.stillInGame opp = false) :
    g.beginFatesealWithOpponent p opp n = g := by
  unfold beginFatesealWithOpponent
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  simp [hopp]

theorem beginFatesealWithOpponent_self (g : Game) (p : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) :
    g.beginFatesealWithOpponent p p n = g := by
  unfold beginFatesealWithOpponent
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  simp

theorem beginFatesealWithOpponent_teammate (g : Game) (p opp : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) (ht : g.areTeammates p opp = true) :
    g.beginFatesealWithOpponent p opp n = g := by
  unfold beginFatesealWithOpponent
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  simp [ht]

/-- CR 701.29a: Fatesealing `0` cards performs no prompt and mutates no library or
object (it only appends an informational log message). -/
theorem beginFatesealWithOpponent_zero_state (g : Game) (p opp : PlayerId)
    (hcont : g.continuations.isEmpty = false) :
    let g' := g.beginFatesealWithOpponent p opp 0
    g'.pending = g.pending ∧ g'.players = g.players ∧ g'.objects = g.objects := by
  unfold beginFatesealWithOpponent
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  by_cases hguard : (!g.stillInGame p || !g.stillInGame opp || opp == p || g.areTeammates p opp) = true
  · simp [hguard]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact logMsg_state g _

/-- CR 701.29a: Fatesealing `n > 0` on a chosen opponent with an empty library
does not open a `Pending.fateseal` prompt; it directly records
`GameEvent.fatesealed` with `lookedAt = 0` and `asked = n` (whose reducer is an
exact no-op on libraries and objects, see `applyPlayerEvent_fatesealed_empty_noop`). -/
theorem beginFatesealWithOpponent_empty_library (g : Game) (p opp : PlayerId) (n : Nat)
    (oppPl : Player)
    (hcont : g.continuations.isEmpty = false)
    (hp : g.stillInGame p = true) (hopp : g.stillInGame opp = true)
    (hne : opp ≠ p) (hnt : g.areTeammates p opp = false) (hn : n ≠ 0)
    (hpl : g.findPlayer? opp = some oppPl) (hempty : oppPl.library.size = 0) :
    let g1 := g.record (GameEvent.fatesealed g.turnNumber p opp 0 n
      (cause := some (g.resolvingOrRuleCause p)))
    g.beginFatesealWithOpponent p opp n =
      g1.logMsg s!"{g1.playerName p} fateseals {n} ({oppPl.name}'s library, no cards to look at)" := by
  unfold beginFatesealWithOpponent
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  have hneq : (opp == p) = false := beq_false_of_ne hne
  simp [hp, hopp, hneq, hnt, hn, hpl, hempty]

/-- CR 701.29a: Fatesealing `n > 0` on a chosen opponent with a non-empty library
opens `Pending.fateseal p opp (min n oppPl.library.size) n` without mutating any
library or object. -/
theorem beginFatesealWithOpponent_nonempty_library (g : Game) (p opp : PlayerId) (n : Nat)
    (oppPl : Player)
    (hcont : g.continuations.isEmpty = false)
    (hp : g.stillInGame p = true) (hopp : g.stillInGame opp = true)
    (hne : opp ≠ p) (hnt : g.areTeammates p opp = false) (hn : n ≠ 0)
    (hpl : g.findPlayer? opp = some oppPl) (hlib : 0 < oppPl.library.size) :
    let g' := g.beginFatesealWithOpponent p opp n
    g'.pending = .fateseal p opp (min n oppPl.library.size) n ∧
    g'.players = g.players ∧ g'.objects = g.objects := by
  unfold beginFatesealWithOpponent
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  have hneq : (opp == p) = false := beq_false_of_ne hne
  have hmin_ne : min n oppPl.library.size ≠ 0 := by omega
  simp only [hp, hopp, hneq, hnt, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    beq_iff_eq, hn, hpl, hmin_ne, Game.changes, List.foldl_toArray', List.foldl_cons, List.foldl_nil]
  have ⟨h1p, h1pl, h1o⟩ := change_pending_state g (.fateseal p opp (min n oppPl.library.size) n)
  have ⟨h2p, h2pl, h2o⟩ := change_surveilReturnMvAtMost_state (g.change (.pending (.fateseal p opp (min n oppPl.library.size) n))) none
  have ⟨h3p, h3pl, h3o⟩ := logMsg_state
    ((g.change (.pending (.fateseal p opp (min n oppPl.library.size) n))).change (.surveilReturnMvAtMost none))
    s!"{g.playerName p} fateseals {n} ({oppPl.name}'s library)"
  exact ⟨by rw [h3p, h2p, h1p], by rw [h3pl, h2pl, h1pl], by rw [h3o, h2o, h1o]⟩

theorem beginFateseal_not_stillInGame (g : Game) (p : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) (hp : g.stillInGame p = false) :
    g.beginFateseal p n = g := by
  unfold beginFateseal
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  simp [hp]

theorem beginFateseal_zero_state (g : Game) (p : PlayerId)
    (hcont : g.continuations.isEmpty = false) :
    let g' := g.beginFateseal p 0
    g'.pending = g.pending ∧ g'.players = g.players ∧ g'.objects = g.objects := by
  unfold beginFateseal
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  cases hp : g.stillInGame p
  · simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    exact logMsg_state g _

theorem beginFateseal_no_opponents_state (g : Game) (p : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) (hp : g.stillInGame p = true) (hn : n ≠ 0)
    (hno : (g.livingOpponents p).size = 0) :
    let g' := g.beginFateseal p n
    g'.pending = g.pending ∧ g'.players = g.players ∧ g'.objects = g.objects := by
  unfold beginFateseal
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hn, Array.size_map, hno]
  exact logMsg_state g _

/-- CR 701.29a: With exactly one living opponent, `beginFateseal` selects that
opponent directly without an extra opponent-choice prompt. -/
theorem beginFateseal_single_opponent (g : Game) (p opp : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) (hp : g.stillInGame p = true) (hn : n ≠ 0)
    (hone : (g.livingOpponents p).map (·.id) = #[opp]) :
    g.beginFateseal p n = g.beginFatesealWithOpponent p opp n := by
  unfold beginFateseal
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  simp [hp, hn, hone]

/-- CR 701.29a / 115.10a: With two or more living opponents, `beginFateseal` prompts
`p` to choose an opponent on resolution via `OptionChoiceKind.fatesealOpponent`
(non-targeting, bypassing Hexproof/Shroud/Protection). -/
theorem beginFateseal_multi_opponents (g : Game) (p : PlayerId) (n : Nat)
    (hcont : g.continuations.isEmpty = false) (hp : g.stillInGame p = true) (hn : n ≠ 0)
    (hmulti : 2 ≤ (g.livingOpponents p).size) :
    let g' := g.beginFateseal p n
    g'.pending = .resolutionChoice p (.chooseOption (.fatesealOpponent p ((g.livingOpponents p).map (·.id)) n)) ∧
    g'.players = g.players ∧ g'.objects = g.objects := by
  unfold beginFateseal
  rw [withContinuationFrame_id_of_nonempty _ _ hcont]
  have hsz : 2 ≤ ((g.livingOpponents p).map (·.id)).size := by simpa using hmulti
  simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, hn]
  split
  · omega
  · omega
  · have ⟨h1p, h1pl, h1o⟩ := change_pending_state g
      (.resolutionChoice p (.chooseOption (.fatesealOpponent p ((g.livingOpponents p).map (·.id)) n)))
    have ⟨h2p, h2pl, h2o⟩ := logMsg_state
      (g.change (.pending (.resolutionChoice p (.chooseOption (.fatesealOpponent p ((g.livingOpponents p).map (·.id)) n)))))
      s!"{g.playerName p} chooses an opponent to fateseal {n}"
    exact ⟨by rw [h2p, h1p], by rw [h2pl, h1pl], by rw [h2o, h1o]⟩

/-! ### 5. CR 701.29a `checkLookedPiles` & `finishFateseal` Validation Contracts -/

/-- CR 701.29a exact pile-validation biconditional: `checkLookedPiles` succeeds for
fateseal iff the actor matches the pending fatesealing player and `top ++ bottom` is
a duplicate-free permutation of the top `count` cards of `opp`'s library. -/
theorem checkLookedPiles_fateseal_ok_iff (g : Game) (p q opp : PlayerId) (count : Nat)
    (top bottom : Array ObjectId) :
    g.checkLookedPiles p q count top bottom "fateseal" "CR 701.29" opp = .ok () ↔
      p = q ∧ (top ++ bottom).toList.Nodup ∧
      (top ++ bottom).toList.Perm (g.scryLookedIds opp count).toList :=
  checkLookedPiles_ok_iff_for g p q opp count top bottom "fateseal" "CR 701.29"

theorem finishFateseal_err_of_pending_none (g : Game) (p : PlayerId) (top bottom : Array ObjectId)
    (h : g.pending = .none) :
    (g.finishFateseal p top bottom).isOk = false := by
  unfold finishFateseal
  simp [h, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

theorem finishFateseal_err_of_pending_scry (g : Game) (p q : PlayerId) (c a : Nat)
    (top bottom : Array ObjectId) (h : g.pending = .scry q c a) :
    (g.finishFateseal p top bottom).isOk = false := by
  unfold finishFateseal
  simp [h, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

theorem finishFateseal_err_of_pending_surveil (g : Game) (p q : PlayerId) (c a : Nat)
    (top bottom : Array ObjectId) (h : g.pending = .surveil q c a) :
    (g.finishFateseal p top bottom).isOk = false := by
  unfold finishFateseal
  simp [h, throw, throwThe, MonadExceptOf.throw, Except.isOk, Except.toBool]

theorem finishFateseal_err_of_wrong_player (g : Game) (p q opp : PlayerId) (c a : Nat)
    (top bottom : Array ObjectId) (h : g.pending = .fateseal q opp c a) (hne : p ≠ q) :
    (g.finishFateseal p top bottom).isOk = false := by
  unfold finishFateseal
  simp only [h]
  have hbne : (p != q) = true := bne_iff_ne.mpr hne
  simp [checkLookedPiles, hbne, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    Except.isOk, Except.toBool]

theorem finishFateseal_err_of_not_perm (g : Game) (p opp : PlayerId) (c a : Nat)
    (top bottom : Array ObjectId) (h : g.pending = .fateseal p opp c a)
    (hnp : ¬((top ++ bottom).toList.Nodup ∧
      (top ++ bottom).toList.Perm (g.scryLookedIds opp c).toList)) :
    (g.finishFateseal p top bottom).isOk = false := by
  unfold finishFateseal
  simp only [h]
  have hchk : g.checkLookedPiles p p c top bottom "fateseal" "CR 701.29" opp ≠ .ok () := by
    intro hok
    exact hnp ((checkLookedPiles_fateseal_ok_iff g p p opp c top bottom).mp hok).2
  cases hres : g.checkLookedPiles p p c top bottom "fateseal" "CR 701.29" opp with
  | ok u => cases u; exact absurd hres hchk
  | error e => simp [bind, Except.bind, Except.isOk, Except.toBool]

/-! ### 6. CR 701.29a `PlayerEvent.fatesealed` Library-Reordering Reducer Contracts -/

theorem applyPlayerEvent_fatesealed_players_size (g : Game) (p opp : PlayerId)
    (top bottom : Array ObjectId) (l a : Nat) :
    (g.applyPlayerEvent (.fatesealed p opp top bottom l a)).players.size = g.players.size := by
  dsimp only [applyPlayerEvent, applyPlayerLibraryEvent]
  split
  · split <;> simp
  · rfl

/-- Exact library update for `PlayerEvent.fatesealed` on `opp` (CR 701.29a). -/
theorem applyPlayerEvent_fatesealed_eq (g : Game) (p opp : PlayerId)
    (top bottom : Array ObjectId) (l a : Nat)
    (hopp : opp.idx < g.players.size)
    (hne : (top.isEmpty && bottom.isEmpty) = false) :
    let g' := g.applyPlayerEvent (.fatesealed p opp top bottom l a)
    let pl := g.players[opp.idx]'hopp
    let lower := pl.library.filter (fun id => !top.contains id && !bottom.contains id)
    (g'.players[opp.idx]'(by
      rw [applyPlayerEvent_fatesealed_players_size]; exact hopp)).library =
      bottom ++ lower ++ top := by
  dsimp only [applyPlayerEvent, applyPlayerLibraryEvent]
  simp only [hopp, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte, Array.getElem_set_self]

/-- CR 701.29a: Fatesealing `opp`'s library never modifies any other player's seat or
library (including the fatesealing player `p`). -/
theorem applyPlayerEvent_fatesealed_other_player_unchanged (g : Game) (p opp : PlayerId)
    (top bottom : Array ObjectId) (l a : Nat) (i : Nat)
    (hi : i < g.players.size) (hne : i ≠ opp.idx) :
    let g' := g.applyPlayerEvent (.fatesealed p opp top bottom l a)
    g'.players[i]'(by rw [applyPlayerEvent_fatesealed_players_size]; exact hi) = g.players[i]'hi := by
  dsimp only [applyPlayerEvent, applyPlayerLibraryEvent]
  by_cases hopp : opp.idx < g.players.size
  · simp only [hopp, ↓reduceDIte]
    split
    · rfl
    · simp [Array.getElem_set_ne hopp hi (Ne.symm hne)]
  · simp [hopp]

/-- CR 701.29a / 400.7: Fateseal reorders cards within `opp`'s library without moving
any object across zones or changing any `GameObject` in `g.objects`. -/
theorem applyPlayerEvent_fatesealed_objects_unchanged (g : Game) (p opp : PlayerId)
    (top bottom : Array ObjectId) (l a : Nat) :
    (g.applyPlayerEvent (.fatesealed p opp top bottom l a)).objects = g.objects := by
  dsimp only [applyPlayerEvent, applyPlayerLibraryEvent]
  split
  · split <;> rfl
  · rfl

theorem applyPlayerEvent_fatesealed_empty_noop (g : Game) (p opp : PlayerId) (l a : Nat) :
    g.applyPlayerEvent (.fatesealed p opp #[] #[] l a) = g := by
  dsimp only [applyPlayerEvent, applyPlayerLibraryEvent]
  split <;> simp

private theorem list_filter_not_mem_perm {α : Type} [BEq α] [LawfulBEq α]
    {lib : List α} (hnd : lib.Nodup) (k : Nat) (_hk : k ≤ lib.length)
    {top bottom : List α} (hperm : (top ++ bottom).Perm (lib.drop (lib.length - k))) :
    lib.filter (fun id => !top.contains id && !bottom.contains id) =
      lib.take (lib.length - k) := by
  have hsplit : lib = lib.take (lib.length - k) ++ lib.drop (lib.length - k) :=
    (List.take_append_drop (lib.length - k) lib).symm
  have hnd_split : (lib.take (lib.length - k) ++ lib.drop (lib.length - k)).Nodup := by
    rwa [← hsplit]
  have hdisj := (List.nodup_append.mp hnd_split).2.2
  have hpred_iff : ∀ x, (!top.contains x && !bottom.contains x) = true ↔
      x ∉ lib.drop (lib.length - k) := by
    intro x
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      List.contains_iff_mem]
    constructor
    · rintro ⟨ht, hb⟩ hx
      have htb : x ∈ top ++ bottom := hperm.symm.subset hx
      rcases List.mem_append.mp htb with h1 | h2
      · exact ht h1
      · exact hb h2
    · intro hndrop
      constructor
      · intro ht
        exact hndrop (hperm.subset (List.mem_append_left bottom ht))
      · intro hb
        exact hndrop (hperm.subset (List.mem_append_right top hb))
  have htake : (lib.take (lib.length - k)).filter (fun id => !top.contains id && !bottom.contains id) =
      lib.take (lib.length - k) := by
    rw [List.filter_eq_self]
    intro x hx
    exact (hpred_iff x).mpr (fun hd => hdisj x hx x hd rfl)
  have hdrop : (lib.drop (lib.length - k)).filter (fun id => !top.contains id && !bottom.contains id) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx htrue
    exact (hpred_iff x).mp htrue hx
  calc
    lib.filter (fun id => !top.contains id && !bottom.contains id)
      = (lib.take (lib.length - k) ++ lib.drop (lib.length - k)).filter
          (fun id => !top.contains id && !bottom.contains id) := congrArg _ hsplit
    _ = (lib.take (lib.length - k)).filter (fun id => !top.contains id && !bottom.contains id) ++
          (lib.drop (lib.length - k)).filter (fun id => !top.contains id && !bottom.contains id) :=
          List.filter_append ..
    _ = lib.take (lib.length - k) := by rw [htake, hdrop, List.append_nil]

private theorem array_extract_prefix_toList {α : Type} (xs : Array α) (m : Nat) :
    (xs.extract 0 m).toList = xs.toList.take m := by
  simp [Array.toList_extract]

private theorem array_extract_suffix_toList {α : Type} (xs : Array α) (m : Nat) :
    (xs.extract m xs.size).toList = xs.toList.drop m := by
  simp [Array.toList_extract, List.extract, List.take_of_length_le]

/-- CR 701.29a exact untouched-prefix preservation: when `opp`'s library has distinct
card IDs and `top ++ bottom` is a permutation of `g.scryLookedIds opp count`, the
filtered `lower` portion equals the exact untouched prefix of `opp`'s library in its
original order (no shuffling of unexamined cards). -/
theorem applyPlayerEvent_fatesealed_lower_eq_prefix (g : Game) (opp : PlayerId) (count : Nat)
    (top bottom : Array ObjectId) (oppPl : Player)
    (hpl : g.findPlayer? opp = some oppPl)
    (hnd : oppPl.library.toList.Nodup)
    (hperm : (top ++ bottom).toList.Perm (g.scryLookedIds opp count).toList) :
    oppPl.library.filter (fun id => !top.contains id && !bottom.contains id) =
      oppPl.library.extract 0 (oppPl.library.size - min count oppPl.library.size) := by
  apply Array.toList_inj.mp
  rw [Array.toList_filter, array_extract_prefix_toList]
  have hscry : (g.scryLookedIds opp count).toList =
      oppPl.library.toList.drop (oppPl.library.toList.length - min count oppPl.library.toList.length) := by
    rw [scryLookedIds_eq_extract g opp count oppPl hpl, array_extract_suffix_toList]
    simp
  have hpermL : (top.toList ++ bottom.toList).Perm
      (oppPl.library.toList.drop (oppPl.library.toList.length - min count oppPl.library.toList.length)) := by
    rw [← Array.toList_append, ← hscry]
    exact hperm
  have hfn : (fun id => !top.contains id && !bottom.contains id) =
      (fun id => !top.toList.contains id && !bottom.toList.contains id) := by
    funext id
    have ht : top.contains id = top.toList.contains id := by
      cases h1 : top.contains id <;> cases h2 : top.toList.contains id
      · rfl
      · exfalso
        have hm : id ∈ top := Array.mem_toList_iff.mp (List.contains_iff_mem.mp h2)
        have hc : top.contains id = true := Array.contains_iff_mem.mpr hm
        rw [h1] at hc; cases hc
      · exfalso
        have hm : id ∈ top.toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1)
        have hc : top.toList.contains id = true := List.contains_iff_mem.mpr hm
        rw [h2] at hc; cases hc
      · rfl
    have hb : bottom.contains id = bottom.toList.contains id := by
      cases h1 : bottom.contains id <;> cases h2 : bottom.toList.contains id
      · rfl
      · exfalso
        have hm : id ∈ bottom := Array.mem_toList_iff.mp (List.contains_iff_mem.mp h2)
        have hc : bottom.contains id = true := Array.contains_iff_mem.mpr hm
        rw [h1] at hc; cases hc
      · exfalso
        have hm : id ∈ bottom.toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp h1)
        have hc : bottom.toList.contains id = true := List.contains_iff_mem.mpr hm
        rw [h2] at hc; cases hc
      · rfl
    rw [ht, hb]
  rw [hfn]
  simpa using list_filter_not_mem_perm hnd (min count oppPl.library.toList.length)
    (Nat.min_le_right count oppPl.library.toList.length) hpermL

private theorem findPlayer?_eq_some_of_lt (g : Game) (opp : PlayerId)
    (hopp : opp.idx < g.players.size) :
    g.findPlayer? opp = some (g.players[opp.idx]'hopp) := by
  unfold findPlayer? Game.HasPlayer Game.playerOf
  simp [hopp]

/-- CR 701.29a exact post-fateseal library order: `opp`'s new library is exactly
`bottom ++ untouched_prefix ++ top`, with `bottom[0]` on the very bottom and
`top[top.size - 1]` on the very top. -/
theorem applyPlayerEvent_fatesealed_library_exact (g : Game) (p opp : PlayerId) (count : Nat)
    (top bottom : Array ObjectId) (l a : Nat)
    (hopp : opp.idx < g.players.size)
    (hnd : (g.players[opp.idx]'hopp).library.toList.Nodup)
    (hperm : (top ++ bottom).toList.Perm (g.scryLookedIds opp count).toList) :
    let g' := g.applyPlayerEvent (.fatesealed p opp top bottom l a)
    let lib := (g.players[opp.idx]'hopp).library
    (g'.players[opp.idx]'(by rw [applyPlayerEvent_fatesealed_players_size]; exact hopp)).library =
      bottom ++ lib.extract 0 (lib.size - min count lib.size) ++ top := by
  dsimp only
  have hpl := findPlayer?_eq_some_of_lt g opp hopp
  by_cases hemp : (top.isEmpty && bottom.isEmpty) = true
  · simp only [Bool.and_eq_true, Array.isEmpty_iff_size_eq_zero] at hemp
    have htop0 : top = #[] := Array.eq_empty_of_size_eq_zero hemp.1
    have hbot0 : bottom = #[] := Array.eq_empty_of_size_eq_zero hemp.2
    subst htop0; subst hbot0
    have hmin0 : min count (g.players[opp.idx]'hopp).library.size = 0 := by
      have hlen := hperm.length_eq
      rw [scryLookedIds_eq_extract g opp count _ hpl] at hlen
      simp only [Array.append_empty, Array.toList_empty, List.length_nil,
        Array.length_toList, Array.size_extract] at hlen
      omega
    have hnoop := applyPlayerEvent_fatesealed_empty_noop g p opp l a
    simp [hnoop, hmin0]
  · have hne : (top.isEmpty && bottom.isEmpty) = false := Bool.eq_false_iff.mpr hemp
    have hlib := applyPlayerEvent_fatesealed_eq g p opp top bottom l a hopp hne
    rw [hlib, applyPlayerEvent_fatesealed_lower_eq_prefix g opp count top bottom _ hpl hnd hperm]

/-- CR 701.29a card conservation: fatesealing `opp`'s library produces an exact
permutation of `opp`'s original library with identical size (zero cards lost,
duplicated, or created). -/
theorem applyPlayerEvent_fatesealed_library_perm (g : Game) (p opp : PlayerId) (count : Nat)
    (top bottom : Array ObjectId) (l a : Nat)
    (hopp : opp.idx < g.players.size)
    (hnd : (g.players[opp.idx]'hopp).library.toList.Nodup)
    (hperm : (top ++ bottom).toList.Perm (g.scryLookedIds opp count).toList) :
    let g' := g.applyPlayerEvent (.fatesealed p opp top bottom l a)
    let lib := (g.players[opp.idx]'hopp).library
    let hopp' : opp.idx < g'.players.size := by
      rw [applyPlayerEvent_fatesealed_players_size]; exact hopp
    (g'.players[opp.idx]'hopp').library.toList.Perm lib.toList ∧
    (g'.players[opp.idx]'hopp').library.size = lib.size := by
  dsimp only
  have hpl := findPlayer?_eq_some_of_lt g opp hopp
  have hexact := applyPlayerEvent_fatesealed_library_exact g p opp count top bottom l a hopp hnd hperm
  have hscry : (g.scryLookedIds opp count).toList =
      (g.players[opp.idx]'hopp).library.toList.drop
        ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) := by
    rw [scryLookedIds_eq_extract g opp count _ hpl, array_extract_suffix_toList]
  have hpermLib : (g.applyPlayerEvent (.fatesealed p opp top bottom l a) |>.players[opp.idx]'(by
      rw [applyPlayerEvent_fatesealed_players_size]; exact hopp)).library.toList.Perm
      (g.players[opp.idx]'hopp).library.toList := by
    rw [hexact, Array.toList_append, Array.toList_append, array_extract_prefix_toList]
    have hrot : (bottom.toList ++ (g.players[opp.idx]'hopp).library.toList.take
          ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++
          top.toList).Perm
        ((g.players[opp.idx]'hopp).library.toList.take
          ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++
          (top.toList ++ bottom.toList)) := by
      have h1 : (bottom.toList ++
          ((g.players[opp.idx]'hopp).library.toList.take
            ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++
            top.toList)).Perm
          (((g.players[opp.idx]'hopp).library.toList.take
            ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++
            top.toList) ++ bottom.toList) := List.perm_append_comm
      simpa [List.append_assoc] using h1
    have h2 : ((g.players[opp.idx]'hopp).library.toList.take
          ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++
          (top.toList ++ bottom.toList)).Perm
        ((g.players[opp.idx]'hopp).library.toList.take
          ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++
          (g.players[opp.idx]'hopp).library.toList.drop
            ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size)) := by
      apply List.Perm.append_left
      rw [← Array.toList_append, ← hscry]
      exact hperm
    have h3 := List.take_append_drop
      ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size)
      (g.players[opp.idx]'hopp).library.toList
    rw [h3] at h2
    exact hrot.trans h2
  refine ⟨hpermLib, ?_⟩
  have hlen := hpermLib.length_eq
  simpa using hlen

/-- CR 701.29a new top card: when `top` is non-empty, `top[top.size - 1]` becomes the
top card of `opp`'s library. -/
theorem applyPlayerEvent_fatesealed_new_top (g : Game) (p opp : PlayerId) (count : Nat)
    (top bottom : Array ObjectId) (l a : Nat)
    (hopp : opp.idx < g.players.size)
    (hnd : (g.players[opp.idx]'hopp).library.toList.Nodup)
    (hperm : (top ++ bottom).toList.Perm (g.scryLookedIds opp count).toList)
    (htop : 0 < top.size) :
    let g' := g.applyPlayerEvent (.fatesealed p opp top bottom l a)
    let hopp' : opp.idx < g'.players.size := by
      rw [applyPlayerEvent_fatesealed_players_size]; exact hopp
    let lib' := (g'.players[opp.idx]'hopp').library
    have hpos : 0 < lib'.size := by
      have hexact := applyPlayerEvent_fatesealed_library_exact g p opp count top bottom l a hopp hnd hperm
      change 0 < (g'.players[opp.idx]'hopp').library.size
      rw [hexact]
      simp only [Array.size_append]
      omega
    lib'[lib'.size - 1] = top[top.size - 1] := by
  intro g' hopp' lib' hpos
  have hexact : lib' = bottom ++ (g.players[opp.idx]'hopp).library.extract 0
      ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++ top :=
    applyPlayerEvent_fatesealed_library_exact g p opp count top bottom l a hopp hnd hperm
  simp only [hexact, Array.size_append]
  rw [Array.getElem_append_right (by simp only [Array.size_append]; omega)]
  congr 1
  simp only [Array.size_append]
  omega

/-- CR 701.29a new bottom card: when `bottom` is non-empty, `bottom[0]` becomes the
very bottom card of `opp`'s library. -/
theorem applyPlayerEvent_fatesealed_new_bottom (g : Game) (p opp : PlayerId) (count : Nat)
    (top bottom : Array ObjectId) (l a : Nat)
    (hopp : opp.idx < g.players.size)
    (hnd : (g.players[opp.idx]'hopp).library.toList.Nodup)
    (hperm : (top ++ bottom).toList.Perm (g.scryLookedIds opp count).toList)
    (hbot : 0 < bottom.size) :
    let g' := g.applyPlayerEvent (.fatesealed p opp top bottom l a)
    let hopp' : opp.idx < g'.players.size := by
      rw [applyPlayerEvent_fatesealed_players_size]; exact hopp
    let lib' := (g'.players[opp.idx]'hopp').library
    have hpos : 0 < lib'.size := by
      have hexact := applyPlayerEvent_fatesealed_library_exact g p opp count top bottom l a hopp hnd hperm
      change 0 < (g'.players[opp.idx]'hopp').library.size
      rw [hexact]
      simp only [Array.size_append]
      omega
    lib'[0] = bottom[0] := by
  intro g' hopp' lib' hpos
  have hexact : lib' = bottom ++ (g.players[opp.idx]'hopp).library.extract 0
      ((g.players[opp.idx]'hopp).library.size - min count (g.players[opp.idx]'hopp).library.size) ++ top :=
    applyPlayerEvent_fatesealed_library_exact g p opp count top bottom l a hopp hnd hperm
  simp only [hexact]
  rw [Array.getElem_append_left (by simp only [Array.size_append]; omega)]
  rw [Array.getElem_append_left hbot]

/-! ### 7. CR 701.29a APNAP Multi-Player Loop & Scry/Surveil Separation -/

theorem execFatesealLoopStep_empty (g : Game) (n : Nat) :
    execFatesealLoopStep g #[] n = (g, #[]) := by
  simp [execFatesealLoopStep]

theorem execFatesealLoopStep_skips_departed (g : Game) (p : PlayerId) (n : Nat)
    (hdead : g.stillInGame p = false) :
    execFatesealLoopStep g #[p] n = (g, #[]) := by
  simp [execFatesealLoopStep, hdead, Id.run, Pure.pure, Bind.bind]

/-- CR 701.22a / 701.29a: A `PlayerEvent.fatesealed` event never satisfies `GameEvent.scried`
(fatesealing is a distinct keyword action from scrying). -/
theorem scried_ignores_fatesealed (turn : Nat) (p opp : PlayerId) (n asked : Nat)
    (top bottom : Array ObjectId) (q : PlayerId) :
    GameEvent.scried #[GameEvent.fatesealed turn p opp n asked (top := top) (bottom := bottom)] turn q = false := by
  simp [GameEvent.scried, GameEvent.anyTurnRange, GameEvent.fatesealed, GameEvent.turn,
    GameEvent.change, Id.run, Pure.pure, Bind.bind]

/-- CR 701.25a / 701.29a: A `PlayerEvent.fatesealed` event never satisfies `GameEvent.surveilled`. -/
theorem surveilled_ignores_fatesealed (turn : Nat) (p opp : PlayerId) (n asked : Nat)
    (top bottom : Array ObjectId) (q : PlayerId) :
    GameEvent.surveilled #[GameEvent.fatesealed turn p opp n asked (top := top) (bottom := bottom)] turn q = false := by
  simp [GameEvent.surveilled, GameEvent.anyTurnRange, GameEvent.fatesealed, GameEvent.turn,
    GameEvent.change, Id.run, Pure.pure, Bind.bind]

/-- `GameEvent.fatesealedThisTurn` matches a recorded `.fatesealed` event for `p`
iff `asked > 0`. -/
theorem fatesealedThisTurn_singleton (turn : Nat) (p opp : PlayerId) (n asked : Nat)
    (top bottom : Array ObjectId) :
    GameEvent.fatesealedThisTurn
        #[GameEvent.fatesealed turn p opp n asked (top := top) (bottom := bottom)] turn p =
      decide (asked > 0) := by
  simp only [GameEvent.fatesealedThisTurn, GameEvent.anyTurnRange, GameEvent.fatesealed,
    GameEvent.turn, GameEvent.change, Id.run, Pure.pure, Bind.bind]
  by_cases h : 0 < asked <;> simp [h, Pure.pure, Bind.bind]

theorem fatesealedThisTurn_zero_asked_false (turn : Nat) (p opp : PlayerId) (n : Nat) :
    GameEvent.fatesealedThisTurn #[GameEvent.fatesealed turn p opp n 0] turn p = false := by
  simpa using fatesealedThisTurn_singleton turn p opp n 0 #[] #[]

end Game
end Mtg.Engine
