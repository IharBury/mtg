import Mtg.Engine.Game.Start
import Mtg.Engine.Game.Mulligans
import Mtg.Engine.Game.Actions
import Mtg.Engine.Game.TriggerMatch.Replay
import Mtg.Engine.Proofs.RulesStartAlloc
import Mtg.Engine.Proofs.DemoAgent

/-!
# CR 100.1 Two-Player and Multiplayer Scope Formal Proofs (`Mtg.Engine.Proofs.RulesTwoPlayerMultiplayer`)

Non-precompiled Tier-B kernel-checked formal proof suite covering **CR 100.1**
(including **CR 100.1a** and **CR 100.1b**) from the 6 November 2026
Comprehensive Rules (`MagicCompRules 20261106.txt`):

> **100. General**
> **100.1.** These *Magic* rules apply to any *Magic* game with two or more
> players, including two-player games and multiplayer games.
> **100.1a.** A two-player game is a game that begins with only two players.
> **100.1b.** A multiplayer game is a game that begins with more than two
> players. (See section 8, "Multiplayer Rules.")

The suite is organized into six sections:

1. **Core Two-Player & Multiplayer Classification Algebra (`Timing.lean`,
   `State/Core.lean`, CR 100.1 / 100.1a–b)**:
   - `Game.isMultiplayer_eq_decide`, `Game.isMultiplayer_iff`,
     `Game.isMultiplayer_eq_true_iff_ge_three`,
     `Game.isMultiplayer_eq_false_iff`, `Game.isMultiplayer_empty`,
     `Game.isMultiplayer_of_two_players`, `Game.isMultiplayer_of_gt_two_players`,
     `Game.isMultiplayer_of_three_players`, `Game.isMultiplayer_of_four_players`,
     `Game.valid_game_two_player_or_multiplayer`,
     `Game.two_player_iff_not_multiplayer_of_ge_two`,
     `Game.two_player_multiplayer_exclusive`,
     `Game.isMultiplayer_congr_players_size`,
     `Game.livingPlayers_size_le_players_size`,
     `Game.isMultiplayer_of_livingPlayers_gt_two`.

2. **Minimum-Player Enforcement & Startup Classification (`Start.lean`,
   `ProposalResume.lean`, CR 100.1 / 100.1a–b)**:
   - `Start.startWithRng_lt_two_error`, `Start.startWithRng_zero_players_error`,
     `Start.startWithRng_one_player_error`, `Start.start_lt_two_error`,
     `Start.start_zero_players_error`, `Start.start_one_player_error`,
     `Start.startWithRng_ok_seats_ge_two`, `Start.start_ok_seats_ge_two`,
     `Start.startWithRng_ok_two_player_or_multiplayer_seats`,
     `Start.materializeSeat_preserves_isMultiplayer_of_ge_two`,
     `Start.materializeAllSeats_ok_isMultiplayer`,
     `Start.startWithRng_norandom_ok_scope` (covering **both**
     `cfg.startingPlayer = none` and `cfg.startingPlayer = some i` via total
     `Game.continueOpeningShufflesWith`),
     `Start.startWithRng_norandom_two_player`,
     `Start.startWithRng_norandom_multiplayer`,
     `Start.start_norandom_two_player`,
     `Start.start_norandom_multiplayer`.

3. **Persistence of Starting Player Count & Multiplayer Status Across All
   Events, Player Departures, Game End & Replay (`State/*Reducers.lean`,
   `Layers/ProposalCheckpoint.lean`, `Layers/ApplyChange.lean`,
   `TriggerMatch/Batch.lean`, `TriggerMatch/Replay.lean`,
   `ProposalReversal/ControlCleanup.lean`, CR 100.1a–b / 104.2a / 104.5 /
   800.4a)**:
   - Complete per-family `players.size` invariance across every `RulesEvent`
     (`applyZoneEvent_players_size`, `applyPermanentEvent_players_size`,
     `applyDamageEvent_players_size`, `applyLifeEvent_players_size`,
     `applyPlayerEvent_players_size`, `applyTurnEvent_players_size`,
     `applyCastEvent_players_size`, `applyTriggerQueueEvent_players_size`,
     `applyStackObjectEvent_players_size`, `applyCombatEvent_players_size`,
     `applyContinuousEffectEvent_players_size`,
     `applyDelayedTriggerEvent_players_size`, `applyRulesEvent_players_size`,
     `applyRulesEvent_isMultiplayer`),
   - Complete `EngineChange` characterization (`applyEngineChange_addPlayer_players_size`,
     `applyEngineChange_players_size_of_ne_addPlayer`,
     `applyEngineChange_isMultiplayer_of_ne_addPlayer`),
   - Unified `applyChange`, `change`, `changes`, `closeBatch`,
     `flushPendingPfeCheck`, and `record` preservation
     (`applyChange_rules_players_size`, `applyChange_rules_isMultiplayer`,
     `applyChange_players_size_of_ne_addPlayer`,
     `applyChange_isMultiplayer_of_ne_addPlayer`,
     `change_players_size_of_ne_addPlayer`,
     `change_isMultiplayer_of_ne_addPlayer`,
     `changes_players_size_of_no_addPlayer`,
     `changes_isMultiplayer_of_no_addPlayer`,
     `record_rules_players_size`, `record_rules_isMultiplayer`,
     `record_players_size_of_ne_addPlayer`,
     `record_isMultiplayer_of_ne_addPlayer`),
   - Player loss, departure, and game-end persistence
     (`applyChange_playerLost_preserves_isMultiplayer`,
     `applyChange_leftGame_preserves_isMultiplayer`,
     `record_leftGame_preserves_isMultiplayer`,
     `decideGameIfFinished_preserves_players_size`,
     `decideGameIfFinished_preserves_isMultiplayer`,
     `decideGameIfFinished_two_player_one_lost_wins`,
     `decideGameIfFinished_multiplayer_two_solo_living_continues`),
   - Deterministic replay characterization (`GameEvent.isAddPlayer`,
     `replayEventCore_players_size`, `replayEvent_players_size`,
     `replayEvents_players_size`, `replayEvents_from_empty_isMultiplayer`,
     `replayEvents_no_addPlayer_preserves_isMultiplayer`).

4. **Downstream Two-Player vs. Multiplayer Rules (`Mulligans.lean`,
   `Timing.lean`, `State/Core.lean`, CR 100.1a–b / 103.5c / 103.8a–c /
   800.6–800.7)**:
   - `Game.freeFirstMulligan_iff`,
     `Game.freeFirstMulligan_two_player_nonBrawl`,
     `Game.freeFirstMulligan_multiplayer`,
     `Game.freeFirstMulligan_two_player_brawl`,
     `Game.countedMulligans_first_two_player_nonBrawl`,
     `Game.countedMulligans_first_multiplayer`,
     `Game.countedMulligans_multiplayer_eq_pred`,
     `Game.skipsFirstDraw_two_player_solo_firstTurn`,
     `Game.skipsFirstDraw_two_player_solo_nonStarting`,
     `Game.skipsFirstDraw_multiplayer_solo_false`,
     `Game.livingOpponents_solo_size`,
     `Game.livingOpponents_two_player_solo_size`,
     `Game.livingOpponents_multiplayer_solo_ge_two`.

5. **Demo CLI Two-Player & Multiplayer Scope (`Mtg/Demo/Cli.lean`, CR 100.1 /
   100.1a–b)**:
   - `Mtg.Engine.Proofs.RulesTwoPlayerMultiplayer.defaultDemoPlayers_size`,
     `elspethJace_size`, `elspethJaceLiliana_size`,
     `playersFromFlags_empty_ok`, `playersFromFlags_mismatched_error`,
     `playersFromFlags_lt_two_error`, `playersFromFlags_one_player_error`,
     `playersFromFlags_ok_two_player_or_multiplayer`,
     `playersFromFlags_ok_nonempty_size`, `seatsFromPlayers_size`,
     `demoConfig_seats_size`, `demoConfig_default_two_player`,
     `demoConfig_elspethJaceLiliana_multiplayer`,
     `humanChoosesFirst_multiplayer_any_decider`,
     `humanChoosesFirst_two_player_iff`.

6. **Concrete End-to-End Non-Vacuity Witnesses (CR 100.1 / 100.1a–b)**:
   - `concrete_cr100_1_zero_players_rejected`,
     `concrete_cr100_1_one_player_rejected`,
     `concrete_cr100_1_cli_one_player_rejected`,
     `concrete_cr100_1a_two_player_start_none_witness`,
     `concrete_cr100_1a_two_player_start_some_witness`,
     `concrete_cr100_1b_three_player_start_none_witness`,
     `concrete_cr100_1b_three_player_start_some_witness`,
     `concrete_cr100_1b_four_player_2hg_start_witness`,
     `concrete_cr100_1b_three_player_departure_stays_multiplayer_witness`,
     `concrete_cr100_1a_two_player_departure_ends_game_witness`.
-/

namespace Mtg.Engine

private local instance instLawfulBEqPlayerIdTPM : LawfulBEq PlayerId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg PlayerId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

private local instance instLawfulBEqObjectIdTPM : LawfulBEq ObjectId where
  eq_of_beq {a b} h := by
    cases a; cases b
    rename_i i1 i2
    change (i1 == i2) = true at h
    exact congrArg ObjectId.mk (beq_iff_eq.mp h)
  rfl {a} := by
    cases a with
    | mk i => exact beq_self_eq_true i

/-! ## Section 1: Core Two-Player & Multiplayer Classification Algebra (CR 100.1 / 100.1a–b) -/

namespace Game

theorem isMultiplayer_eq_decide (g : Game) :
    g.isMultiplayer = decide (g.players.size > 2) := rfl

theorem isMultiplayer_iff (g : Game) :
    g.isMultiplayer = true ↔ g.players.size > 2 := by
  simp [Game.isMultiplayer]

theorem isMultiplayer_eq_true_iff_ge_three (g : Game) :
    g.isMultiplayer = true ↔ 3 ≤ g.players.size := by
  rw [isMultiplayer_iff]
  omega

theorem isMultiplayer_eq_false_iff (g : Game) :
    g.isMultiplayer = false ↔ g.players.size ≤ 2 := by
  simp [Game.isMultiplayer]

theorem isMultiplayer_empty : ({} : Game).isMultiplayer = false := rfl

theorem isMultiplayer_of_two_players (g : Game) (h : g.players.size = 2) :
    g.isMultiplayer = false := by
  rw [isMultiplayer_eq_false_iff]; omega

theorem isMultiplayer_of_gt_two_players (g : Game) (h : g.players.size > 2) :
    g.isMultiplayer = true :=
  (isMultiplayer_iff g).mpr h

theorem isMultiplayer_of_three_players (g : Game) (h : g.players.size = 3) :
    g.isMultiplayer = true :=
  isMultiplayer_of_gt_two_players g (by omega)

theorem isMultiplayer_of_four_players (g : Game) (h : g.players.size = 4) :
    g.isMultiplayer = true :=
  isMultiplayer_of_gt_two_players g (by omega)

/-- CR 100.1 / 100.1a–b: Every valid game (`≥ 2` players) is either a
two-player game (`players.size = 2`, `isMultiplayer = false`) or a
multiplayer game (`players.size ≥ 3`, `isMultiplayer = true`). -/
theorem valid_game_two_player_or_multiplayer (g : Game) (hge : 2 ≤ g.players.size) :
    (g.players.size = 2 ∧ g.isMultiplayer = false) ∨
    (3 ≤ g.players.size ∧ g.isMultiplayer = true) := by
  by_cases h2 : g.players.size = 2
  · exact Or.inl ⟨h2, isMultiplayer_of_two_players g h2⟩
  · have h3 : 3 ≤ g.players.size := by omega
    exact Or.inr ⟨h3, (isMultiplayer_eq_true_iff_ge_three g).mpr h3⟩

/-- CR 100.1a–b: Among games with at least two players, a game is a two-player
game if and only if it is not a multiplayer game. -/
theorem two_player_iff_not_multiplayer_of_ge_two (g : Game) (hge : 2 ≤ g.players.size) :
    g.players.size = 2 ↔ g.isMultiplayer = false := by
  rw [isMultiplayer_eq_false_iff]
  omega

/-- CR 100.1a–b: Two-player and multiplayer classifications are mutually exclusive. -/
theorem two_player_multiplayer_exclusive (g : Game) :
    ¬(g.players.size = 2 ∧ g.isMultiplayer = true) := by
  rintro ⟨h2, hm⟩
  rw [isMultiplayer_iff] at hm
  omega

theorem isMultiplayer_congr_players_size {g1 g2 : Game}
    (h : g1.players.size = g2.players.size) :
    g1.isMultiplayer = g2.isMultiplayer := by
  simp only [Game.isMultiplayer, h]

theorem livingPlayers_size_le_players_size (g : Game) :
    g.livingPlayers.size ≤ g.players.size := by
  unfold livingPlayers
  exact Array.size_filter_le

theorem isMultiplayer_of_livingPlayers_gt_two (g : Game)
    (h : g.livingPlayers.size > 2) :
    g.isMultiplayer = true :=
  isMultiplayer_of_gt_two_players g (Nat.lt_of_lt_of_le h (livingPlayers_size_le_players_size g))

end Game

/-! ## Section 3A: Foundational `players.size` & `isMultiplayer` Invariance Across Reducers -/

private theorem array_filter_eq_self_of_forall {α : Type} (xs : Array α) (p : α → Bool)
    (h : ∀ x ∈ xs, p x = true) : xs.filter p = xs := by
  apply Array.ext'
  rw [Array.toList_filter]
  have hL : ∀ x ∈ xs.toList, p x = true := fun x hx => h x (Array.mem_toList_iff.mp hx)
  revert hL
  induction xs.toList with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro hL
    simp only [List.filter_cons, hL x List.mem_cons_self, ↓reduceIte]
    exact congrArg (x :: ·) (ih (fun y hy => hL y (List.mem_cons_of_mem x hy)))

private theorem list_nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih h.2⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact h.1 (hinj x y hfy.symm ▸ hy)

private theorem list_nodup_getElem_inj {α : Type} {xs : List α} (h : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (h.1 (heq ▸ List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (h.1 (heq.symm ▸ List.getElem_mem _))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

namespace Game

private theorem players_ids_nodup_of_aligned (g : Game) (halign : PlayerSeatsAligned g.players) :
    (g.players.toList.map Player.id).Nodup := by
  have hmap : g.players.toList.map Player.id = (List.range g.players.size).map PlayerId.mk := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
      have hk : k < g.players.size := by simpa using hk1
      have ha : (g.players[k]'hk).id.idx = k := halign k hk
      cases hid : (g.players[k]'hk).id with
      | mk n =>
        simp only [hid] at ha
        exact congrArg PlayerId.mk ha
  rw [hmap]
  exact list_nodup_map_of_inj (fun _ _ h => PlayerId.mk.inj h) List.nodup_range

private theorem modifyPlayer_players_size (g : Game) (p : PlayerId) (f : Player → Player) :
    (g.modifyPlayer p f).players.size = g.players.size := by
  unfold modifyPlayer
  split
  · simp
  · rfl

private theorem stripFromZoneList_players_size (g : Game) (id : ObjectId) (z : Zone) :
    (g.stripFromZoneList id z).players.size = g.players.size := by
  unfold stripFromZoneList
  cases z with
  | library p | hand p | graveyard p => exact modifyPlayer_players_size g p _
  | stack | battlefield | exile | command | ante | outside _ => rfl

private theorem insertIntoZoneList_players_size (g : Game) (id : ObjectId) (z : Zone)
    (libPos : Option LibraryPosition) :
    (g.insertIntoZoneList id z libPos).players.size = g.players.size := by
  unfold insertIntoZoneList
  cases z with
  | library p | hand p | graveyard p => exact modifyPlayer_players_size g p _
  | stack | battlefield | exile | command | ante | outside _ => rfl

private theorem putObject_players_size (g : Game) (o : GameObject) :
    (g.putObject o).players.size = g.players.size :=
  congrArg Array.size (putObject_unchanged_fields g o).1

private theorem removeObjectById_players_size (g : Game) (id : ObjectId) :
    (g.removeObjectById id).players.size = g.players.size := by
  unfold removeObjectById
  dsimp only
  split
  · split <;> rfl
  · split <;> rfl

private theorem replaceObjectMoved_players_size (g : Game) (oldId : ObjectId) (fresh : GameObject) :
    (g.replaceObjectMoved oldId fresh).players.size = g.players.size := by
  unfold replaceObjectMoved
  rw [putObject_players_size, removeObjectById_players_size]

private theorem remapPerpetualEffects_players_size (g : Game) (oldId newId : ObjectId) :
    (g.remapPerpetualEffects oldId newId).players.size = g.players.size := by
  unfold remapPerpetualEffects
  split
  · rfl
  · split <;> rfl

private theorem prunePerpetualEffects_players_size (g : Game) (id : ObjectId) :
    (g.prunePerpetualEffects id).players.size = g.players.size := by
  unfold prunePerpetualEffects
  split <;> rfl

private theorem foldl_preserves_players_size {α : Type} (xs : Array α) (f : Game → α → Game)
    (hf : ∀ acc x, (f acc x).players.size = acc.players.size) (g : Game) :
    (xs.foldl f g).players.size = g.players.size := by
  rw [← Array.foldl_toList]
  induction xs.toList generalizing g with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih, hf]

private theorem applyZoneMovedEvent_players_size (g : Game) (before after : EventObject)
    (fromZone toZone : Zone) (entersWith : CounterBag) (libPos : Option LibraryPosition)
    (evIdx? : Option Nat) :
    (applyZoneMovedEvent g before after fromZone toZone entersWith libPos evIdx?).players.size =
      g.players.size := by
  unfold applyZoneMovedEvent
  dsimp only
  split
  · rename_i existing _
    rw [insertIntoZoneList_players_size]
    rw [remapPerpetualEffects_players_size]
    split
    · rw [foldl_preserves_players_size]
      · rw [replaceObjectMoved_players_size, stripFromZoneList_players_size]
      · intro acc eid
        split
        · split <;> rfl
        · rfl
    · rw [replaceObjectMoved_players_size, stripFromZoneList_players_size]
  · split
    · rw [insertIntoZoneList_players_size]
      cases hbid : before.id with
      | none =>
        dsimp only
        exact putObject_players_size g _
      | some bid =>
        dsimp only
        rw [remapPerpetualEffects_players_size, putObject_players_size, stripFromZoneList_players_size]
    · rfl

theorem applyZoneEvent_players_size (g : Game) (e : ZoneEvent) (evIdx? : Option Nat := none) :
    (g.applyZoneEvent e evIdx?).players.size = g.players.size := by
  cases e with
  | moved before after fromZone toZone _ _ entersWith libPos _ =>
    exact applyZoneMovedEvent_players_size g before after fromZone toZone entersWith libPos evIdx?
  | created object controller =>
    unfold applyZoneEvent applyZoneCreatedEvent
    dsimp only
    rw [insertIntoZoneList_players_size]
    exact putObject_players_size g _
  | ceasedToExist object =>
    unfold applyZoneEvent applyZoneCeasedEvent
    dsimp only
    cases hoid : object.id with
    | none => rfl
    | some id =>
      dsimp only
      rw [removeObjectById_players_size, prunePerpetualEffects_players_size,
          stripFromZoneList_players_size]
      cases g.findObject? id with
      | none => rfl
      | some cur => exact stripFromZoneList_players_size g id cur.zone

private theorem applyPermanentTapPhaseEvent_players_size (g : Game) (e : PermanentEvent) :
    (applyPermanentTapPhaseEvent g e).players.size = g.players.size := by
  unfold applyPermanentTapPhaseEvent
  split <;> (try split) <;> rfl

private theorem applyPermanentFaceEvent_players_size (g : Game) (e : PermanentEvent) :
    (applyPermanentFaceEvent g e).players.size = g.players.size := by
  unfold applyPermanentFaceEvent
  split <;> first
    | rfl
    | (split <;> first | rfl | (split <;> rfl))

private theorem applyPermanentExertRegenEvent_players_size (g : Game) (e : PermanentEvent) :
    (applyPermanentExertRegenEvent g e).players.size = g.players.size := by
  unfold applyPermanentExertRegenEvent
  split <;> first
    | rfl
    | (split <;> rfl)
    | (exact foldl_preserves_players_size _ _ (fun acc _ => by dsimp only; split <;> rfl) g)

private theorem applyPermanentFaceExertEvent_players_size (g : Game) (e : PermanentEvent) :
    (applyPermanentFaceExertEvent g e).players.size = g.players.size := by
  unfold applyPermanentFaceExertEvent
  split <;> first
    | exact applyPermanentFaceEvent_players_size g _
    | exact applyPermanentExertRegenEvent_players_size g _
    | rfl

private theorem applyPermanentCounterEvent_players_size (g : Game) (target : CounterTarget)
    (kind : CounterKind) (delta : CounterDelta) (evIdx? : Option Nat) :
    (applyPermanentCounterEvent g target kind delta evIdx?).players.size = g.players.size := by
  unfold applyPermanentCounterEvent
  split
  · rename_i p n
    split
    · rename_i hp
      dsimp only
      split
      · simp
      · dsimp only
        have hfold : ∀ (xs : List PlayerId) (pls : Array Player) (rem : Nat),
            (xs.foldl (fun (st : Array Player × Nat) (q : PlayerId) =>
              if (st.2 == 0 || q == p) = true then st
              else if hq : q.idx < st.1.size then
                let mq := st.1[q.idx]
                let takeMate := Nat.min mq.poison st.2
                (st.1.set q.idx (mq.setCounter .poison (mq.poison - takeMate)) hq, st.2 - takeMate)
              else st) (pls, rem)).1.size = pls.size := by
          intro xs
          induction xs with
          | nil => intro pls rem; rfl
          | cons q rest ih =>
            intro pls rem
            simp only [List.foldl_cons]
            split
            · exact ih pls rem
            · split
              · rw [ih]; simp
              · exact ih pls rem
        rw [← Array.foldl_toList, hfold]
        simp
    · rfl
  · split
    · simp
    · rfl
  · split <;> rfl

private theorem applyPermanentAttachEvent_players_size (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat) :
    (applyPermanentAttachEvent g e evIdx?).players.size = g.players.size := by
  unfold applyPermanentAttachEvent
  split <;> (try split) <;> rfl

private theorem applyPermanentDesignationEvent_players_size (g : Game) (object : EventObject)
    (d : PermanentDesignation) (gained : Bool) (evIdx? : Option Nat) :
    (applyPermanentDesignationEvent g object d gained evIdx?).players.size = g.players.size := by
  unfold applyPermanentDesignationEvent
  split
  · cases d with
    | ringBearer =>
      dsimp only
      split
      · split
        · exact modifyPlayer_players_size g _ _
        · simp
      · split
        · rfl
        · simp
    | _ => rfl
  · split
    · simp
    · rfl

theorem applyPermanentEvent_players_size (g : Game) (e : PermanentEvent)
    (evIdx? : Option Nat := none) :
    (g.applyPermanentEvent e evIdx?).players.size = g.players.size := by
  cases e with
  | tapped _ _ _ | untapped _ | phasedOut _ _ | phasedIn _ _ =>
    exact applyPermanentTapPhaseEvent_players_size g _
  | transformed _ _ | turnedFaceUp _ | turnedFaceDown _ | notedManaType _ _
  | exerted _ _ | exertCleared _ _ | chosenCopyName _ _
  | regenerationShieldAdded _ | regenerationShieldConsumed _
  | regenerationShieldsCleared _ =>
    exact applyPermanentFaceExertEvent_players_size g _
  | connived _ _ | explored _ _ _ | exiledWhileActivating _ _ _ _
  | evolved _ _ | trained _ _ | mentored _ _ | exploited _ _ _ | mutated _ _ =>
    rfl
  | paired a b ctrl =>
    unfold applyPermanentEvent
    have hstep : ∀ (g0 : Game) (oid partner : ObjectId),
        (match h : g0.findObjectIdx? oid with
          | some i =>
            let o := g0.objects[i]'(g0.findObjectIdx?_lt oid i h)
            g0.setObjectAt i
              { o with status := { o.status with pairedWith := some partner, pairedController := some ctrl } }
              (g0.findObjectIdx?_lt oid i h) rfl rfl
          | none => g0).players.size = g0.players.size := by
      intro g0 oid partner
      split <;> rfl
    exact (hstep _ b a).trans (hstep g a b)
  | unpaired a b =>
    unfold applyPermanentEvent
    have hstep : ∀ (g0 : Game) (oid partner : ObjectId),
        (match h : g0.findObjectIdx? oid with
          | some i =>
            let o := g0.objects[i]'(g0.findObjectIdx?_lt oid i h)
            if o.status.pairedWith == some partner then
              g0.setObjectAt i
                { o with status := { o.status with pairedWith := none, pairedController := none } }
                (g0.findObjectIdx?_lt oid i h) rfl rfl
            else g0
          | none => g0).players.size = g0.players.size := by
      intro g0 oid partner
      split
      · dsimp only; split <;> rfl
      · rfl
    exact (hstep _ b a).trans (hstep g a b)
  | counters target kind delta _ =>
    exact applyPermanentCounterEvent_players_size g target kind delta evIdx?
  | attached _ _ _ | unattached _ _ | attachedToPlayer _ _ _ _ | unattachedFromPlayer _ _ =>
    exact applyPermanentAttachEvent_players_size g _ evIdx?
  | designation eo d active =>
    exact applyPermanentDesignationEvent_players_size g eo d active evIdx?
  | protectorChanged _ _ | becamePlotted _ _ | doorChanged _ _ _ =>
    simp only [applyPermanentEvent]
    split <;> (try split) <;> rfl

theorem applyDamageEvent_players_size (g : Game) (e : DamageEvent) :
    (g.applyDamageEvent e).players.size = g.players.size := by
  cases e with
  | dealt _ | prevented _ _ _ => rfl
  | marked _ _ | markedRemoved _ _ => unfold applyDamageEvent; dsimp only; split <;> rfl
  | markedCleared ids =>
    unfold applyDamageEvent; dsimp only
    exact foldl_preserves_players_size ids _ (fun acc _ => by split <;> rfl) g

theorem applyLifeEvent_players_size (g : Game) (e : LifeEvent) :
    (g.applyLifeEvent e).players.size = g.players.size := by
  have hteam : ∀ (xs : List PlayerId) (pls : Array Player) (newLife : Int),
      (xs.foldl (fun (acc : Array Player) (q : PlayerId) =>
        if hq : q.idx < acc.size then
          acc.set q.idx { acc[q.idx] with life := newLife } hq
        else acc) pls).size = pls.size := by
    intro xs
    induction xs with
    | nil => intro pls _; rfl
    | cons q rest ih =>
      intro pls newLife
      simp only [List.foldl_cons]
      split
      · rw [ih]; simp
      · exact ih pls newLife
  unfold applyLifeEvent
  dsimp only
  cases e with
  | gained p amt =>
    dsimp only
    split
    · split
      · rfl
      · dsimp only; rw [← Array.foldl_toList, hteam]
    · rfl
  | lost p amt _ _ =>
    dsimp only
    split
    · split
      · rfl
      · dsimp only; rw [← Array.foldl_toList, hteam]
    · rfl

private theorem applyPlayerManaEvent_players_size (g : Game) (e : PlayerEvent) :
    (applyPlayerManaEvent g e).players.size = g.players.size := by
  unfold applyPlayerManaEvent
  split <;> first | rfl | (split <;> simp)

private theorem applyPlayerLibraryEvent_players_size (g : Game) (e : PlayerEvent) :
    (applyPlayerLibraryEvent g e).players.size = g.players.size := by
  unfold applyPlayerLibraryEvent
  split <;> first
    | rfl
    | (split <;> (try split) <;> simp)

private theorem applyPlayerRingMonarchDesignationEvent_players_size (g : Game) (e : PlayerEvent) :
    (applyPlayerRingMonarchDesignationEvent g e).players.size = g.players.size := by
  unfold applyPlayerRingMonarchDesignationEvent
  split
  · split <;> simp
  · simp
  · split <;> simp
  · rfl

private theorem applyPlayerLifecycleEvent_players_size (g : Game) (e : PlayerEvent) :
    (applyPlayerLifecycleEvent g e).players.size = g.players.size := by
  unfold applyPlayerLifecycleEvent
  split <;> first
    | rfl
    | (dsimp only; split <;> simp)

private theorem applyPlayerStatusEvent_players_size (g : Game) (e : PlayerEvent) :
    (applyPlayerStatusEvent g e).players.size = g.players.size := by
  unfold applyPlayerStatusEvent
  split <;> first
    | exact applyPlayerRingMonarchDesignationEvent_players_size g _
    | exact applyPlayerLifecycleEvent_players_size g _

theorem applyPlayerEvent_players_size (g : Game) (e : PlayerEvent) :
    (g.applyPlayerEvent e).players.size = g.players.size := by
  cases e <;> simp only [applyPlayerEvent] <;> first
    | exact applyPlayerManaEvent_players_size g _
    | exact applyPlayerLibraryEvent_players_size g _
    | exact applyPlayerStatusEvent_players_size g _
    | rfl

private theorem applyTurnBeganEvent_players_size (g : Game) (priorLimit : Nat)
    (player : PlayerId) (extra : Bool) :
    (applyTurnBeganEvent g priorLimit player extra).players.size = g.players.size := by
  unfold applyTurnBeganEvent
  generalize hsh : g.currentSharedTurnState (some priorLimit) = sh
  rcases sh with ⟨seats, seatsExtra⟩
  dsimp only
  have hclear : ∀ (st : Game), (st.clearSummoningSickFor player).players.size = st.players.size :=
    fun _ => rfl
  by_cases hsame : (if hseats : 0 < seats.size then
      extra == seatsExtra && g.areTeammates (seats[0]'hseats) player && !seats.contains player
    else false) = true
  · simp only [hsame, ↓reduceIte]
  · simp only [hsame, Bool.false_eq_true, ↓reduceIte, hclear, Array.size_map]

private theorem applyPhaseBeganEvent_players_size (g : Game) (phase : Phase) :
    (applyPhaseBeganEvent g phase).players.size = g.players.size := by
  unfold applyPhaseBeganEvent
  repeat (first | rfl | dsimp only | split)

private theorem applyTurnStepPhaseEvent_players_size (g : Game) (e : TurnEvent) :
    (applyTurnStepPhaseEvent g e).players.size = g.players.size := by
  unfold applyTurnStepPhaseEvent
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> rfl

private theorem applyTurnExtraAndDayNightEvent_players_size (g : Game) (e : TurnEvent) :
    (applyTurnExtraAndDayNightEvent g e).players.size = g.players.size := by
  unfold applyTurnExtraAndDayNightEvent
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> rfl

theorem applyTurnEvent_players_size (g : Game) (e : TurnEvent) :
    (g.applyTurnEvent e).players.size = g.players.size := by
  cases e <;> unfold applyTurnEvent <;> dsimp only <;> first
    | exact applyTurnBeganEvent_players_size g _ _ _
    | exact applyPhaseBeganEvent_players_size g _
    | rfl
    | (unfold applyExtraTurnAddedEvent; rfl)
    | (unfold applyTurnStepPhaseMiscEvent; dsimp only; first
        | exact applyTurnStepPhaseEvent_players_size g _
        | exact applyTurnExtraAndDayNightEvent_players_size g _)

private theorem applyCastAnnouncedEvent_players_size (g : Game) (e : CastEvent) :
    (applyCastAnnouncedEvent g e).players.size = g.players.size := by
  unfold applyCastAnnouncedEvent
  split
  · extract_lets g1
    have hg1_sz : g1.players.size = g.players.size := by
      dsimp only [g1]
      split <;> rfl
    split
    · split <;> exact hg1_sz
    · exact hg1_sz
  · rfl

theorem applyCastEvent_players_size (g : Game) (e : CastEvent) (evIdx? : Option Nat := none) :
    (g.applyCastEvent e evIdx?).players.size = g.players.size := by
  cases e with
  | proposed _ _ _ _ => rfl
  | spellCast _ _ _ => rfl
  | announced _ _ _ _ => exact applyCastAnnouncedEvent_players_size g _
  | targeted _ _ _ _ => unfold applyCastEvent applyCastTargetedEvent; dsimp only; split <;> rfl
  | abilityActivated _ _ _ kind =>
    cases kind with
    | mana _ _ _ _ => rfl
    | nonMana _ _ _ _ _ _ _ =>
      unfold applyCastEvent applyCastNonManaActivatedEvent
      dsimp only
      split
      · rfl
      · dsimp only; exact putObject_players_size g _

theorem applyTriggerQueueEvent_players_size (g : Game) (e : TriggerQueueEvent)
    (evIdx? : Option Nat := none) :
    (g.applyTriggerQueueEvent e evIdx?).players.size = g.players.size := by
  cases e with
  | putOnStack _ _ _ _ =>
    unfold applyTriggerQueueEvent
    dsimp only
    split
    · rfl
    · dsimp only; exact putObject_players_size g _
  | triggered _ _ _ _ => rfl
  | modeChosen _ _ _ => rfl

theorem applyStackObjectEvent_players_size (g : Game) (e : StackObjectEvent)
    (evIdx? : Option Nat := none) :
    (g.applyStackObjectEvent e evIdx?).players.size = g.players.size := by
  cases e with
  | copied _ _ _ =>
    unfold applyStackObjectEvent
    dsimp only
    exact putObject_players_size g _
  | resolved _ _ _ _ => rfl
  | removedOnResolution _ => rfl

theorem applyCombatEvent_players_size (g : Game) (e : CombatEvent) :
    (g.applyCombatEvent e).players.size = g.players.size := by
  cases e with
  | attackersDeclared _ decls =>
    unfold applyCombatEvent; dsimp only
    exact foldl_preserves_players_size decls _ (fun acc pair => by
      rcases pair with ⟨attacker, target⟩; dsimp only; split <;> rfl) g
  | becameAttacking _ _ =>
    unfold applyCombatEvent; dsimp only; split <;> rfl
  | blockersDeclared _ decls =>
    unfold applyCombatEvent; dsimp only
    exact foldl_preserves_players_size decls _ (fun acc pair => by
      rcases pair with ⟨blocker, attackerId⟩; dsimp only; split <;> rfl) g
  | becameBlocked _ _ _ =>
    unfold applyCombatEvent; dsimp only; split <;> rfl
  | addedBlockers _ _ _ _ _ => rfl
  | remainedUnblocked _ => rfl
  | damageAssigned _ _ _ =>
    unfold applyCombatEvent; dsimp only; split <;> rfl
  | removedFromCombat _ =>
    unfold applyCombatEvent; dsimp only; split <;> rfl

theorem applyContinuousEffectEvent_players_size (g : Game) (e : ContinuousEffectEvent) :
    (g.applyContinuousEffectEvent e).players.size = g.players.size := by
  cases e with
  | created _ _ => rfl
  | expired _ _ => unfold applyContinuousEffectEvent; dsimp only; split <;> rfl

theorem applyDelayedTriggerEvent_players_size (g : Game) (e : DelayedTriggerEvent) :
    (g.applyDelayedTriggerEvent e).players.size = g.players.size := by
  cases e with
  | created _ => rfl
  | consumed _ => unfold applyDelayedTriggerEvent; dsimp only; split <;> rfl
  | expired _ => unfold applyDelayedTriggerEvent; dsimp only; split <;> rfl

/-- CR 100.1a–b: No `RulesEvent` ever changes `g.players.size`. -/
theorem applyRulesEvent_players_size (g : Game) (r : RulesEvent) (evIdx? : Option Nat := none) :
    (g.applyRulesEvent r evIdx?).players.size = g.players.size := by
  cases r with
  | zone e => exact applyZoneEvent_players_size g e evIdx?
  | permanent e => exact applyPermanentEvent_players_size g e evIdx?
  | damage e => exact applyDamageEvent_players_size g e
  | life e => exact applyLifeEvent_players_size g e
  | player e => exact applyPlayerEvent_players_size g e
  | turn e => exact applyTurnEvent_players_size g e
  | cast e => exact applyCastEvent_players_size g e evIdx?
  | triggerQueue e => exact applyTriggerQueueEvent_players_size g e evIdx?
  | stackObject e => exact applyStackObjectEvent_players_size g e evIdx?
  | combat e => exact applyCombatEvent_players_size g e
  | continuousEffect e => exact applyContinuousEffectEvent_players_size g e
  | delayedTrigger e => exact applyDelayedTriggerEvent_players_size g e

/-- CR 100.1a–b: No `RulesEvent` ever changes whether a game is multiplayer. -/
theorem applyRulesEvent_isMultiplayer (g : Game) (r : RulesEvent) (evIdx? : Option Nat := none) :
    (g.applyRulesEvent r evIdx?).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (applyRulesEvent_players_size g r evIdx?)

theorem applyEngineChange_addPlayer_players_size (g : Game) (pl : Player)
    (evIdx? : Option Nat := none) :
    (g.applyEngineChange (.addPlayer pl) evIdx?).players.size = g.players.size + 1 := by
  unfold applyEngineChange applyObjectOrStackChange
  simp

private theorem applyMaterializeObject_players_size (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (evIdx? : Option Nat) :
    (applyMaterializeObject g obj libPos evIdx?).players.size = g.players.size := by
  unfold applyMaterializeObject
  dsimp only
  rw [insertIntoZoneList_players_size]
  exact putObject_players_size g _

private theorem applyStackEntryChange_players_size (g : Game) (oid : ObjectId)
    (sc : StackEntryChange) :
    (applyStackEntryChange g oid sc).players.size = g.players.size := by
  unfold applyStackEntryChange
  split <;> rfl

private theorem applyObjectOrStackChange_players_size_of_ne_addPlayer (g : Game) (c : EngineChange)
    (hne : ∀ pl, c ≠ .addPlayer pl) (evIdx? : Option Nat) :
    (applyObjectOrStackChange g c evIdx?).players.size = g.players.size := by
  unfold applyObjectOrStackChange
  split
  · split <;> simp
  · exact absurd rfl (hne _)
  · exact applyMaterializeObject_players_size g _ _ evIdx?
  · split <;> rfl
  · rfl
  · rfl
  · rfl
  · exact applyStackEntryChange_players_size g _ _
  · rfl

private theorem applyProposalOrScopeChange_players_size (g : Game) (c : EngineChange) :
    (applyProposalOrScopeChange g c).players.size = g.players.size := by
  unfold applyProposalOrScopeChange
  split <;> first | rfl | (split <;> rfl)

private theorem applyTaskChange_players_size (g : Game) (c : EngineChange) :
    (applyTaskChange g c).players.size = g.players.size := by
  unfold applyTaskChange
  split <;> rfl

private theorem applyBatchOrContChange_players_size (g : Game) (c : EngineChange) :
    (applyBatchOrContChange g c).players.size = g.players.size := by
  unfold applyBatchOrContChange
  split <;> first | rfl | (split <;> rfl) | (unfold modifyTopFrame; split <;> rfl)

private theorem applyTaskOrBatchChange_players_size (g : Game) (c : EngineChange) :
    (applyTaskOrBatchChange g c).players.size = g.players.size := by
  unfold applyTaskOrBatchChange
  split <;> first
    | exact applyTaskChange_players_size g _
    | exact applyBatchOrContChange_players_size g _

private theorem applyTurnPregameChangeA_players_size (g : Game) (c : EngineChange) :
    (applyTurnPregameChangeA g c).players.size = g.players.size := by
  unfold applyTurnPregameChangeA
  split <;> rfl

private theorem applyTurnPregameChangeB_players_size (g : Game) (c : EngineChange) :
    (applyTurnPregameChangeB g c).players.size = g.players.size := by
  unfold applyTurnPregameChangeB
  split <;> first
    | rfl
    | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem applyTurnPregameChange_players_size (g : Game) (c : EngineChange) :
    (applyTurnPregameChange g c).players.size = g.players.size := by
  unfold applyTurnPregameChange
  split <;> first
    | exact applyTurnPregameChangeA_players_size g _
    | exact applyTurnPregameChangeB_players_size g _

private theorem applyQueueLogChange_players_size (g : Game) (c : EngineChange) :
    (applyQueueLogChange g c).players.size = g.players.size := by
  unfold applyQueueLogChange
  split <;> first | rfl | (split <;> rfl)

private theorem applyPfeChange_players_size (g : Game) (c : EngineChange) :
    (applyPfeChange g c).players.size = g.players.size := by
  unfold applyPfeChange
  split <;> first | rfl | (split <;> rfl)

private theorem applyQueueLogPfeChange_players_size (g : Game) (c : EngineChange) :
    (applyQueueLogPfeChange g c).players.size = g.players.size := by
  unfold applyQueueLogPfeChange
  split <;> first
    | exact applyPfeChange_players_size g _
    | exact applyQueueLogChange_players_size g _

private theorem applyRestartGame_players_size (g : Game) (sp : PlayerId)
    (ke : Array (ObjectId × PlayerId)) (evIdx? : Option Nat := none) :
    (applyRestartGame g sp ke evIdx?).players.size = g.players.size := by
  unfold applyRestartGame
  simp [Game.withObjects, Array.size_map]

/-- CR 100.1a–b: Every `EngineChange` other than `.addPlayer` preserves `g.players.size`. -/
theorem applyEngineChange_players_size_of_ne_addPlayer (g : Game) (c : EngineChange)
    (hne : ∀ pl, c ≠ .addPlayer pl) (evIdx? : Option Nat := none) :
    (g.applyEngineChange c evIdx?).players.size = g.players.size := by
  cases c <;> simp only [applyEngineChange] <;> first
    | exact absurd rfl (hne _)
    | exact applyRestartGame_players_size g _ _ evIdx?
    | exact applyObjectOrStackChange_players_size_of_ne_addPlayer g _ hne evIdx?
    | exact applyProposalOrScopeChange_players_size g _
    | rfl
    | exact applyTaskOrBatchChange_players_size g _
    | exact applyTurnPregameChange_players_size g _
    | exact applyQueueLogPfeChange_players_size g _

theorem applyEngineChange_isMultiplayer_of_ne_addPlayer (g : Game) (c : EngineChange)
    (hne : ∀ pl, c ≠ .addPlayer pl) (evIdx? : Option Nat := none) :
    (g.applyEngineChange c evIdx?).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (applyEngineChange_players_size_of_ne_addPlayer g c hne evIdx?)

theorem applyChange_rules_players_size (g : Game) (r : RulesEvent) (evIdx? : Option Nat := none) :
    (g.applyChange (.rules r) evIdx?).players.size = g.players.size := by
  rw [applyChange_players_size_eq_step]
  exact applyRulesEvent_players_size g r evIdx?

theorem applyChange_rules_isMultiplayer (g : Game) (r : RulesEvent) (evIdx? : Option Nat := none) :
    (g.applyChange (.rules r) evIdx?).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (applyChange_rules_players_size g r evIdx?)

theorem applyChange_players_size_of_ne_addPlayer (g : Game) (c : GameChange)
    (hne : ∀ pl, c ≠ .engine (.addPlayer pl)) (evIdx? : Option Nat := none) :
    (g.applyChange c evIdx?).players.size = g.players.size := by
  rw [applyChange_players_size_eq_step]
  cases c with
  | rules r => exact applyRulesEvent_players_size g r evIdx?
  | engine e =>
    exact applyEngineChange_players_size_of_ne_addPlayer g e
      (fun pl h => hne pl (congrArg GameChange.engine h)) evIdx?

theorem applyChange_isMultiplayer_of_ne_addPlayer (g : Game) (c : GameChange)
    (hne : ∀ pl, c ≠ .engine (.addPlayer pl)) (evIdx? : Option Nat := none) :
    (g.applyChange c evIdx?).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (applyChange_players_size_of_ne_addPlayer g c hne evIdx?)

theorem change_players_size_of_ne_addPlayer (g : Game) (c : EngineChange)
    (hne : ∀ pl, c ≠ .addPlayer pl) :
    (g.change c).players.size = g.players.size := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  split
  · rw [applyChange_players_size_eq_step]
    exact applyEngineChange_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h) _
  · rw [applyChange_players_size_eq_step]
    exact applyEngineChange_players_size_of_ne_addPlayer _ c hne _

theorem change_isMultiplayer_of_ne_addPlayer (g : Game) (c : EngineChange)
    (hne : ∀ pl, c ≠ .addPlayer pl) :
    (g.change c).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (change_players_size_of_ne_addPlayer g c hne)

theorem changes_players_size_of_no_addPlayer (g : Game) (cs : Array EngineChange)
    (hne : ∀ c ∈ cs, ∀ pl, c ≠ .addPlayer pl) :
    (g.changes cs).players.size = g.players.size := by
  unfold changes
  rw [← Array.foldl_toList]
  have hneList : ∀ c ∈ cs.toList, ∀ pl, c ≠ .addPlayer pl :=
    fun c hc => hne c (Array.mem_toList_iff.mp hc)
  revert hneList
  induction cs.toList generalizing g with
  | nil => intro _; rfl
  | cons c rest ih =>
    intro hneList
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => hneList x (List.mem_cons_of_mem c hx)),
        change_players_size_of_ne_addPlayer g c (hneList c List.mem_cons_self)]

theorem changes_isMultiplayer_of_no_addPlayer (g : Game) (cs : Array EngineChange)
    (hne : ∀ c ∈ cs, ∀ pl, c ≠ .addPlayer pl) :
    (g.changes cs).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (changes_players_size_of_no_addPlayer g cs hne)

private theorem enqueueWaitingTriggers_players_size (g : Game) (wts : Array WaitingTrigger) :
    (g.enqueueWaitingTriggers wts).players.size = g.players.size := by
  unfold enqueueWaitingTriggers
  extract_lets wts'
  split
  · rfl
  · exact applyEngineChange_players_size_of_ne_addPlayer (g.pushEvent _) _
      (fun _ h => by cases h) none

private theorem pushInBatch_players_size (batchId : BatchId) (g : Game) (ev : GameEvent)
    (hne : ∀ pl, ev.change ≠ .engine (.addPlayer pl)) :
    (pushInBatch batchId g ev).players.size = g.players.size := by
  unfold pushInBatch
  cases ev with
  | rules t r cause b =>
    dsimp only [GameEvent.withBatch, GameEvent.change]
    exact applyChange_rules_players_size _ r _
  | engine t c b =>
    dsimp only [GameEvent.change] at hne ⊢
    exact applyChange_players_size_of_ne_addPlayer _ (.engine c) hne _

private theorem recordTriggeredWithOrigin_players_size (g : Game) (source : EventObject)
    (controller : PlayerId) (ability : TriggeredAbility) (origin : BatchId)
    (grantorId? : Option ObjectId := none) :
    (g.recordTriggeredWithOrigin source controller ability origin grantorId?).players.size = g.players.size := by
  unfold recordTriggeredWithOrigin
  exact applyChange_rules_players_size _ _ _

private theorem closeBatchWorldSupertypes_players_size (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) (st : Game) :
    (closeBatchWorldSupertypes pre batchId batchEvents st).players.size = st.players.size := by
  unfold closeBatchWorldSupertypes
  have h1 : ∀ (a : Game), (a.battlefield.foldl (closeBatchWorldSupertype pre batchId) a).players.size = a.players.size := by
    intro a
    exact foldl_preserves_players_size a.battlefield _ (fun acc o => by
      unfold closeBatchWorldSupertype
      split
      · rfl
      · rfl
      · exact pushInBatch_players_size batchId acc _ (fun _ h => by cases h)
      · exact pushInBatch_players_size batchId acc _ (fun _ h => by cases h)) a
  split
  · rw [foldl_preserves_players_size]
    · exact h1 st
    · intro acc prev
      unfold closeBatchWorldSupertypePhasedOut
      split
      · rfl
      · split
        · split
          · exact pushInBatch_players_size batchId acc _ (fun _ h => by cases h)
          · rfl
        · rfl
  · exact h1 st

private theorem closeBatch_players_size (g : Game) (pre : GameSnapshot) (batchId : BatchId)
    (batchEvents : Array GameEvent) :
    (g.closeBatch pre batchId batchEvents).players.size = g.players.size := by
  have hstep : ∀ (xs : List WaitingTrigger)
      (init : Game × Array WaitingTrigger × Array (ObjectId × TriggeredAbility)) (preW : Array WaitingTrigger),
      (xs.foldl (closeBatchEnqueueStep batchId preW) init).1.players.size = init.1.players.size := by
    intro xs
    induction xs with
    | nil => intro init _; rfl
    | cons wt rest ih =>
      intro init preW
      simp only [List.foldl_cons, ih]
      unfold closeBatchEnqueueStep
      dsimp only
      split
      · split
        · rfl
        · exact pushInBatch_players_size batchId init.1 _ (fun _ h => by cases h)
      · exact recordTriggeredWithOrigin_players_size init.1 _ _ _ _ wt.grantorId?
  have hdel : ∀ (ys : Array (PlayerId × DelayedTriggerKind × EventCause)) (s : Game),
      (ys.foldl (closeBatchConsumeDelayed batchId) s).players.size = s.players.size := by
    intro ys s
    exact foldl_preserves_players_size ys _ (fun acc item => by
      unfold closeBatchConsumeDelayed
      dsimp only
      split
      · exact pushInBatch_players_size batchId acc _ (fun _ h => by cases h)
      · rfl) s
  have hnc : ∀ (st : Game),
      (st.battlefield.foldl (closeBatchNonCreatureCombat pre batchId) st).players.size = st.players.size := by
    intro st
    exact foldl_preserves_players_size st.battlefield _ (fun acc o =>
      closeBatchNonCreatureCombat_proj (·.players.size) pre batchId acc o (fun s _ =>
        pushInBatch_players_size batchId s _ (fun _ h => by cases h))) st
  have hrb : ∀ (st : Game),
      (st.players.foldl (closeBatchRingBearer batchId) st).players.size = st.players.size := by
    intro st
    exact foldl_preserves_players_size st.players _ (fun acc pl => by
      unfold closeBatchRingBearer
      split
      · rfl
      · split
        · exact pushInBatch_players_size batchId acc _ (fun _ h => by cases h)
        · split
          · rfl
          · exact pushInBatch_players_size batchId acc _ (fun _ h => by cases h)) st
  have hpd : ∀ (st : Game),
      (st.players.foldl (closeBatchPlayerDesignations batchId) st).players.size = st.players.size := by
    intro st
    exact foldl_preserves_players_size st.players _ (fun acc pl => by
      unfold closeBatchPlayerDesignations
      have hcb : ∀ (s : Game), (if (!s.hasCitysBlessing pl.id && s.controlsAscend pl.id && s.permanentCount pl.id ≥ 10) = true then
          let s1 := pushInBatch batchId s (GameEvent.gainedDesignation s.turnNumber pl.id .citysBlessing
            (cause := some (.gameRule .staticAbility)))
          pushInBatch batchId s1 (GameEvent.engine s1.turnNumber (.logMsg s!"{s1.playerName pl.id} has the city's blessing"))
        else s).players.size = s.players.size := by
        intro s; split
        · rw [pushInBatch_players_size _ _ _ (fun _ h => by cases h),
              pushInBatch_players_size _ _ _ (fun _ h => by cases h)]
        · rfl
      rw [hcb]
      split
      · rw [pushInBatch_players_size _ _ _ (fun _ h => by cases h),
            pushInBatch_players_size _ _ _ (fun _ h => by cases h)]
      · rfl) st
  unfold closeBatch
  split
  · rfl
  · extract_lets g1 g2 g3 wts firedDelayed st1 preWaiting res gFinal
    have hg3 : g3.players.size = g.players.size := by
      dsimp only [g3, g2, g1]
      rw [hnc, hrb, hpd]
    rw [closeBatchWorldSupertypes_players_size]
    dsimp only [gFinal]
    split
    · exact hg3
    · split
      · dsimp only [res, st1]
        rw [← Array.foldl_toList, hstep, hdel, hg3]
      · dsimp only [res, st1]
        rw [enqueueWaitingTriggers_players_size, ← Array.foldl_toList, hstep, hdel, hg3]

private theorem recordEngineInline_players_size (g : Game) (c : EngineChange)
    (hne : ∀ pl, c ≠ .addPlayer pl) :
    (recordEngineInline g c).players.size = g.players.size := by
  unfold recordEngineInline
  exact applyChange_players_size_of_ne_addPlayer _ (.engine c)
    (fun pl h => hne pl (GameChange.engine.inj h)) _

private theorem flushPendingPfeCheck_players_size (g : Game) (keepStillPlayable : Bool) :
    (g.flushPendingPfeCheck keepStillPlayable).players.size = g.players.size := by
  unfold flushPendingPfeCheck
  split
  · rfl
  · dsimp only
    have hfold : ∀ (xs : List ObjectId) (init : Game × Array ObjectId),
        (xs.foldl (flushPfeStep keepStillPlayable) init).1.players.size = init.1.players.size := by
      intro xs
      induction xs with
      | nil => intro init; rfl
      | cons oid rest ih =>
        intro init
        simp only [List.foldl_cons, ih]
        unfold flushPfeStep
        dsimp only
        split
        · split
          · split
            · exact recordEngineInline_players_size init.1 _ (fun _ h => by cases h)
            · split <;> rfl
          · rfl
        · rfl
    split
    · rw [← Array.foldl_toList, hfold]
    · rw [recordEngineInline_players_size _ _ (fun _ h => by cases h), ← Array.foldl_toList, hfold]

private theorem applySingleRulesEventInBatch_players_size (g : Game) (batchId : BatchId)
    (t : Nat) (r : RulesEvent) (cause : EventCause) (batch : Option BatchId) :
    (g.applySingleRulesEventInBatch batchId (.rules t r cause batch)).1.players.size =
      g.players.size := by
  unfold applySingleRulesEventInBatch
  dsimp only
  split <;> exact applyChange_rules_players_size _ _ _

/-- CR 100.1a–b: Recording any `RulesEvent` (including batch closing and PFE
flushing) preserves `g.players.size`. -/
theorem record_rules_players_size (g : Game) (t : Nat) (r : RulesEvent)
    (cause : EventCause) (batch : Option BatchId) :
    (g.record (.rules t r cause batch)).players.size = g.players.size := by
  unfold record applyEvent
  dsimp only
  cases g.currentBatch with
  | some pair =>
    exact applySingleRulesEventInBatch_players_size g pair.1 t r cause batch
  | none =>
    dsimp only
    have hflush : ∀ (st : Game), (if st.suppressInteractiveReplay = true then st
        else st.flushPendingPfeCheck (keepStillPlayable := st.hasPendingPfeWork)).players.size =
        st.players.size := by
      intro st; split
      · rfl
      · exact flushPendingPfeCheck_players_size st _
    rw [hflush, closeBatch_players_size]
    dsimp only
    exact applySingleRulesEventInBatch_players_size _ _ t r cause batch

theorem record_rules_isMultiplayer (g : Game) (t : Nat) (r : RulesEvent)
    (cause : EventCause) (batch : Option BatchId) :
    (g.record (.rules t r cause batch)).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (record_rules_players_size g t r cause batch)

/-- CR 100.1a–b: Recording any event other than `.engine _ (.addPlayer _) _`
preserves `g.players.size`. -/
theorem record_players_size_of_ne_addPlayer (g : Game) (e : GameEvent)
    (hne : ∀ pl, e.change ≠ .engine (.addPlayer pl)) :
    (g.record e).players.size = g.players.size := by
  cases e with
  | rules t r cause batch => exact record_rules_players_size g t r cause batch
  | engine t c batch =>
    unfold record applyEvent applyEngineEvent
    dsimp only [GameEvent.change] at hne ⊢
    split
    · exact applyChange_players_size_of_ne_addPlayer _ (.engine (.materializeObject _ _ _)) (fun _ h => by cases h) _
    · exact applyChange_players_size_of_ne_addPlayer _ (.engine c) hne _

theorem record_isMultiplayer_of_ne_addPlayer (g : Game) (e : GameEvent)
    (hne : ∀ pl, e.change ≠ .engine (.addPlayer pl)) :
    (g.record e).isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (record_players_size_of_ne_addPlayer g e hne)

end Game

/-! ## Section 2: Minimum-Player Enforcement & Startup Classification (`Start.lean`, CR 100.1 / 100.1a–b) -/

namespace Start

/-- CR 100.1: `Start.startWithRng` rejects any configuration with fewer than two players. -/
theorem startWithRng_lt_two_error (cfg : StartConfig) (hlt : cfg.seats.size < 2) :
    startWithRng cfg = .error "A game needs at least two players (CR 100.1)" := by
  unfold startWithRng
  simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem startWithRng_zero_players_error (cfg : StartConfig) (h0 : cfg.seats.size = 0) :
    startWithRng cfg = .error "A game needs at least two players (CR 100.1)" :=
  startWithRng_lt_two_error cfg (by omega)

theorem startWithRng_one_player_error (cfg : StartConfig) (h1 : cfg.seats.size = 1) :
    startWithRng cfg = .error "A game needs at least two players (CR 100.1)" :=
  startWithRng_lt_two_error cfg (by omega)

theorem start_lt_two_error (cfg : StartConfig) (hlt : cfg.seats.size < 2) :
    start cfg = .error "A game needs at least two players (CR 100.1)" := by
  unfold start
  rw [startWithRng_lt_two_error cfg hlt]
  rfl

theorem start_zero_players_error (cfg : StartConfig) (h0 : cfg.seats.size = 0) :
    start cfg = .error "A game needs at least two players (CR 100.1)" :=
  start_lt_two_error cfg (by omega)

theorem start_one_player_error (cfg : StartConfig) (h1 : cfg.seats.size = 1) :
    start cfg = .error "A game needs at least two players (CR 100.1)" :=
  start_lt_two_error cfg (by omega)

/-- CR 100.1: Any accepted `Start.startWithRng` configuration has at least two seats. -/
theorem startWithRng_ok_seats_ge_two (cfg : StartConfig) (g : Game) (rng : Rng)
    (h : startWithRng cfg = .ok (g, rng)) :
    2 ≤ cfg.seats.size :=
  (startWithRng_ok_decks_valid cfg g rng h).1

theorem start_ok_seats_ge_two (cfg : StartConfig) (g : Game)
    (h : start cfg = .ok g) :
    2 ≤ cfg.seats.size := by
  unfold start at h
  cases hs : startWithRng cfg with
  | error e => rw [hs] at h; cases h
  | ok res => exact startWithRng_ok_seats_ge_two cfg res.1 res.2 hs

theorem startWithRng_ok_two_player_or_multiplayer_seats (cfg : StartConfig) (g : Game) (rng : Rng)
    (h : startWithRng cfg = .ok (g, rng)) :
    cfg.seats.size = 2 ∨ 3 ≤ cfg.seats.size := by
  have hge := startWithRng_ok_seats_ge_two cfg g rng h
  omega

theorem materializeSeat_preserves_isMultiplayer_of_ge_two {g g' : Game} {seatIdx : Nat}
    {seat : Seat} {teamSize : Nat} (hge : 2 ≤ g.players.size)
    (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.isMultiplayer = true := by
  have hsz := materializeSeat_players_size h
  exact (Game.isMultiplayer_iff g').mpr (by omega)

theorem materializeAllSeats_ok_isMultiplayer (cfg : StartConfig) (g g' : Game)
    (hsz : g.players.size = 0) (hinv : g.CoreInv)
    (h : materializeAllSeats cfg g = .ok g') :
    g'.players.size = cfg.seats.size ∧
    g'.isMultiplayer = decide (cfg.seats.size > 2) := by
  have ⟨_, hsz', _, _⟩ := materializeAllSeats_ok_inv cfg g g' hsz hinv h
  exact ⟨hsz', by rw [Game.isMultiplayer_eq_decide, hsz']⟩

/-! ### Private Helpers for Total `continueOpeningShufflesWith` Startup Preservation -/

private theorem setPhasedFields_players (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (Game.setPhasedFields st oid p1 p2).players = st.players := by
  unfold Game.setPhasedFields; split <;> rfl

private theorem setPhasedFields_pending (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (Game.setPhasedFields st oid p1 p2).pending = st.pending := by
  unfold Game.setPhasedFields; split <;> rfl

private theorem setPhasedFields_brawl (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (Game.setPhasedFields st oid p1 p2).brawl = st.brawl := by
  unfold Game.setPhasedFields; split <;> rfl

private theorem updatePhasedOutTracking_players_pending_brawl (g0 g1 : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    (Game.updatePhasedOutTracking g0 g1 c evIdx?).players = g1.players ∧
    (Game.updatePhasedOutTracking g0 g1 c evIdx?).pending = g1.pending ∧
    (Game.updatePhasedOutTracking g0 g1 c evIdx?).brawl = g1.brawl := by
  unfold Game.updatePhasedOutTracking
  split
  · split <;> simp only [setPhasedFields_players, setPhasedFields_pending, setPhasedFields_brawl, and_self]
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · dsimp only; split
      · split <;> simp only [setPhasedFields_players, setPhasedFields_pending, setPhasedFields_brawl, and_self]
      · simp only [setPhasedFields_players, setPhasedFields_pending, setPhasedFields_brawl, and_self]
  · split <;> simp only [setPhasedFields_players, setPhasedFields_pending, setPhasedFields_brawl, and_self]
  · split
    · dsimp only; split <;> simp only [setPhasedFields_players, setPhasedFields_pending, setPhasedFields_brawl, and_self]
    · split <;> simp only [setPhasedFields_players, setPhasedFields_pending, setPhasedFields_brawl, and_self]
  · exact ⟨rfl, rfl, rfl⟩

private theorem syncBattlefieldControlChanges_players_pending_brawl (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) (evIdx? : Option Nat) :
    (Game.syncBattlefieldControlChanges g2 c preBf evIdx?).players = g2.players ∧
    (Game.syncBattlefieldControlChanges g2 c preBf evIdx?).pending = g2.pending ∧
    (Game.syncBattlefieldControlChanges g2 c preBf evIdx?).brawl = g2.brawl := by
  unfold Game.syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  have hfold : ∀ (xs : List GameObject) (acc : Game),
      (xs.foldl (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc).players = acc.players ∧
      (xs.foldl (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc).pending = acc.pending ∧
      (xs.foldl (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx?) acc).brawl = acc.brawl := by
    intro xs
    induction xs with
    | nil => intro acc; exact ⟨rfl, rfl, rfl⟩
    | cons o rest ih =>
      intro acc
      simp only [List.foldl_cons]
      have hstep :
          (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o).players = acc.players ∧
          (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o).pending = acc.pending ∧
          (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o).brawl = acc.brawl := by
        unfold Game.syncBattlefieldControlChangesStep
        extract_lets res sick' cc' echo' echoIdx'
        split
        · split <;> exact ⟨rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl⟩
      have hrest := ih (Game.syncBattlefieldControlChangesStep g2 nonInitMatId? preBf evIdx? acc o)
      exact ⟨hrest.1.trans hstep.1, hrest.2.1.trans hstep.2.1, hrest.2.2.trans hstep.2.2⟩
  exact hfold _ g2

private theorem applyChange_players_pending_brawl_eq_of_step (g : Game) (c : GameChange)
    (evIdx? : Option Nat) :
    let g1 := match c with
      | .rules r => g.applyRulesEvent r evIdx?
      | .engine e => g.applyEngineChange e evIdx?
    (g.applyChange c evIdx?).players = g1.players ∧
    (g.applyChange c evIdx?).pending = g1.pending ∧
    (g.applyChange c evIdx?).brawl = g1.brawl := by
  dsimp only
  unfold Game.applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hg1' : g1'.players = g1.players ∧ g1'.pending = g1.pending ∧ g1'.brawl = g1.brawl := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => exact ⟨rfl, rfl, rfl⟩
    | some _ => dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩
  have hg2 := updatePhasedOutTracking_players_pending_brawl g g1' c evIdx?
  split
  · exact ⟨hg2.1.trans hg1'.1, hg2.2.1.trans hg1'.2.1, hg2.2.2.trans hg1'.2.2⟩
  · have hsy := syncBattlefieldControlChanges_players_pending_brawl g2 c preBf evIdx?
    exact ⟨(hsy.1.trans hg2.1).trans hg1'.1, (hsy.2.1.trans hg2.2.1).trans hg1'.2.1,
      (hsy.2.2.trans hg2.2.2).trans hg1'.2.2⟩

private theorem applyChange_players_eq_of_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).players =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).players :=
  (applyChange_players_pending_brawl_eq_of_step g c evIdx?).1

private theorem applyChange_brawl_eq_of_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).brawl =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).brawl :=
  (applyChange_players_pending_brawl_eq_of_step g c evIdx?).2.2

private theorem change_preserves_brawl {g : Game} {c : EngineChange}
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (h : ∀ (g0 : Game) (evIdx? : Option Nat), (g0.applyEngineChange c evIdx?).brawl = g0.brawl) :
    (g.change c).brawl = g.brawl := by
  unfold Game.change
  rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber c none hne, applyChange_brawl_eq_of_step]
  exact h _ _

private theorem insertIntoZoneList_brawl (st : Game) (id : ObjectId) (z : Zone)
    (libPos : Option LibraryPosition) :
    (st.insertIntoZoneList id z libPos).brawl = st.brawl := by
  unfold Game.insertIntoZoneList
  cases z with
  | library p | hand p | graveyard p =>
    unfold Game.modifyPlayer; dsimp only; split <;> rfl
  | battlefield | stack | exile | command | ante | outside _ => rfl

private theorem putObject_brawl (st : Game) (o : GameObject) :
    (st.putObject o).brawl = st.brawl := by
  unfold Game.putObject
  dsimp only
  split <;> (split <;> rfl)

private theorem allocObject_preserves_brawl (g : Game) (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (isCommander : Bool) :
    (g.allocObject printed owner zone (isCommander := isCommander)).1.brawl = g.brawl := by
  unfold Game.allocObject Game.change Game.applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_brawl_eq_of_step]
  unfold Game.applyEngineChange Game.applyObjectOrStackChange Game.applyMaterializeObject
  dsimp only
  rw [insertIntoZoneList_brawl, putObject_brawl]
  rfl

private theorem foldl_allocObject_preserves_brawl (cards : Array CardDef) (g : Game)
    (pid : PlayerId) (zone : Zone) (isCommander : Bool) :
    (cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCommander)).1) g).brawl =
      g.brawl := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, allocObject_preserves_brawl]

private theorem materializeSeat_preserves_brawl {g g' : Game} {seatIdx : Nat}
    {seat : Seat} {teamSize : Nat}
    (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.brawl = g.brawl := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e => simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv] at h
      cases hcomp : seat.companion with
      | none =>
        simp only [hcomp, pure, Except.pure, Except.ok.injEq] at h
        rw [← h, foldl_allocObject_preserves_brawl, foldl_allocObject_preserves_brawl]
        exact change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl)
      | some comp =>
        simp only [hcomp] at h
        cases hvc : validateCompanion comp (seat.deck ++ seat.commanders) with
        | error e => simp [hvc, throw, throwThe, MonadExceptOf.throw] at h
        | ok u2 =>
          simp only [hvc, pure, Except.pure, Except.ok.injEq] at h
          rw [← h, foldl_allocObject_preserves_brawl, foldl_allocObject_preserves_brawl]
          exact change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl)

private theorem materializeAllSeatsLoop_preserves_brawl (cfg : StartConfig) (g : Game) (i : Nat)
    (g' : Game) (h : materializeAllSeatsLoop cfg g i = .ok g') :
    g'.brawl = g.brawl := by
  unfold materializeAllSeatsLoop at h
  split at h
  · cases hm : materializeSeat g i cfg.seats[i] (seatTeamSize cfg.seats i) with
    | error e => rw [hm] at h; cases h
    | ok g1 =>
      rw [hm] at h
      exact (materializeAllSeatsLoop_preserves_brawl cfg g1 (i + 1) g' h).trans
        (materializeSeat_preserves_brawl hm)
  · cases h; rfl
termination_by cfg.seats.size - i

private theorem change_preserves_players_eq {g : Game} {c : EngineChange}
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (h : ∀ (g0 : Game) (evIdx? : Option Nat), (g0.applyEngineChange c evIdx?).players = g0.players) :
    (g.change c).players = g.players := by
  unfold Game.change
  rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber c none hne, applyChange_players_eq_of_step]
  exact h _ _

private theorem change_logMsg_preserves_pending (g : Game) (msg : String) :
    (g.logMsg msg).pending = g.pending := by
  unfold Game.logMsg Game.change
  rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber (.logMsg msg) none (fun _ _ _ h => by cases h)]
  exact (applyChange_players_pending_brawl_eq_of_step _ _ _).2.1

private theorem change_pending_sets_pending (g : Game) (p : Pending) :
    (g.change (.pending p)).pending = p := by
  unfold Game.change
  rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber (.pending p) none (fun _ _ _ h => by cases h)]
  exact (applyChange_players_pending_brawl_eq_of_step _ _ _).2.1

private theorem change_startingPlayer_preserves_coreInv {g : Game} (sp : PlayerId)
    (hinv : g.CoreInv) : (g.change (.startingPlayer sp)).CoreInv :=
  Game.change_trivial_coreInv hinv (fun _ _ _ h => by cases h)
    (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)

private theorem allocObject_command_players_eq (g : Game) (card : CardDef) (pid : PlayerId) :
    (g.allocObject card pid .command (isCommander := true)).1.players = g.players := by
  unfold Game.allocObject Game.change Game.applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_players_eq_of_step]
  unfold Game.applyEngineChange Game.applyObjectOrStackChange Game.applyMaterializeObject
    Game.insertIntoZoneList
  dsimp only
  exact (Game.putObject_unchanged_fields _ _).1

private theorem foldl_allocObject_command_players_eq (cards : Array CardDef) (g : Game) (pid : PlayerId) :
    (cards.foldl (fun g c => (g.allocObject c pid .command (isCommander := true)).1) g).players =
      g.players := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, allocObject_command_players_eq]

private theorem fresh_objectId_not_mem_library {g : Game} (hinv : g.CoreInv)
    {pl : Player} (hpl : pl ∈ g.players) {id : ObjectId} (hid : id ∈ pl.library) :
    (id != ⟨g.nextObjectId⟩) = true := by
  have hhas : g.HasObject id := (hinv.ownedZonesIntegrity pl hpl).1 id hid
  have hmem : ∃ o ∈ g.objects, o.id = id :=
    (Game.hasObject_iff_mem hinv.indexObjectsValid hinv.distinctIds id).mp hhas
  rcases hmem with ⟨o, hoMem, hoId⟩
  have hlt : o.id.raw < g.nextObjectId := hinv.objIdBounds o hoMem
  rw [bne_iff_ne]
  intro heq
  rw [heq] at hoId
  have hraw : o.id.raw = g.nextObjectId := congrArg ObjectId.raw hoId
  omega

private theorem allocObject_library_spec {g : Game} (card : CardDef) (pid : PlayerId)
    (hpid : pid.idx < g.players.size) (hinv : g.CoreInv) :
    let g' := (g.allocObject card pid (.library pid)).1
    g'.CoreInv ∧
    g'.players.size = g.players.size ∧
    ∀ (j : Nat) (hj : j < g.players.size) (hj' : j < g'.players.size),
      (g'.players[j]'hj').lost = (g.players[j]'hj).lost ∧
      (g'.players[j]'hj').leftTheGame = (g.players[j]'hj).leftTheGame ∧
      (g'.players[j]'hj').library.size =
        if j = pid.idx then (g.players[j]'hj).library.size + 1
        else (g.players[j]'hj).library.size := by
  dsimp only
  have hinv' : (g.allocObject card pid (.library pid)).1.CoreInv :=
    Game.allocObject_preserves_coreInv card pid (.library pid) (hinv := hinv)
  have hsz' : (g.allocObject card pid (.library pid)).1.players.size = g.players.size :=
    Game.allocObject_players_size g card pid (.library pid)
  refine ⟨hinv', hsz', fun j hj hj' => ?_⟩
  have hplEq : (g.allocObject card pid (.library pid)).1.players =
      g.players.set pid.idx
        { g.players[pid.idx]'hpid with
          library := ((g.players[pid.idx]'hpid).library.filter (· != ⟨g.nextObjectId⟩)).push ⟨g.nextObjectId⟩ }
        hpid := by
    unfold Game.allocObject Game.change Game.applyEngineEvent
    dsimp only [GameEvent.change]
    rw [applyChange_players_eq_of_step]
    unfold Game.applyEngineChange Game.applyObjectOrStackChange Game.applyMaterializeObject
      Game.insertIntoZoneList Game.modifyPlayer
    dsimp only
    generalize hputEq : Game.putObject _ _ = gPut
    have hputPlayers : gPut.players = g.players := by
      rw [← hputEq]
      exact (Game.putObject_unchanged_fields _ _).1
    have hlt : pid.idx < gPut.players.size := by rw [hputPlayers]; exact hpid
    simp only [hlt, ↓reduceDIte]
    apply Array.ext
    · simp [hputPlayers]
    · intro k hk1 hk2
      by_cases hkp : k = pid.idx
      · subst hkp
        simp only [Array.getElem_set_self]
        have hget : gPut.players[pid.idx]'hlt = g.players[pid.idx]'hpid := by simp [hputPlayers]
        simp [hget]
      · have hk : k < g.players.size := by simpa using hk2
        have hkPut : k < gPut.players.size := by rw [hputPlayers]; exact hk
        rw [Array.getElem_set_ne (h := Ne.symm hkp) (pj := hkPut),
            Array.getElem_set_ne (h := Ne.symm hkp) (pj := hk)]
        simp [hputPlayers]
  have hfilt : (g.players[pid.idx]'hpid).library.filter (· != ⟨g.nextObjectId⟩) =
      (g.players[pid.idx]'hpid).library :=
    array_filter_eq_self_of_forall _ _ (fun id hid =>
      fresh_objectId_not_mem_library hinv (Array.getElem_mem hpid) hid)
  have hget' : ((g.allocObject card pid (.library pid)).1.players[j]'hj') =
      (g.players.set pid.idx
        { g.players[pid.idx]'hpid with
          library := (g.players[pid.idx]'hpid).library.push ⟨g.nextObjectId⟩ }
        hpid)[j]'(by simp [hj]) := by
    simp [hplEq, hfilt]
  rw [hget']
  by_cases hjp : j = pid.idx
  · subst hjp
    simp
  · rw [Array.getElem_set_ne (h := Ne.symm hjp) (pj := hj)]
    simp [hjp]

private theorem foldl_allocObject_library_spec (cards : Array CardDef) (g : Game) (pid : PlayerId)
    (hpid : pid.idx < g.players.size) (hinv : g.CoreInv) :
    let g' := cards.foldl (fun g c => (g.allocObject c pid (.library pid)).1) g
    g'.CoreInv ∧
    g'.players.size = g.players.size ∧
    ∀ (j : Nat) (hj : j < g.players.size) (hj' : j < g'.players.size),
      (g'.players[j]'hj').lost = (g.players[j]'hj).lost ∧
      (g'.players[j]'hj').leftTheGame = (g.players[j]'hj).leftTheGame ∧
      (g'.players[j]'hj').library.size =
        if j = pid.idx then (g.players[j]'hj).library.size + cards.size
        else (g.players[j]'hj).library.size := by
  dsimp only
  rw [← Array.foldl_toList]
  have hlen : cards.size = cards.toList.length := rfl
  rw [hlen]
  induction cards.toList generalizing g with
  | nil =>
    exact ⟨hinv, rfl, fun j hj hj' => by simp⟩
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have ⟨hinv1, hsz1, hstep1⟩ := allocObject_library_spec c pid hpid hinv
    have hpid1 : pid.idx < (g.allocObject c pid (.library pid)).1.players.size := by
      rw [hsz1]; exact hpid
    have ⟨hinv2, hsz2, hstep2⟩ := ih (g.allocObject c pid (.library pid)).1 hpid1 hinv1
    refine ⟨hinv2, hsz2.trans hsz1, fun j hj hj' => ?_⟩
    have hj1 : j < (g.allocObject c pid (.library pid)).1.players.size := by rw [hsz1]; exact hj
    rcases hstep1 j hj hj1 with ⟨hl1, hlg1, hlib1⟩
    rcases hstep2 j hj1 hj' with ⟨hl2, hlg2, hlib2⟩
    refine ⟨hl2.trans hl1, hlg2.trans hlg1, ?_⟩
    rw [hlib2, hlib1]
    split <;> omega

private theorem materializeSeat_players_live_and_libs {g g' : Game} {seatIdx : Nat}
    {seat : Seat} {teamSize : Nat} (hidx : seatIdx = g.players.size) (hinv : g.CoreInv)
    (hprev : ∀ (j : Nat) (hj : j < g.players.size),
      (g.players[j]'hj).lost = false ∧
      (g.players[j]'hj).leftTheGame = false ∧
      2 ≤ (g.players[j]'hj).library.size)
    (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.players.size = g.players.size + 1 ∧
    ∀ (j : Nat) (hj' : j < g'.players.size),
      (g'.players[j]'hj').lost = false ∧
      (g'.players[j]'hj').leftTheGame = false ∧
      2 ≤ (g'.players[j]'hj').library.size := by
  have hdeck : DeckValid g.format seat.deck := materializeSeat_ok_deckValid h
  have hdeckGe : 2 ≤ seat.deck.size := by
    have hmin := hdeck.1
    cases hfmt : g.format <;> rw [hfmt] at hmin <;> simp [Format.minDeckSize] at hmin <;> omega
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e => simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv] at h
      have hbody : ∃ pl : Player,
          pl.id = ⟨seatIdx⟩ ∧ pl.lost = false ∧ pl.leftTheGame = false ∧
          pl.library = #[] ∧ pl.hand = #[] ∧ pl.graveyard = #[] ∧
          g' = seat.commanders.foldl
            (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
            (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1)
              (g.change (.addPlayer pl))) := by
        cases hcomp : seat.companion with
        | none =>
          simp only [hcomp, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, h.symm⟩
        | some comp =>
          simp only [hcomp] at h
          cases hvc : validateCompanion comp (seat.deck ++ seat.commanders) with
          | error e => simp [hvc, throw, throwThe, MonadExceptOf.throw] at h
          | ok u2 =>
            simp only [hvc, pure, Except.pure, Except.ok.injEq] at h
            exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, h.symm⟩
      rcases hbody with ⟨pl, hid, hlost, hleft, hlib, hhand, hgy, rfl⟩
      let g1 := g.change (.addPlayer pl)
      have hg1_players : g1.players = g.players.push pl := by
        dsimp only [g1]
        unfold Game.change
        rw [Game.applyEngineEvent_of_ne_materialize g g.turnNumber (.addPlayer pl) none (fun _ _ _ h => by cases h),
            applyChange_players_eq_of_step]
        rfl
      have hg1_sz : g1.players.size = g.players.size + 1 := by simp [hg1_players]
      have hg1_inv : g1.CoreInv :=
        Game.change_addPlayer_preserves_coreInv pl (by rw [hid]; exact hidx) hlib hhand hgy hinv
      have hpid : (⟨seatIdx⟩ : PlayerId).idx < g1.players.size := by
        dsimp only; rw [hg1_sz, hidx]; omega
      have ⟨_, hsz2, hspec2⟩ := foldl_allocObject_library_spec seat.deck g1 ⟨seatIdx⟩ hpid hg1_inv
      have hcmdPlayers :
          (seat.commanders.foldl
            (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
            (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1)).players =
          (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players :=
        foldl_allocObject_command_players_eq seat.commanders _ ⟨seatIdx⟩
      refine ⟨by rw [hcmdPlayers, hsz2, hg1_sz], fun j hj' => ?_⟩
      have hj2 : j < (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players.size := by
        rw [← hcmdPlayers]; exact hj'
      have hj1 : j < g1.players.size := by rw [← hsz2]; exact hj2
      have hgetCmd :
          ((seat.commanders.foldl
            (fun g cmd => (g.allocObject cmd ⟨seatIdx⟩ .command (isCommander := true)).1)
            (seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1)).players[j]'hj') =
          ((seat.deck.foldl (fun g card => (g.allocObject card ⟨seatIdx⟩ (.library ⟨seatIdx⟩)).1) g1).players[j]'hj2) := by
        simp [hcmdPlayers]
      rw [hgetCmd]
      rcases hspec2 j hj1 hj2 with ⟨hl2, hlg2, hlib2⟩
      rw [hl2, hlg2, hlib2]
      have hget1 : g1.players[j]'hj1 = (g.players.push pl)[j]'(by rw [← hg1_players]; exact hj1) := by
        simp [hg1_players]
      rw [hget1]
      by_cases hlt : j < g.players.size
      · rw [Array.getElem_push_lt hlt]
        have hne : j ≠ seatIdx := by omega
        simp only [hne, ↓reduceIte]
        exact hprev j hlt
      · have heq : j = g.players.size := by rw [hg1_sz] at hj1; omega
        have hjeq : j = seatIdx := by omega
        subst heq
        rw [Array.getElem_push_eq]
        refine ⟨hlost, hleft, ?_⟩
        simp only [hjeq, ↓reduceIte, hlib, Array.size_empty, Nat.zero_add]
        exact hdeckGe

private theorem materializeAllSeatsLoop_live_and_libs (cfg : StartConfig) (g : Game) (i : Nat)
    (g' : Game) (hsz : g.players.size = i) (hinv : g.CoreInv)
    (hprev : ∀ (j : Nat) (hj : j < g.players.size),
      (g.players[j]'hj).lost = false ∧
      (g.players[j]'hj).leftTheGame = false ∧
      2 ≤ (g.players[j]'hj).library.size)
    (h : materializeAllSeatsLoop cfg g i = .ok g') :
    ∀ (j : Nat) (hj' : j < g'.players.size),
      (g'.players[j]'hj').lost = false ∧
      (g'.players[j]'hj').leftTheGame = false ∧
      2 ≤ (g'.players[j]'hj').library.size := by
  unfold materializeAllSeatsLoop at h
  split at h
  · rename_i hi
    cases hm : materializeSeat g i cfg.seats[i] (seatTeamSize cfg.seats i) with
    | error e => rw [hm] at h; cases h
    | ok g1 =>
      rw [hm] at h
      have ⟨hsz1, hlive1⟩ := materializeSeat_players_live_and_libs hsz.symm hinv hprev hm
      have hinv1 := materializeSeat_preserves_coreInv hsz.symm hinv hm
      exact materializeAllSeatsLoop_live_and_libs cfg g1 (i + 1) g' (by omega) hinv1 hlive1 h
  · cases h
    exact hprev
termination_by cfg.seats.size - i

private theorem continueOpeningShuffles_first_seat_pauses {g : Game} {drain : Game.TrampolineDrain}
    (hpos : 0 < g.players.size)
    (h0 : (g.players[0]'hpos).lost = false ∧
          (g.players[0]'hpos).leftTheGame = false ∧
          2 ≤ (g.players[0]'hpos).library.size)
    (hinv : g.CoreInv) :
    let gOut := g.continueOpeningShufflesWith drain 0
    gOut.CoreInv ∧ gOut.players.size = g.players.size ∧ gOut.brawl = g.brawl := by
  dsimp only
  unfold Game.continueOpeningShufflesWith
  have hfuel : g.players.size - 0 + 1 = g.players.size + 1 := by omega
  rw [hfuel]
  unfold Game.continueOpeningShufflesFuelWith
  have hnotGe : ¬(0 ≥ g.players.size) := by omega
  simp only [hnotGe, ↓reduceIte]
  have hstill : g.stillInGame ⟨0⟩ = true := by
    unfold Game.stillInGame Game.HasPlayer Game.playerOf
    simp [hpos, h0.1, h0.2.1]
  simp only [hstill, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  let g1 := g.change (.pregameRandom (.openingShuffles 1))
  have hg1_players : g1.players = g.players :=
    change_preserves_players_eq (c := .pregameRandom (.openingShuffles 1))
      (fun _ _ _ h => by cases h) (fun _ _ => rfl)
  have hg1_brawl : g1.brawl = g.brawl :=
    change_preserves_brawl (c := .pregameRandom (.openingShuffles 1))
      (fun _ _ _ h => by cases h) (fun _ _ => rfl)
  have hg1_inv : g1.CoreInv := Game.change_pregameRandom_preserves_coreInv _ hinv
  have hg1_pos : 0 < g1.players.size := by rw [hg1_players]; exact hpos
  have hg1_0 : g1.players[0]'hg1_pos = g.players[0]'hpos := by simp [hg1_players]
  have hg1_still : g1.stillInGame ⟨0⟩ = true := by
    unfold Game.stillInGame Game.HasPlayer Game.playerOf
    simp [hg1_pos, hg1_0, h0.1, h0.2.1]
  have hg1_find : g1.findPlayer? ⟨0⟩ = some (g.players[0]'hpos) := by
    unfold Game.findPlayer? Game.HasPlayer Game.playerOf
    simp only [hg1_pos, ↓reduceDIte, hg1_0]
  have hshuf : g1.shuffleLibrary ⟨0⟩ =
      (g1.change (.pending (.resolveRandom (.shuffleLibrary ⟨0⟩)))).logMsg
        s!"{(g.players[0]'hpos).name} shuffles their library" := by
    unfold Game.shuffleLibrary
    simp only [hg1_still, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hg1_find]
    have hnotLe : ¬((g.players[0]'hpos).library.size ≤ 1) := by omega
    simp [hnotLe]
  have hpend : (g1.shuffleLibrary ⟨0⟩).pendingRandom? = some (.shuffleLibrary ⟨0⟩) := by
    rw [hshuf]
    unfold Game.pendingRandom?
    rw [change_logMsg_preserves_pending, change_pending_sets_pending]
  change (match (g1.shuffleLibrary ⟨0⟩).pendingRandom? with
          | some _ => g1.shuffleLibrary ⟨0⟩
          | none => _).CoreInv ∧
         (match (g1.shuffleLibrary ⟨0⟩).pendingRandom? with
          | some _ => g1.shuffleLibrary ⟨0⟩
          | none => _).players.size = g.players.size ∧
         (match (g1.shuffleLibrary ⟨0⟩).pendingRandom? with
          | some _ => g1.shuffleLibrary ⟨0⟩
          | none => _).brawl = g.brawl
  rw [hpend]
  dsimp only
  rw [hshuf]
  refine ⟨Game.logMsg_preserves_coreInv _ (Game.change_pending_preserves_coreInv _ hg1_inv), ?_, ?_⟩
  · unfold Game.logMsg
    rw [Game.change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
        Game.change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
        hg1_players]
  · unfold Game.logMsg
    rw [change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
        change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
        hg1_brawl]

/-- CR 100.1 / 100.1a–b: For **any** deterministic no-random start
(`cfg.norandom = true`, regardless of whether `cfg.startingPlayer` is `none` or
`some i`), `Start.startWithRng` produces a game satisfying full `CoreInv`,
exact seat count `g.players.size = cfg.seats.size ≥ 2`, exact CR 100.1a–b
classification `g.isMultiplayer = decide (cfg.seats.size > 2)`, `g.brawl = cfg.brawl`,
non-zero RNG state, and `DeckValid` for every seat. -/
theorem startWithRng_norandom_ok_scope (cfg : StartConfig) (g : Game) (rng : Rng)
    (hnorand : cfg.norandom = true)
    (h : startWithRng cfg = .ok (g, rng)) :
    g.CoreInv ∧
    g.players.size = cfg.seats.size ∧
    2 ≤ g.players.size ∧
    g.isMultiplayer = decide (cfg.seats.size > 2) ∧
    g.brawl = cfg.brawl ∧
    rng.state ≠ 0 ∧
    ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck := by
  have hrng := startWithRng_ok_rng_ne_zero cfg g rng h
  unfold startWithRng at h
  by_cases hlt : cfg.seats.size < 2
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
    have hg0_inv : g0.CoreInv :=
      Game.change_brawl_preserves_coreInv cfg.brawl
        (Game.change_format_preserves_coreInv cfg.format Game.empty_coreInv)
    have hg0_sz : g0.players.size = 0 := by
      dsimp only [g0]
      rw [Game.changes_players_size_of_no_addPlayer]
      · rfl
      · intro c hc pl
        simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact fun h => by cases h
    have hg0_fmt : g0.format = cfg.format := by
      dsimp only [g0, Game.changes]
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = cfg.format
      unfold Game.change
      rw [Game.applyEngineEvent_of_ne_materialize _ _ (.brawl _) none (fun _ _ _ h => by cases h),
          Game.applyEngineEvent_of_ne_materialize _ _ (.format _) none (fun _ _ _ h => by cases h)]
      rfl
    have hg0_brawl : g0.brawl = cfg.brawl := by
      dsimp only [g0, Game.changes]
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).brawl = cfg.brawl
      unfold Game.change
      rw [Game.applyEngineEvent_of_ne_materialize _ _ (.brawl _) none (fun _ _ _ h => by cases h),
          applyChange_brawl_eq_of_step]
      rfl
    cases hm : materializeAllSeats cfg g0 with
    | error e => rw [hm] at h; cases h
    | ok gMat =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      have ⟨hinvMat, hszMat, _, hdecks⟩ := materializeAllSeats_ok_inv cfg g0 gMat hg0_sz hg0_inv hm
      have hbrawlMat : gMat.brawl = cfg.brawl :=
        (materializeAllSeatsLoop_preserves_brawl cfg g0 0 gMat hm).trans hg0_brawl
      have hgEq : g = (startAfterSeats cfg gMat).1 := by
        simpa using (congrArg Prod.fst h).symm
      rw [hgEq]
      cases hsp : cfg.startingPlayer with
      | none =>
        unfold startAfterSeats
        simp only [hsp, hnorand, ↓reduceIte]
        let g1 := gMat.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
        let g2 := g1.change (.pending (.resolveRandom (.chooseIndex g1.players.size)))
        let g3 := g2.change (.pregameRandom (.setStartingPlayer 0))
        let g4 := g3.logMsg
          "Choose who takes the first turn (CR 103.1); the engine will not roll"
        change g4.CoreInv ∧ g4.players.size = cfg.seats.size ∧ 2 ≤ g4.players.size ∧
          g4.isMultiplayer = decide (cfg.seats.size > 2) ∧ g4.brawl = cfg.brawl ∧
          rng.state ≠ 0 ∧ ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck
        have hg4_sz : g4.players.size = cfg.seats.size := by
          dsimp only [g4, g3, g2, g1, Game.logMsg]
          rw [Game.change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
              Game.change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
              Game.change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
              Game.change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h), hszMat]
        have hg4_brawl : g4.brawl = cfg.brawl := by
          dsimp only [g4, g3, g2, g1, Game.logMsg]
          rw [change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl), hbrawlMat]
        refine ⟨Game.logMsg_preserves_coreInv _
            (Game.change_pregameRandom_preserves_coreInv _
              (Game.change_pending_preserves_coreInv _
                (Game.logMsg_preserves_coreInv _ hinvMat))),
          hg4_sz, by omega, by rw [Game.isMultiplayer_eq_decide, hg4_sz], hg4_brawl, hrng,
          hg0_fmt ▸ hdecks⟩
      | some i =>
        have hliveMat := materializeAllSeatsLoop_live_and_libs cfg g0 0 gMat hg0_sz hg0_inv
          (fun j hj => by omega) hm
        unfold startAfterSeats
        simp only [hsp, hnorand, ↓reduceIte]
        let startIdx := i % gMat.players.size
        let sp : PlayerId := ((gMat.teamMembers ⟨startIdx⟩).find? gMat.stillInGame).getD ⟨startIdx⟩
        let g1a := gMat.changes #[.startingPlayer sp, .priority sp]
        let g1b := g1a.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
        let g1 := g1b.logMsg s!"Starting player: {g1b.playerName sp}"
        have hg1_players : g1.players = gMat.players := by
          dsimp only [g1, g1b, g1a, Game.changes, Game.logMsg]
          change ((((gMat.change (.startingPlayer sp)).change (.priority sp)).change (.logMsg _)).change (.logMsg _)).players = gMat.players
          rw [change_preserves_players_eq (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_players_eq (fun _ _ _ h => by cases h) (fun _ _ => rfl)]
        have hg1_brawl : g1.brawl = cfg.brawl := by
          dsimp only [g1, g1b, g1a, Game.changes, Game.logMsg]
          change ((((gMat.change (.startingPlayer sp)).change (.priority sp)).change (.logMsg _)).change (.logMsg _)).brawl = cfg.brawl
          rw [change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl),
              change_preserves_brawl (fun _ _ _ h => by cases h) (fun _ _ => rfl), hbrawlMat]
        have hg1_inv : g1.CoreInv := by
          dsimp only [g1, g1b, g1a, Game.changes]
          exact Game.logMsg_preserves_coreInv _
            (Game.logMsg_preserves_coreInv _
              (Game.change_priority_preserves_coreInv _
                (change_startingPlayer_preserves_coreInv _ hinvMat)))
        have hg1_pos : 0 < g1.players.size := by rw [hg1_players, hszMat]; omega
        have hMat_pos : 0 < gMat.players.size := by rw [hszMat]; omega
        have h0 : (g1.players[0]'hg1_pos).lost = false ∧
            (g1.players[0]'hg1_pos).leftTheGame = false ∧
            2 ≤ (g1.players[0]'hg1_pos).library.size := by
          have hget : g1.players[0]'hg1_pos = gMat.players[0]'hMat_pos := by simp [hg1_players]
          rw [hget]
          exact hliveMat 0 hMat_pos
        change (g1.continueOpeningShuffles 0).CoreInv ∧
          (g1.continueOpeningShuffles 0).players.size = cfg.seats.size ∧
          2 ≤ (g1.continueOpeningShuffles 0).players.size ∧
          (g1.continueOpeningShuffles 0).isMultiplayer = decide (cfg.seats.size > 2) ∧
          (g1.continueOpeningShuffles 0).brawl = cfg.brawl ∧
          rng.state ≠ 0 ∧ ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck
        unfold Game.continueOpeningShuffles
        have ⟨hinvOut, hszOut, hbrawlOut⟩ :=
          continueOpeningShuffles_first_seat_pauses (drain := Game.trampolineDrain) hg1_pos h0 hg1_inv
        have hszFinal : (g1.continueOpeningShufflesWith Game.trampolineDrain 0).players.size = cfg.seats.size := by
          rw [hszOut, hg1_players, hszMat]
        exact ⟨hinvOut, hszFinal, by omega,
          by rw [Game.isMultiplayer_eq_decide, hszFinal], hbrawlOut.trans hg1_brawl,
          hrng, hg0_fmt ▸ hdecks⟩

/-- CR 100.1a: A deterministic no-random game begun with two seats is a
two-player game (`players.size = 2`, `isMultiplayer = false`). -/
theorem startWithRng_norandom_two_player (cfg : StartConfig) (g : Game) (rng : Rng)
    (hnorand : cfg.norandom = true) (h2 : cfg.seats.size = 2)
    (h : startWithRng cfg = .ok (g, rng)) :
    g.CoreInv ∧ g.players.size = 2 ∧ g.isMultiplayer = false ∧ g.brawl = cfg.brawl := by
  have ⟨hinv, hsz, _, hmp, hbrawl, _, _⟩ := startWithRng_norandom_ok_scope cfg g rng hnorand h
  rw [h2] at hsz hmp
  exact ⟨hinv, hsz, hmp, hbrawl⟩

/-- CR 100.1b: A deterministic no-random game begun with more than two seats is a
multiplayer game (`players.size = cfg.seats.size ≥ 3`, `isMultiplayer = true`). -/
theorem startWithRng_norandom_multiplayer (cfg : StartConfig) (g : Game) (rng : Rng)
    (hnorand : cfg.norandom = true) (hgt : cfg.seats.size > 2)
    (h : startWithRng cfg = .ok (g, rng)) :
    g.CoreInv ∧ g.players.size = cfg.seats.size ∧ g.isMultiplayer = true := by
  have ⟨hinv, hsz, _, hmp, _, _, _⟩ := startWithRng_norandom_ok_scope cfg g rng hnorand h
  exact ⟨hinv, hsz, by rw [hmp]; exact decide_eq_true hgt⟩

theorem start_norandom_two_player (cfg : StartConfig) (g : Game)
    (hnorand : cfg.norandom = true) (h2 : cfg.seats.size = 2)
    (h : start cfg = .ok g) :
    g.CoreInv ∧ g.players.size = 2 ∧ g.isMultiplayer = false := by
  unfold start at h
  cases hs : startWithRng cfg with
  | error e => rw [hs] at h; cases h
  | ok res =>
    rw [hs] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    have ⟨hinv, hsz, hmp, _⟩ := startWithRng_norandom_two_player cfg res.1 res.2 hnorand h2 hs
    exact ⟨hinv, hsz, hmp⟩

theorem start_norandom_multiplayer (cfg : StartConfig) (g : Game)
    (hnorand : cfg.norandom = true) (hgt : cfg.seats.size > 2)
    (h : start cfg = .ok g) :
    g.CoreInv ∧ g.players.size = cfg.seats.size ∧ g.isMultiplayer = true := by
  unfold start at h
  cases hs : startWithRng cfg with
  | error e => rw [hs] at h; cases h
  | ok res =>
    rw [hs] at h
    simp only [Functor.map, Except.map, Except.ok.injEq] at h
    subst h
    exact startWithRng_norandom_multiplayer cfg res.1 res.2 hnorand hgt hs

end Start

/-! ## Section 3B: Player Departure, Game End & Deterministic Replay Persistence (CR 100.1a–b / 104.5 / 800.4a) -/

namespace Game

/-- CR 100.1a–b / 104.3 / 800.4a: Marking a player as having lost preserves
`g.players.size` and `g.isMultiplayer`. -/
theorem applyChange_playerLost_preserves_isMultiplayer (g : Game) (p : PlayerId)
    (reason : LossReason) (evIdx? : Option Nat := none) :
    (g.applyChange (.rules (.player (.lost p reason))) evIdx?).players.size = g.players.size ∧
    (g.applyChange (.rules (.player (.lost p reason))) evIdx?).isMultiplayer = g.isMultiplayer :=
  ⟨applyChange_rules_players_size g _ evIdx?, applyChange_rules_isMultiplayer g _ evIdx?⟩

/-- CR 100.1b / 104.5 / 800.4a: A player leaving the game preserves
`g.players.size` and `g.isMultiplayer` — a game that began with more than two
players remains a multiplayer game even after players depart. -/
theorem applyChange_leftGame_preserves_isMultiplayer (g : Game) (p : PlayerId)
    (evIdx? : Option Nat := none) :
    (g.applyChange (.rules (.player (.leftGame p))) evIdx?).players.size = g.players.size ∧
    (g.applyChange (.rules (.player (.leftGame p))) evIdx?).isMultiplayer = g.isMultiplayer :=
  ⟨applyChange_rules_players_size g _ evIdx?, applyChange_rules_isMultiplayer g _ evIdx?⟩

theorem record_leftGame_preserves_isMultiplayer (g : Game) (p : PlayerId)
    (cause : Option EventCause := none) :
    (g.record (GameEvent.playerLeftGame g.turnNumber p cause)).players.size = g.players.size ∧
    (g.record (GameEvent.playerLeftGame g.turnNumber p cause)).isMultiplayer = g.isMultiplayer := by
  unfold GameEvent.playerLeftGame
  exact ⟨record_rules_players_size g _ _ _ _, record_rules_isMultiplayer g _ _ _ _⟩

private theorem revealFaceDownForetold_players_size (g : Game) (owner? : Option PlayerId)
    (cause : EventCause) (reason : String) :
    (g.revealFaceDownForetold owner? cause reason).players.size = g.players.size := by
  unfold revealFaceDownForetold
  dsimp only
  split
  · rfl
  · rw [foldl_preserves_players_size]
    · exact foldl_preserves_players_size _ _ (fun acc o => by
        dsimp only [Game.logMsg]
        rw [change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
            change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h)]) g
    · intro acc pl
      split
      · rfl
      · exact record_rules_players_size acc _ _ _ _

private theorem revealFaceDownObjects_players_size (g : Game) (owner? : Option PlayerId)
    (cause : EventCause) (reason : String) :
    (g.revealFaceDownObjects owner? cause reason).players.size = g.players.size := by
  unfold revealFaceDownObjects
  dsimp only
  split
  · rfl
  · rw [foldl_preserves_players_size]
    · exact foldl_preserves_players_size _ _ (fun acc _ => by
        dsimp only [Game.logMsg]
        exact change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h)) g
    · intro acc pl
      split
      · rfl
      · exact record_rules_players_size acc _ _ _ _

private theorem revealFaceDownAtGameEnd_players_size (g : Game) :
    g.revealFaceDownAtGameEnd.players.size = g.players.size := by
  unfold revealFaceDownAtGameEnd
  rw [revealFaceDownObjects_players_size, revealFaceDownForetold_players_size]

/-- CR 100.1a–b / 104.2a / 104.4a: `Game.decideGameIfFinished` preserves
`players.size` and `isMultiplayer` whenever it ends a game. -/
theorem decideGameIfFinished_preserves_players_size {g g' : Game}
    (h : g.decideGameIfFinished = some g') :
    g'.players.size = g.players.size := by
  unfold decideGameIfFinished at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
      dsimp only [Game.logMsg, GameEvent.gameEnded]
      rw [change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
          record_rules_players_size, revealFaceDownAtGameEnd_players_size]
    · split at h
      · split at h
        · cases h
        · cases h
          dsimp only [Game.logMsg, GameEvent.gameEnded]
          rw [change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
              record_rules_players_size, revealFaceDownAtGameEnd_players_size]
      · cases h

theorem decideGameIfFinished_preserves_isMultiplayer {g g' : Game}
    (h : g.decideGameIfFinished = some g') :
    g'.isMultiplayer = g.isMultiplayer :=
  isMultiplayer_congr_players_size (decideGameIfFinished_preserves_players_size h)

private theorem areTeammates_false_of_solo (g : Game)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none) (a b : PlayerId) :
    g.areTeammates a b = false := by
  unfold areTeammates
  have hno : g.players.any (·.teammate.isSome) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rw [Array.any_eq_true] at hany
    rcases hany with ⟨i, hi, hsome⟩
    have hnone := hsolo g.players[i] (Array.getElem_mem hi)
    simp [hnone] at hsome
  simp [hno]

/-- CR 100.1a / 104.2a: In a two-player game that is not yet over, if exactly
one player remains living, `decideGameIfFinished` ends the game with that
player as the winner while preserving `players.size = 2` and `isMultiplayer = false`. -/
theorem decideGameIfFinished_two_player_one_lost_wins (g : Game)
    (hover : g.over = false) (h2 : g.players.size = 2)
    (hliving : g.livingPlayers.size = 1) :
    ∃ g' : Game, g.decideGameIfFinished = some g' ∧
      g'.players.size = 2 ∧ g'.isMultiplayer = false := by
  have hpos : 0 < g.livingPlayers.size := by omega
  have hget0 : g.livingPlayers[0]? = some (g.livingPlayers[0]'hpos) := Array.getElem?_eq_getElem hpos
  have hallOpps : g.livingPlayers.all (fun pl => (g.livingOpponents pl.id).isEmpty) = true := by
    rw [Array.all_eq_true]
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hfilt : (g.livingOpponents (g.livingPlayers[0]'hpos).id).size = 0 := by
      unfold livingOpponents
      have hxs : g.livingPlayers.toList = [g.livingPlayers[0]'hpos] := by
        cases hl : g.livingPlayers.toList with
        | nil =>
          have : g.livingPlayers.size = 0 := by rw [← Array.length_toList, hl]; rfl
          omega
        | cons x rest =>
          cases rest with
          | nil =>
            have hx : x = g.livingPlayers[0]'hpos := by
              have h0 := Array.getElem_toList (xs := g.livingPlayers) (i := 0) (h := hpos)
              simp [hl] at h0
              exact h0
            rw [hx]
          | cons y rest' =>
            have : g.livingPlayers.size ≥ 2 := by rw [← Array.length_toList, hl]; simp
            omega
      rw [← Array.length_toList, Array.toList_filter, hxs]
      simp
    simp [Array.isEmpty, hfilt]
  have hcond : ((g.livingPlayers.size == 1 || decide (g.livingPlayers.size < g.players.size)) &&
      g.livingPlayers.all (fun pl => (g.livingOpponents pl.id).isEmpty)) = true := by
    rw [hallOpps, hliving]
    rfl
  have hne0 : (g.livingPlayers.size == 0) = false := by
    rw [hliving]; rfl
  unfold decideGameIfFinished
  simp only [hover, Bool.false_eq_true, ↓reduceIte, hne0, hcond, hget0]
  refine ⟨_, rfl, ?_, ?_⟩
  · dsimp only [Game.logMsg, GameEvent.gameEnded]
    rw [change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
        record_rules_players_size, revealFaceDownAtGameEnd_players_size, h2]
  · dsimp only [Game.logMsg, GameEvent.gameEnded]
    rw [isMultiplayer_eq_decide,
        change_players_size_of_ne_addPlayer _ _ (fun _ h => by cases h),
        record_rules_players_size, revealFaceDownAtGameEnd_players_size, h2]
    rfl

private theorem livingPlayers_distinct_ids_of_aligned (g : Game) (halign : PlayerSeatsAligned g.players)
    {i j : Nat} (hi : i < g.livingPlayers.size) (hj : j < g.livingPlayers.size) (hne : i ≠ j) :
    (g.livingPlayers[i]'hi).id ≠ (g.livingPlayers[j]'hj).id := by
  have hnd : (g.players.toList.map Player.id).Nodup := players_ids_nodup_of_aligned g halign
  have hsub : (g.livingPlayers.toList.map Player.id).Nodup := by
    unfold livingPlayers
    rw [Array.toList_filter]
    exact hnd.sublist (List.Sublist.map Player.id (List.filter_sublist))
  intro heq
  have hi' : i < (g.livingPlayers.toList.map Player.id).length := by simp [hi]
  have hj' : j < (g.livingPlayers.toList.map Player.id).length := by simp [hj]
  have hgetEq : (g.livingPlayers.toList.map Player.id)[i]'hi' =
      (g.livingPlayers.toList.map Player.id)[j]'hj' := by
    simpa using heq
  exact hne (list_nodup_getElem_inj hsub hi' hj' hgetEq)

/-- CR 100.1b / 104.5: In a solo game (no teammates) with aligned seats where
at least two players remain living (for example, a 3+-player multiplayer game
after one player leaves), `decideGameIfFinished` returns `none` so the game
continues. -/
theorem decideGameIfFinished_multiplayer_two_solo_living_continues (g : Game)
    (hover : g.over = false) (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (hliving : 2 ≤ g.livingPlayers.size) :
    g.decideGameIfFinished = none := by
  have hnotAll : g.livingPlayers.all (fun pl => (g.livingOpponents pl.id).isEmpty) = false := by
    rw [Bool.eq_false_iff]
    intro hall
    rw [Array.all_eq_true] at hall
    have h0 : 0 < g.livingPlayers.size := by omega
    have h1 : 1 < g.livingPlayers.size := by omega
    have hemp := hall 0 h0
    have hne : (g.livingPlayers[1]'h1).id ≠ (g.livingPlayers[0]'h0).id :=
      livingPlayers_distinct_ids_of_aligned g halign h1 h0 (by decide)
    have hmem : (g.livingPlayers[1]'h1) ∈ g.livingOpponents (g.livingPlayers[0]'h0).id := by
      unfold livingOpponents
      rw [Array.mem_filter]
      refine ⟨Array.getElem_mem h1, ?_⟩
      simp [bne_iff_ne, hne, areTeammates_false_of_solo g hsolo]
    have hpos : 0 < (g.livingOpponents (g.livingPlayers[0]'h0).id).size := by
      have ⟨k, hk, _⟩ := Array.mem_iff_getElem.mp hmem
      omega
    rw [Array.isEmpty_iff] at hemp
    rw [hemp] at hpos
    simp at hpos
  unfold decideGameIfFinished
  have hne0 : (g.livingPlayers.size == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  simp [hover, hne0, hnotAll]

/-- Classifier identifying `.addPlayer` setup events in a `GameEvent` journal. -/
def _root_.Mtg.Engine.GameEvent.isAddPlayer : GameEvent → Bool
  | .engine _ (.addPlayer _) _ => true
  | _ => false

theorem replayEventCore_players_size (g : Game) (e : GameEvent) :
    (g.replayEventCore e).players.size =
      g.players.size + (if e.isAddPlayer then 1 else 0) := by
  unfold replayEventCore
  cases e with
  | rules t r cause batch =>
    dsimp only [GameEvent.isAddPlayer, GameEvent.change, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    exact applyChange_rules_players_size (g.pushEvent _) r _
  | engine t c batch =>
    cases c with
    | addPlayer pl =>
      dsimp only [GameEvent.isAddPlayer, GameEvent.change, ↓reduceIte]
      rw [applyChange_players_size_eq_step]
      exact applyEngineChange_addPlayer_players_size (g.pushEvent _) pl _
    | _ =>
      dsimp only [GameEvent.isAddPlayer, GameEvent.change, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact applyChange_players_size_of_ne_addPlayer (g.pushEvent _) _ (fun _ h => by cases h) _

theorem replayEvent_players_size (g : Game) (e : GameEvent) :
    (g.replayEvent e).players.size =
      g.players.size + (if e.isAddPlayer then 1 else 0) := by
  unfold replayEvent
  dsimp only
  rw [replayEventCore_players_size]
  split
  · split
    · rfl
    · split <;> rfl
  · rfl

private theorem foldl_replayEventCore_players_size (xs : List GameEvent) (init : Game) :
    (xs.foldl Game.replayEventCore init).players.size =
      init.players.size + xs.countP GameEvent.isAddPlayer := by
  induction xs generalizing init with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.countP_cons, ih, replayEventCore_players_size]
    cases e.isAddPlayer <;> simp <;> omega

/-- CR 100.1a–b: Replaying any event stream `es` onto `init` increases
`players.size` by the exact number of `.addPlayer` events in `es`. -/
theorem replayEvents_players_size (es : Array GameEvent) (init : Game := {}) :
    (Game.replayEvents es init).players.size =
      init.players.size + es.toList.countP GameEvent.isAddPlayer := by
  unfold replayEvents
  dsimp only
  split
  · rw [← Array.foldl_toList]
    exact foldl_replayEventCore_players_size es.toList init
  · rw [← Array.foldl_toList]
    have hfold : ∀ (xs : List GameEvent) (cur : Game)
        (snaps : Array (Nat × OpenBatchSnapshot)),
        (xs.foldl (fun (st : Game × Array (Nat × OpenBatchSnapshot)) (e : GameEvent) =>
          let curIdx := st.1.events.size
          let snaps' :=
            if ((es.foldl (fun acc ev =>
              match ev with
              | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
                if acc.contains sIdx then acc else acc.push sIdx
              | _ => acc) #[]).contains curIdx && !st.2.any (·.1 == curIdx)) = true then
              st.2.push (curIdx, st.1.captureOpenBatchSnapshot)
            else st.2
          let cur' :=
            match e with
            | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
              match snaps'.find? (·.1 == sIdx) with
              | some (_, snap) => ({ st.1 with openBatch := snap }).replayEventCore e
              | none => st.1.replayEvent e
            | _ => st.1.replayEventCore e
          (cur', snaps')) (cur, snaps)).1.players.size =
          cur.players.size + xs.countP GameEvent.isAddPlayer := by
      intro xs
      induction xs with
      | nil => intro cur snaps; simp
      | cons e rest ih =>
        intro cur snaps
        simp only [List.foldl_cons, List.countP_cons, ih]
        have hstep : ∀ (snaps' : Array (Nat × OpenBatchSnapshot)),
            (match e with
            | .engine _ (.pauseBatch _ _ (some sIdx) none) _ =>
              match snaps'.find? (fun x : Nat × OpenBatchSnapshot => x.1 == sIdx) with
              | some (_, snap) => ({ cur with openBatch := snap }).replayEventCore e
              | none => cur.replayEvent e
            | _ => cur.replayEventCore e).players.size =
            cur.players.size + (if e.isAddPlayer then 1 else 0) := by
          intro snaps'
          split
          · split
            · exact replayEventCore_players_size { cur with openBatch := _ } _
            · exact replayEvent_players_size cur _
          · exact replayEventCore_players_size cur e
        rw [hstep]
        cases e.isAddPlayer <;> simp <;> omega
    exact hfold es.toList init _

/-- CR 100.1a–b: Replaying from the initial empty game classifies a game as
multiplayer if and only if more than two players were added at game start. -/
theorem replayEvents_from_empty_isMultiplayer (es : Array GameEvent) :
    (Game.replayEvents es).isMultiplayer =
      decide (es.toList.countP GameEvent.isAddPlayer > 2) := by
  rw [isMultiplayer_eq_decide, replayEvents_players_size]
  have h0 : ({} : Game).players.size = 0 := rfl
  rw [h0, Nat.zero_add]

/-- CR 100.1a–b: Replaying any post-startup event stream containing no
`.addPlayer` events preserves both `players.size` and `isMultiplayer`. -/
theorem replayEvents_no_addPlayer_preserves_isMultiplayer (es : Array GameEvent) (init : Game)
    (hno : ∀ e ∈ es, e.isAddPlayer = false) :
    (Game.replayEvents es init).players.size = init.players.size ∧
    (Game.replayEvents es init).isMultiplayer = init.isMultiplayer := by
  have hcnt : es.toList.countP GameEvent.isAddPlayer = 0 := by
    rw [List.countP_eq_zero]
    intro e he
    simp [hno e (Array.mem_toList_iff.mp he)]
  have hsz : (Game.replayEvents es init).players.size = init.players.size := by
    rw [replayEvents_players_size es init, hcnt, Nat.add_zero]
  exact ⟨hsz, isMultiplayer_congr_players_size hsz⟩

end Game

/-! ## Section 4: Downstream Two-Player vs. Multiplayer Rules (CR 100.1a–b / 103.5c / 103.8a–c / 800.6–800.7) -/

namespace Game

theorem freeFirstMulligan_iff (g : Game) :
    g.freeFirstMulligan = true ↔ g.isMultiplayer = true ∨ g.brawl = true := by
  simp [freeFirstMulligan]

/-- CR 100.1a / 103.5: Non-Brawl two-player games do not grant a free first mulligan. -/
theorem freeFirstMulligan_two_player_nonBrawl (g : Game)
    (h2 : g.players.size = 2) (hbrawl : g.brawl = false) :
    g.freeFirstMulligan = false := by
  unfold freeFirstMulligan
  rw [isMultiplayer_of_two_players g h2, hbrawl]
  rfl

/-- CR 100.1b / 103.5c / 800.6: Every multiplayer game grants a free first mulligan. -/
theorem freeFirstMulligan_multiplayer (g : Game) (hgt : g.players.size > 2) :
    g.freeFirstMulligan = true := by
  unfold freeFirstMulligan
  rw [isMultiplayer_of_gt_two_players g hgt]
  rfl

/-- CR 903.12g: Two-player Brawl games also grant a free first mulligan. -/
theorem freeFirstMulligan_two_player_brawl (g : Game) (hbrawl : g.brawl = true) :
    g.freeFirstMulligan = true := by
  unfold freeFirstMulligan
  rw [hbrawl]
  simp

theorem countedMulligans_first_two_player_nonBrawl (g : Game) (p : PlayerId) (pl : Player)
    (h2 : g.players.size = 2) (hbrawl : g.brawl = false)
    (hfind : g.findPlayer? p = some pl) (hmul : pl.mulligansTaken = 1) :
    g.countedMulligans p = 1 := by
  unfold countedMulligans
  rw [freeFirstMulligan_two_player_nonBrawl g h2 hbrawl, hfind]
  simp [hmul]

theorem countedMulligans_first_multiplayer (g : Game) (p : PlayerId) (pl : Player)
    (hgt : g.players.size > 2)
    (hfind : g.findPlayer? p = some pl) (hmul : pl.mulligansTaken = 1) :
    g.countedMulligans p = 0 := by
  unfold countedMulligans
  rw [freeFirstMulligan_multiplayer g hgt, hfind]
  simp [hmul]

theorem countedMulligans_multiplayer_eq_pred (g : Game) (p : PlayerId) (pl : Player)
    (hgt : g.players.size > 2) (hfind : g.findPlayer? p = some pl) :
    g.countedMulligans p = pl.mulligansTaken - 1 := by
  unfold countedMulligans
  rw [freeFirstMulligan_multiplayer g hgt, hfind]
  rfl

private theorem foldl_solo_teamReps_size (g : Game)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (xs : List Player) (reps : Array PlayerId)
    (hnd : (xs.map Player.id).Nodup)
    (hdisj : ∀ pl ∈ xs, pl.id ∉ reps) :
    (xs.foldl (fun (acc : Array PlayerId) (pl : Player) =>
      if acc.any (fun r => r == pl.id || g.areTeammates r pl.id) then acc
      else acc.push pl.id) reps).size = reps.size + xs.length := by
  induction xs generalizing reps with
  | nil => simp
  | cons pl rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnotMem : pl.id ∉ reps := hdisj pl List.mem_cons_self
    have hany : reps.any (fun r => r == pl.id || g.areTeammates r pl.id) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      rw [Array.any_eq_true] at htrue
      rcases htrue with ⟨k, hk, hkcond⟩
      rw [areTeammates_false_of_solo g hsolo] at hkcond
      simp only [Bool.or_false, beq_iff_eq] at hkcond
      exact hnotMem (hkcond ▸ Array.getElem_mem hk)
    simp only [hany, Bool.false_eq_true, ↓reduceIte]
    have hdisj' : ∀ q ∈ rest, q.id ∉ reps.push pl.id := by
      intro q hq hmem
      rcases Array.mem_push.mp hmem with hIn | heq
      · exact hdisj q (List.mem_cons_of_mem pl hq) hIn
      · exact hnd.1 (heq ▸ List.mem_map_of_mem hq)
    rw [ih (reps.push pl.id) hnd.2 hdisj', Array.size_push]
    omega

private theorem solo_teamCount_eq_players_size (g : Game)
    (halign : PlayerSeatsAligned g.players) (hsolo : ∀ pl ∈ g.players, pl.teammate = none) :
    (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = g.players.size := by
  have hnd : (g.players.toList.map Player.id).Nodup := players_ids_nodup_of_aligned g halign
  rw [← Array.foldl_toList, foldl_solo_teamReps_size g hsolo g.players.toList #[] hnd (by simp)]
  simp

/-- CR 100.1a / 103.8a: In a solo two-player game, the starting player skips
the draw step of their first turn (outside an extra beginning phase). -/
theorem skipsFirstDraw_two_player_solo_firstTurn (g : Game)
    (halign : PlayerSeatsAligned g.players) (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (h2 : g.players.size = 2) (hnoExtra : g.inExtraBeginningPhase = false)
    (hnoCombatExtra : g.inCombatExtraBeginningPhase = false)
    (hact : g.activePlayer = g.startingPlayer) (hfirst : g.isFirstTurn = true) :
    g.skipsFirstDraw = true := by
  have htc : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = 2 := by
    rw [solo_teamCount_eq_players_size g halign hsolo, h2]
  unfold skipsFirstDraw
  simp only [hnoExtra, hnoCombatExtra, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [dite_eq_left htc]
  simp only [h2, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hact, hfirst, beq_self_eq_true]

/-- CR 100.1a / 103.8a: In a solo two-player game, the non-starting player does
not skip their first draw step. -/
theorem skipsFirstDraw_two_player_solo_nonStarting (g : Game)
    (halign : PlayerSeatsAligned g.players) (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (h2 : g.players.size = 2) (hne : g.activePlayer ≠ g.startingPlayer) :
    g.skipsFirstDraw = false := by
  have htc : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size = 2 := by
    rw [solo_teamCount_eq_players_size g halign hsolo, h2]
  unfold skipsFirstDraw
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_left htc]
    have hbeq : (g.activePlayer == g.startingPlayer) = false := beq_false_of_ne hne
    simp [h2, hbeq, areTeammates_false_of_solo g hsolo]
  · rfl
  · rfl
  · rfl

/-- CR 100.1b / 103.8c / 800.7: In any solo multiplayer game (`players.size > 2`
with no teammates), no player skips the draw step of their first turn. -/
theorem skipsFirstDraw_multiplayer_solo_false (g : Game)
    (halign : PlayerSeatsAligned g.players) (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (hgt : g.players.size > 2) :
    g.skipsFirstDraw = false := by
  have hne : (g.players.foldl (fun (reps : Array PlayerId) (pl : Player) =>
      if reps.any (fun r => r == pl.id || g.areTeammates r pl.id) then reps
      else reps.push pl.id) #[]).size ≠ 2 := by
    rw [solo_teamCount_eq_players_size g halign hsolo]
    omega
  unfold skipsFirstDraw
  cases g.inExtraBeginningPhase <;> cases g.inCombatExtraBeginningPhase
  · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [dite_eq_right hne]
  · rfl
  · rfl
  · rfl

private theorem list_filter_ne_idx_length {xs : List Player} (hnd : (xs.map Player.id).Nodup)
    {p : PlayerId} (hmem : p ∈ xs.map Player.id) :
    (xs.filter (fun pl => pl.id != p)).length = xs.length - 1 := by
  induction xs with
  | nil => simp at hmem
  | cons pl rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, List.mem_cons] at hmem
    simp only [List.filter_cons, List.length_cons]
    rcases hmem with rfl | hrest
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hall : rest.filter (fun q => q.id != pl.id) = rest := by
        apply List.filter_eq_self.mpr
        intro q hq
        rw [bne_iff_ne]
        intro heq
        exact hnd.1 (heq ▸ List.mem_map_of_mem hq)
      rw [hall]
      omega
    · have hne : pl.id ≠ p := fun heq => hnd.1 (heq ▸ hrest)
      have hbne : (pl.id != p) = true := bne_iff_ne.mpr hne
      simp only [hbne, ↓reduceIte, List.length_cons, ih hnd.2 hrest]
      have hpos : 0 < rest.length := by
        cases rest with
        | nil => simp at hrest
        | cons _ _ => simp
      omega

/-- CR 100.1a–b / 102.2: In a solo game with aligned seats where all players are
still in the game, each player has exactly `g.players.size - 1` living opponents. -/
theorem livingOpponents_solo_size (g : Game) (p : PlayerId)
    (hp : p.idx < g.players.size) (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (hallLive : ∀ pl ∈ g.players, pl.lost = false ∧ pl.leftTheGame = false) :
    (g.livingOpponents p).size = g.players.size - 1 := by
  have hliv : g.livingPlayers = g.players := by
    unfold livingPlayers
    exact array_filter_eq_self_of_forall g.players _ (fun pl hpl => by
      have ⟨hl, hlg⟩ := hallLive pl hpl
      simp [hl, hlg])
  have hnd : (g.players.toList.map Player.id).Nodup := players_ids_nodup_of_aligned g halign
  have hmem : p ∈ g.players.toList.map Player.id := by
    have hid : (g.players[p.idx]'hp).id = p := by
      have ha : (g.players[p.idx]'hp).id.idx = p.idx := halign p.idx hp
      cases hpId : (g.players[p.idx]'hp).id with
      | mk n =>
        cases p with
        | mk m =>
          simp only [hpId] at ha
          exact congrArg PlayerId.mk ha
    rw [← hid]
    exact List.mem_map_of_mem (Array.mem_toList_iff.mpr (Array.getElem_mem hp))
  unfold livingOpponents
  rw [hliv, ← Array.length_toList, Array.toList_filter]
  have hcongr : (fun pl : Player => pl.id != p && !g.areTeammates p pl.id) =
      (fun pl : Player => pl.id != p) := by
    funext pl
    rw [areTeammates_false_of_solo g hsolo]
    simp
  rw [hcongr]
  exact list_filter_ne_idx_length hnd hmem

/-- CR 100.1a / 102.2: In a fresh solo two-player game, each player has exactly 1 opponent. -/
theorem livingOpponents_two_player_solo_size (g : Game) (p : PlayerId)
    (h2 : g.players.size = 2) (hp : p.idx < 2) (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (hallLive : ∀ pl ∈ g.players, pl.lost = false ∧ pl.leftTheGame = false) :
    (g.livingOpponents p).size = 1 := by
  rw [livingOpponents_solo_size g p (by omega) halign hsolo hallLive, h2]

/-- CR 100.1b: In a fresh solo multiplayer game, each player has at least 2 opponents. -/
theorem livingOpponents_multiplayer_solo_ge_two (g : Game) (p : PlayerId)
    (hgt : g.players.size > 2) (hp : p.idx < g.players.size) (halign : PlayerSeatsAligned g.players)
    (hsolo : ∀ pl ∈ g.players, pl.teammate = none)
    (hallLive : ∀ pl ∈ g.players, pl.lost = false ∧ pl.leftTheGame = false) :
    2 ≤ (g.livingOpponents p).size := by
  rw [livingOpponents_solo_size g p hp halign hsolo hallLive]
  omega

end Game

/-! ## Section 5: Demo CLI Two-Player & Multiplayer Scope (`Mtg/Demo/Cli.lean`, CR 100.1 / 100.1a–b) -/

namespace Proofs.RulesTwoPlayerMultiplayer

theorem defaultDemoPlayers_size : defaultDemoPlayers.size = 2 := rfl

theorem elspethJace_size : elspethJace.size = 2 := rfl

theorem elspethJaceLiliana_size : elspethJaceLiliana.size = 3 := rfl

theorem playersFromFlags_empty_ok :
    playersFromFlags #[] #[] = .ok defaultDemoPlayers := rfl

theorem playersFromFlags_mismatched_error (names : Array String) (decks : Array DemoDeck)
    (hne : names.size ≠ decks.size) :
    (playersFromFlags names decks).isOk = false := by
  unfold playersFromFlags
  have hnotBoth : (names.isEmpty && decks.isEmpty) = false := by
    cases h1 : names.isEmpty
    · rfl
    · cases h2 : decks.isEmpty
      · rfl
      · rw [Array.isEmpty_iff] at h1 h2
        rw [h1, h2] at hne
        exact False.elim (hne rfl)
  have hsz : (names.size != decks.size) = true := bne_iff_ne.mpr hne
  simp [hnotBoth, hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind,
    Except.isOk, Except.toBool]

/-- CR 100.1: `playersFromFlags` rejects any non-empty matched flag list with
fewer than two players with the exact CR 100.1 error message. -/
theorem playersFromFlags_lt_two_error (names : Array String) (decks : Array DemoDeck)
    (hnonempty : !(names.isEmpty && decks.isEmpty))
    (hsz : names.size = decks.size) (hlt : names.size < 2) :
    playersFromFlags names decks = .error "A game needs at least two players (CR 100.1)" := by
  unfold playersFromFlags
  have hboth : (names.isEmpty && decks.isEmpty) = false := by
    cases h : (names.isEmpty && decks.isEmpty) <;> simp [h] at hnonempty ⊢
  have hltD : decks.size < 2 := by omega
  simp [hboth, hsz, hltD, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

theorem playersFromFlags_one_player_error (name : String) (deck : DemoDeck) :
    playersFromFlags #[name] #[deck] = .error "A game needs at least two players (CR 100.1)" :=
  playersFromFlags_lt_two_error #[name] #[deck] (by simp) rfl (by simp)

/-- CR 100.1 / 100.1a–b: Every accepted `playersFromFlags` table has at least
two players, partitioning cleanly into two-player (`size = 2`) and multiplayer
(`size ≥ 3`) games with unique names. -/
theorem playersFromFlags_ok_two_player_or_multiplayer (names : Array String) (decks : Array DemoDeck)
    (players : Array DemoPlayer)
    (h : playersFromFlags names decks = .ok players) :
    (players.size = 2 ∨ 3 ≤ players.size) ∧ duplicatePlayerName? players = none := by
  have ⟨hge, hnodup⟩ := Mtg.Engine.Proofs.DemoAgent.playersFromFlags_ok_spec names decks players h
  exact ⟨by omega, hnodup⟩

theorem playersFromFlags_ok_nonempty_size (names : Array String) (decks : Array DemoDeck)
    (players : Array DemoPlayer)
    (hnonempty : !(names.isEmpty && decks.isEmpty))
    (h : playersFromFlags names decks = .ok players) :
    players.size = names.size ∧ players.size = decks.size := by
  unfold playersFromFlags at h
  have hboth : (names.isEmpty && decks.isEmpty) = false := by
    cases hb : (names.isEmpty && decks.isEmpty) <;> simp [hb] at hnonempty ⊢
  simp only [hboth, Bool.false_eq_true, ↓reduceIte] at h
  cases hsz : (names.size != decks.size) with
  | true => simp [hsz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false =>
    simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
    have hEq : names.size = decks.size := by simpa [bne_eq_false_iff_eq] using hsz
    by_cases hlt : names.size < 2
    · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [hlt, ↓reduceIte] at h
      cases hdup : duplicatePlayerName? ((names.zip decks).map fun x => { name := x.1, deck := x.2 }) with
      | some nm => simp [hdup, throw, throwThe, MonadExceptOf.throw] at h
      | none =>
        simp only [hdup, pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp [Array.size_map, Array.size_zip, hEq]

theorem seatsFromPlayers_size (players : Array DemoPlayer) :
    (seatsFromPlayers players).size = players.size := by
  simp [seatsFromPlayers]

theorem demoConfig_seats_size (seed : UInt64) (sp : Option Nat)
    (players : Array DemoPlayer) (norand constructed : Bool) :
    (demoConfig seed sp players norand constructed).seats.size = players.size :=
  seatsFromPlayers_size players

theorem demoConfig_default_two_player (seed : UInt64) (sp : Option Nat) :
    (demoConfig seed sp).seats.size = 2 :=
  demoConfig_seats_size seed sp defaultDemoPlayers false false

theorem demoConfig_elspethJaceLiliana_multiplayer (seed : UInt64) (sp : Option Nat) :
    (demoConfig seed sp elspethJaceLiliana).seats.size = 3 :=
  demoConfig_seats_size seed sp elspethJaceLiliana false false

theorem humanChoosesFirst_multiplayer_any_decider (decider : Nat) :
    humanChoosesFirst true true decider = true := rfl

theorem humanChoosesFirst_two_player_iff (decider : Nat) :
    humanChoosesFirst true false decider = decide (decider = 0) := by
  unfold humanChoosesFirst
  cases h : (decider == 0)
  · have hne : decider ≠ 0 := by simpa [beq_eq_false_iff_ne] using h
    simp [hne]
  · have heq : decider = 0 := by simpa [beq_iff_eq] using h
    simp [heq]

/-! ## Section 6: Concrete End-to-End Non-Vacuity Witnesses (CR 100.1 / 100.1a–b) -/

private def cr100_1_plainCard : CardDef :=
  { name := "Runeclaw Bear"
    manaCost := ManaCost.ofGeneric 2
    types := #[.creature]
    power := some (.fixed 2)
    toughness := some (.fixed 2) }

private def cr100_1_limitedDeck : Array CardDef :=
  Array.replicate 40 cr100_1_plainCard

private def cr100_1_seat (nm : String) (mate : Option PlayerId := none) : Seat :=
  { name := nm, deck := cr100_1_limitedDeck, teammate := mate }

private def cr100_1_twoPlayerCfg (sp : Option Nat) : StartConfig :=
  { seats := #[cr100_1_seat "Alice", cr100_1_seat "Bob"]
    format := .limited
    seed := 1
    startingPlayer := sp
    norandom := true }

private def cr100_1_threePlayerCfg (sp : Option Nat) : StartConfig :=
  { seats := #[cr100_1_seat "Alice", cr100_1_seat "Bob", cr100_1_seat "Carol"]
    format := .limited
    seed := 1
    startingPlayer := sp
    norandom := true }

private def cr100_1_fourPlayer2HGCfg : StartConfig :=
  { seats := #[
      cr100_1_seat "Alice" (some ⟨1⟩),
      cr100_1_seat "Bob" (some ⟨0⟩),
      cr100_1_seat "Carol" (some ⟨3⟩),
      cr100_1_seat "Dave" (some ⟨2⟩) ]
    format := .limited
    seed := 1
    startingPlayer := none
    norandom := true }

theorem concrete_cr100_1_zero_players_rejected :
    Start.startWithRng { seats := #[], format := .limited, seed := 1, norandom := true } =
      .error "A game needs at least two players (CR 100.1)" ∧
    Start.start { seats := #[], format := .limited, seed := 1, norandom := true } =
      .error "A game needs at least two players (CR 100.1)" :=
  ⟨Start.startWithRng_zero_players_error _ rfl, Start.start_zero_players_error _ rfl⟩

theorem concrete_cr100_1_one_player_rejected :
    Start.startWithRng { seats := #[cr100_1_seat "Alice"], format := .limited, seed := 1, norandom := true } =
      .error "A game needs at least two players (CR 100.1)" ∧
    Start.start { seats := #[cr100_1_seat "Alice"], format := .limited, seed := 1, norandom := true } =
      .error "A game needs at least two players (CR 100.1)" :=
  ⟨Start.startWithRng_one_player_error _ rfl, Start.start_one_player_error _ rfl⟩

theorem concrete_cr100_1_cli_one_player_rejected :
    playersFromFlags #["Chandra"] #[.welcome .red] =
      .error "A game needs at least two players (CR 100.1)" :=
  playersFromFlags_one_player_error "Chandra" (.welcome .red)

private theorem cr100_1_deck_ok :
    validateDeck .limited cr100_1_limitedDeck = .ok () := by
  unfold validateDeck Format.minDeckSize cr100_1_limitedDeck
  have hne : (Format.limited == Format.constructed) = false := rfl
  simp [Array.size_replicate, hne, pure, Except.pure]

private theorem cr100_1_materializeSeat_ok (g : Game) (idx : Nat) (nm : String)
    (mate : Option PlayerId) (ts : Nat) (hfmt : g.format = .limited) :
    ∃ g' : Game, Start.materializeSeat g idx (cr100_1_seat nm mate) ts = .ok g' := by
  unfold Start.materializeSeat cr100_1_seat
  have hemp : cr100_1_limitedDeck.isEmpty = false := by decide
  rw [hfmt, cr100_1_deck_ok]
  simp [hemp, pure, Except.pure]

private theorem cr100_1_startWithRng_ok (cfg : StartConfig)
    (hge : 2 ≤ cfg.seats.size) (hfmt : cfg.format = .limited)
    (hseats : ∀ i (hi : i < cfg.seats.size), ∃ nm mate, cfg.seats[i]'hi = cr100_1_seat nm mate) :
    ∃ g rng, Start.startWithRng cfg = .ok (g, rng) := by
  unfold Start.startWithRng
  have hnotLt : ¬(cfg.seats.size < 2) := by omega
  simp only [hnotLt, ↓reduceIte, bind, Except.bind]
  let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
  have hg0_fmt : g0.format = .limited := by
    dsimp only [g0, Game.changes]
    change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = .limited
    unfold Game.change
    rw [Game.applyEngineEvent_of_ne_materialize _ _ (.brawl _) none (fun _ _ _ h => by cases h),
        Game.applyEngineEvent_of_ne_materialize _ _ (.format _) none (fun _ _ _ h => by cases h),
        hfmt]
    rfl
  have hloop : ∀ (i : Nat) (g : Game), g.format = .limited →
      ∃ gMat, Start.materializeAllSeatsLoop cfg g i = .ok gMat := by
    intro i
    induction hrem : cfg.seats.size - i generalizing i with
    | zero =>
      intro g _
      unfold Start.materializeAllSeatsLoop
      have hgei : ¬(i < cfg.seats.size) := by omega
      simp [hgei]
    | succ k ih =>
      intro g hgfmt
      have hi : i < cfg.seats.size := by omega
      rcases hseats i hi with ⟨nm, mate, hsi⟩
      rcases cr100_1_materializeSeat_ok g i nm mate (Start.seatTeamSize cfg.seats i) hgfmt with ⟨g1, hm1⟩
      have hg1_fmt : g1.format = .limited := (Start.materializeSeat_preserves_format hm1).trans hgfmt
      rcases ih (i + 1) (by omega) g1 hg1_fmt with ⟨gMat, hrest⟩
      refine ⟨gMat, ?_⟩
      unfold Start.materializeAllSeatsLoop
      simp only [hi, ↓reduceDIte, hsi, hm1]
      exact hrest
  rcases hloop 0 g0 hg0_fmt with ⟨gMat, hmat⟩
  exact ⟨(Start.startAfterSeats cfg gMat).1, (Start.startAfterSeats cfg gMat).2, by
    change (do let g ← Start.materializeAllSeats cfg g0; pure (Start.startAfterSeats cfg g)) = _
    simp [Start.materializeAllSeats, hmat, pure, Except.pure, bind, Except.bind]⟩

theorem concrete_cr100_1a_two_player_start_none_witness :
    ∃ g rng, Start.startWithRng (cr100_1_twoPlayerCfg none) = .ok (g, rng) ∧
      g.CoreInv ∧ g.players.size = 2 ∧ g.isMultiplayer = false ∧
      g.freeFirstMulligan = false := by
  rcases cr100_1_startWithRng_ok (cr100_1_twoPlayerCfg none) (by decide) rfl (fun i hi => by
    match i with
    | 0 => exact ⟨"Alice", none, rfl⟩
    | 1 => exact ⟨"Bob", none, rfl⟩) with ⟨g, rng, hs⟩
  have ⟨hinv, hsz, hmp, hbrawl⟩ := Start.startWithRng_norandom_two_player _ g rng rfl rfl hs
  exact ⟨g, rng, hs, hinv, hsz, hmp, Game.freeFirstMulligan_two_player_nonBrawl g hsz hbrawl⟩

theorem concrete_cr100_1a_two_player_start_some_witness :
    ∃ g rng, Start.startWithRng (cr100_1_twoPlayerCfg (some 0)) = .ok (g, rng) ∧
      g.CoreInv ∧ g.players.size = 2 ∧ g.isMultiplayer = false ∧
      g.freeFirstMulligan = false := by
  rcases cr100_1_startWithRng_ok (cr100_1_twoPlayerCfg (some 0)) (by decide) rfl (fun i hi => by
    match i with
    | 0 => exact ⟨"Alice", none, rfl⟩
    | 1 => exact ⟨"Bob", none, rfl⟩) with ⟨g, rng, hs⟩
  have ⟨hinv, hsz, hmp, hbrawl⟩ := Start.startWithRng_norandom_two_player _ g rng rfl rfl hs
  exact ⟨g, rng, hs, hinv, hsz, hmp, Game.freeFirstMulligan_two_player_nonBrawl g hsz hbrawl⟩

theorem concrete_cr100_1b_three_player_start_none_witness :
    ∃ g rng, Start.startWithRng (cr100_1_threePlayerCfg none) = .ok (g, rng) ∧
      g.CoreInv ∧ g.players.size = 3 ∧ g.isMultiplayer = true ∧
      g.freeFirstMulligan = true := by
  rcases cr100_1_startWithRng_ok (cr100_1_threePlayerCfg none) (by decide) rfl (fun i hi => by
    match i with
    | 0 => exact ⟨"Alice", none, rfl⟩
    | 1 => exact ⟨"Bob", none, rfl⟩
    | 2 => exact ⟨"Carol", none, rfl⟩) with ⟨g, rng, hs⟩
  have ⟨hinv, hsz, hmp⟩ := Start.startWithRng_norandom_multiplayer _ g rng rfl (by decide) hs
  have hsz3 : g.players.size = 3 := hsz
  exact ⟨g, rng, hs, hinv, hsz3, hmp, Game.freeFirstMulligan_multiplayer g (by omega)⟩

theorem concrete_cr100_1b_three_player_start_some_witness :
    ∃ g rng, Start.startWithRng (cr100_1_threePlayerCfg (some 0)) = .ok (g, rng) ∧
      g.CoreInv ∧ g.players.size = 3 ∧ g.isMultiplayer = true ∧
      g.freeFirstMulligan = true := by
  rcases cr100_1_startWithRng_ok (cr100_1_threePlayerCfg (some 0)) (by decide) rfl (fun i hi => by
    match i with
    | 0 => exact ⟨"Alice", none, rfl⟩
    | 1 => exact ⟨"Bob", none, rfl⟩
    | 2 => exact ⟨"Carol", none, rfl⟩) with ⟨g, rng, hs⟩
  have ⟨hinv, hsz, hmp⟩ := Start.startWithRng_norandom_multiplayer _ g rng rfl (by decide) hs
  have hsz3 : g.players.size = 3 := hsz
  exact ⟨g, rng, hs, hinv, hsz3, hmp, Game.freeFirstMulligan_multiplayer g (by omega)⟩

theorem concrete_cr100_1b_four_player_2hg_start_witness :
    ∃ g rng, Start.startWithRng cr100_1_fourPlayer2HGCfg = .ok (g, rng) ∧
      g.CoreInv ∧ g.players.size = 4 ∧ g.isMultiplayer = true ∧
      g.freeFirstMulligan = true := by
  rcases cr100_1_startWithRng_ok cr100_1_fourPlayer2HGCfg (by decide) rfl (fun i hi => by
    match i with
    | 0 => exact ⟨"Alice", some ⟨1⟩, rfl⟩
    | 1 => exact ⟨"Bob", some ⟨0⟩, rfl⟩
    | 2 => exact ⟨"Carol", some ⟨3⟩, rfl⟩
    | 3 => exact ⟨"Dave", some ⟨2⟩, rfl⟩) with ⟨g, rng, hs⟩
  have ⟨hinv, hsz, hmp⟩ := Start.startWithRng_norandom_multiplayer _ g rng rfl (by decide) hs
  have hsz4 : g.players.size = 4 := hsz
  exact ⟨g, rng, hs, hinv, hsz4, hmp, Game.freeFirstMulligan_multiplayer g (by omega)⟩

/-- CR 100.1b / 104.5 concrete non-vacuity witness: in a 3-player game, after
player 2 leaves (`PlayerEvent.leftGame`), only 2 living players remain and the
game continues (`decideGameIfFinished = none`), yet `players.size = 3`,
`isMultiplayer = true`, and `freeFirstMulligan = true` persist. -/
theorem concrete_cr100_1b_three_player_departure_stays_multiplayer_witness :
    let g0 : Game :=
      { players := #[
          { id := ⟨0⟩, name := "Alice" },
          { id := ⟨1⟩, name := "Bob" },
          { id := ⟨2⟩, name := "Carol" } ] }
    let g1 := g0.applyChange (.rules (.player (.leftGame ⟨2⟩))) none
    g0.players.size = 3 ∧ g0.isMultiplayer = true ∧
    g1.players.size = 3 ∧ g1.isMultiplayer = true ∧
    g1.freeFirstMulligan = true ∧
    g1.livingPlayers.size = 2 ∧
    g1.decideGameIfFinished = none := by
  let g0 : Game :=
    { players := #[
        { id := ⟨0⟩, name := "Alice" },
        { id := ⟨1⟩, name := "Bob" },
        { id := ⟨2⟩, name := "Carol" } ] }
  let g1 := g0.applyChange (.rules (.player (.leftGame ⟨2⟩))) none
  have hmp : g1.players.size = 3 ∧ g1.isMultiplayer = true :=
    Game.applyChange_leftGame_preserves_isMultiplayer g0 ⟨2⟩ none
  have hfree : g1.freeFirstMulligan = true :=
    Game.freeFirstMulligan_multiplayer g1 (by omega)
  have hg1_eq : g1 = { g0 with
      players := #[
        { id := ⟨0⟩, name := "Alice" },
        { id := ⟨1⟩, name := "Bob" },
        { id := ⟨2⟩, name := "Carol", lost := true, leftTheGame := true, isMonarch := false } ] } := by
    rfl
  have hliv : g1.livingPlayers.size = 2 := by
    rw [hg1_eq]; decide
  have hcont : g1.decideGameIfFinished = none := by
    apply Game.decideGameIfFinished_multiplayer_two_solo_living_continues g1
    · rw [hg1_eq]; rfl
    · rw [hg1_eq]; intro i hi; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    · rw [hg1_eq]; intro pl hpl
      simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hpl
      rcases hpl with rfl | rfl | rfl <;> rfl
    · omega
  exact ⟨rfl, rfl, hmp.1, hmp.2, hfree, hliv, hcont⟩

/-- CR 100.1a / 104.2a concrete non-vacuity witness: in a 2-player game, after
player 1 loses (`PlayerEvent.lost`), `decideGameIfFinished` ends the game while
preserving `players.size = 2` and `isMultiplayer = false`. -/
theorem concrete_cr100_1a_two_player_departure_ends_game_witness :
    let g0 : Game :=
      { players := #[
          { id := ⟨0⟩, name := "Alice" },
          { id := ⟨1⟩, name := "Bob" } ] }
    let g1 := g0.applyChange (.rules (.player (.lost ⟨1⟩ .conceded))) none
    g0.players.size = 2 ∧ g0.isMultiplayer = false ∧
    g1.players.size = 2 ∧ g1.isMultiplayer = false ∧
    ∃ g2 : Game, g1.decideGameIfFinished = some g2 ∧
      g2.players.size = 2 ∧ g2.isMultiplayer = false := by
  let g0 : Game :=
    { players := #[
        { id := ⟨0⟩, name := "Alice" },
        { id := ⟨1⟩, name := "Bob" } ] }
  let g1 := g0.applyChange (.rules (.player (.lost ⟨1⟩ .conceded))) none
  have hmp : g1.players.size = 2 ∧ g1.isMultiplayer = false :=
    Game.applyChange_playerLost_preserves_isMultiplayer g0 ⟨1⟩ .conceded none
  have hg1_eq : g1 = { g0 with players := g0.players.set 1 { id := ⟨1⟩, name := "Bob", lost := true } (by decide) } := by
    rfl
  have hliv : g1.livingPlayers.size = 1 := by
    rw [hg1_eq]; decide
  have hover : g1.over = false := by rw [hg1_eq]; rfl
  exact ⟨rfl, rfl, hmp.1, hmp.2,
    Game.decideGameIfFinished_two_player_one_lost_wins g1 hover hmp.1 hliv⟩

end Proofs.RulesTwoPlayerMultiplayer
end Mtg.Engine
