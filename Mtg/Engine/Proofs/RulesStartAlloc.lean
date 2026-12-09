import Mtg.Engine.Game.Start
import Mtg.Engine.Proofs.Deck
import Mtg.Engine.Proofs.ReducersReplay
import Mtg.Engine.Proofs.RulesCoreBase

/-!
# Start & Allocation Formal Contracts (`Mtg.Engine.Proofs.RulesStartAlloc`)

Non-precompiled Tier-B kernel-checked theorem suite for Phase 7 over
`Mtg.Engine.Proofs.RulesCoreBase`, covering:
- `Game.Allocation`: `allocObject_preserves_coreInv`, `allocObject_players_size`
- `Start`: `materializeSeat_ok_deckValid`, `materializeSeat_players_size`,
  `materializeSeat_preserves_format`, `materializeSeat_preserves_coreInv`,
  `materializeAllSeats_ok_inv`, `startWithRng_ok_decks_valid`,
  `startWithRng_norandom_ok_coreInv`.

`ProposalReversal/Remap` identity proofs live in the parallel
`Mtg.Engine.Proofs.RulesProposalRemap` suite.
-/

namespace Mtg.Engine

/-! ### 1. `Allocation` Preservation & Format Helpers -/

namespace Game

theorem allocObject_preserves_coreInv {g : Game} (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false)
    (hinv : g.CoreInv) :
    (g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander).1.CoreInv := by
  unfold allocObject
  dsimp only
  exact change_materializeObject_preserves_coreInv _ none true hinv

theorem allocObject_players_size (g : Game) (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (controller : Option PlayerId := none) (status : Status := {})
    (abilityEffect : Option Effect := none)
    (triggeredAbility : Option TriggeredAbility := none)
    (sourceId : Option ObjectId := none)
    (attachedTo : Option ObjectId := none)
    (adventurerCard : Option CardDef := none)
    (isCommander : Bool := false) :
    (g.allocObject printed owner zone controller status abilityEffect
      triggeredAbility sourceId attachedTo adventurerCard isCommander).1.players.size =
      g.players.size := by
  unfold allocObject change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_players_size_eq_step]
  unfold applyEngineChange applyObjectOrStackChange applyMaterializeObject
  dsimp only
  have hins : ∀ (st : Game) (id : ObjectId) (z : Zone),
      (st.insertIntoZoneList id z none).players.size = st.players.size := by
    intro st id z
    cases z with
    | library p | hand p | graveyard p =>
      unfold insertIntoZoneList; dsimp only; unfold modifyPlayer; split <;> simp
    | battlefield | stack | exile | command | ante | outside _ => rfl
  rw [hins]
  exact congrArg Array.size (putObject_unchanged_fields _ _).1

private theorem change_players_size_trivial (g : Game) (c : EngineChange)
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (h : ∀ (g0 : Game) (evIdx? : Option Nat), (g0.applyEngineChange c evIdx?).players.size = g0.players.size) :
    (g.change c).players.size = g.players.size := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber c none hne, applyChange_players_size_eq_step]
  exact h _ _

private theorem change_format_players_size (g : Game) (fmt : Format) :
    (g.change (.format fmt)).players.size = g.players.size :=
  change_players_size_trivial g (.format fmt) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_brawl_players_size (g : Game) (b : Bool) :
    (g.change (.brawl b)).players.size = g.players.size :=
  change_players_size_trivial g (.brawl b) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_pending_players_size (g : Game) (p : Pending) :
    (g.change (.pending p)).players.size = g.players.size :=
  change_players_size_trivial g (.pending p) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_pregameRandom_players_size (g : Game) (pr : PregameRandom) :
    (g.change (.pregameRandom pr)).players.size = g.players.size :=
  change_players_size_trivial g (.pregameRandom pr) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem logMsg_players_size (g : Game) (msg : String) :
    (g.logMsg msg).players.size = g.players.size :=
  change_players_size_trivial g (.logMsg msg) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem setPhasedFields_format (st : Game) (oid : ObjectId)
    (p1 : Option Nat) (p2 : Option PlayerId) :
    (setPhasedFields st oid p1 p2).format = st.format := by
  unfold setPhasedFields; split <;> rfl

private theorem updatePhasedOutTracking_format (g0 g1 : Game) (c : GameChange) (ev : Option Nat) :
    (updatePhasedOutTracking g0 g1 c ev).format = g1.format := by
  unfold updatePhasedOutTracking
  split
  · split
    · dsimp only; exact setPhasedFields_format ..
    · rfl
  · split
    · rfl
    · dsimp only; split
      · split
        · exact setPhasedFields_format ..
        · rw [setPhasedFields_format, setPhasedFields_format]
      · rw [setPhasedFields_format, setPhasedFields_format]
  · split
    · rfl
    · dsimp only; rw [setPhasedFields_format, setPhasedFields_format]
  · split
    · dsimp only; split
      · exact setPhasedFields_format ..
      · rw [setPhasedFields_format, setPhasedFields_format]
    · split
      · exact setPhasedFields_format ..
      · rfl
  · rfl

private theorem syncBattlefieldControlChanges_format (g2 : Game) (c : GameChange)
    (preBf : Array (ObjectId × Option PlayerId)) :
    (syncBattlefieldControlChanges g2 c preBf).format = g2.format := by
  unfold syncBattlefieldControlChanges
  extract_lets nonInitMatId?
  rw [← Array.foldl_toList]
  generalize (g2.zoneObjects .battlefield).toList = xs
  have hfold : ∀ (ls : List GameObject) (acc : Game),
      (ls.foldl (fun gOut o' =>
        let (postCtrl, applied) := g2.effectiveControllerWithApplied o'
        let (sick', cc', echo') :=
          match preBf.find? (·.1 == o'.id) with
          | some (_, preCtrl) =>
            let ctrlChangedNow := preCtrl != postCtrl
            let echoNow :=
              o'.status.echoUnpaid ||
                (ctrlChangedNow && (o'.printed.hasEcho || (g2.evalLayer6Fast o').kw.any (fun | .echo _ => true | _ => false)))
            (o'.status.summoningSick || ctrlChangedNow,
             o'.status.controlChanged || ctrlChangedNow || !applied.isEmpty,
             echoNow)
          | none =>
            let matArrival := nonInitMatId? == some o'.id
            let echoNow :=
              o'.status.echoUnpaid ||
                (matArrival && (o'.printed.hasEcho || (g2.evalLayer6Fast o').kw.any (fun | .echo _ => true | _ => false)))
            (o'.status.summoningSick || matArrival,
             o'.status.controlChanged || !applied.isEmpty,
             echoNow)
        if sick' != o'.status.summoningSick || cc' != o'.status.controlChanged || echo' != o'.status.echoUnpaid then
          match hidx : gOut.findObjectIdx? o'.id with
          | some idx =>
            have hi : idx < gOut.objects.size := gOut.findObjectIdx?_lt o'.id idx hidx
            let cur := gOut.objects[idx]
            gOut.setObjectAt idx
              { cur with status := { cur.status with summoningSick := sick', controlChanged := cc', echoUnpaid := echo' } }
              hi rfl rfl
          | none => gOut
        else gOut) acc).format = acc.format := by
    intro ls; induction ls with
    | nil => intro acc; rfl
    | cons o' rest ih =>
      intro acc; simp only [List.foldl_cons]; rw [ih]
      cases g2.effectiveControllerWithApplied o' with
      | mk _ _ =>
        dsimp only
        cases preBf.find? (·.1 == o'.id) <;> (dsimp only; split <;> (try split) <;> rfl)
  exact hfold xs g2

private theorem applyChange_format_eq_step (g : Game) (c : GameChange) (evIdx? : Option Nat) :
    (g.applyChange c evIdx?).format =
      (match c with
       | .rules r => g.applyRulesEvent r evIdx?
       | .engine e => g.applyEngineChange e evIdx?).format := by
  unfold applyChange
  extract_lets capturedExilePerms? mayAffectLayer2 preBf g1 g1' g2
  have hstep : g1'.format = g1.format := by
    dsimp only [g1']
    cases capturedExilePerms? with
    | none => rfl
    | some p => dsimp only; split <;> rfl
  have hg2 : g2.format = g1'.format := updatePhasedOutTracking_format g g1' c evIdx?
  split
  · exact hg2.trans hstep
  · exact (syncBattlefieldControlChanges_format g2 c preBf).trans (hg2.trans hstep)

private theorem change_format_eq (g : Game) (fmt : Format) :
    (g.change (.format fmt)).format = fmt := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber (.format fmt) none (fun _ _ _ h => nomatch h),
      applyChange_format_eq_step]
  rfl

private theorem change_preserves_format {g : Game} {c : EngineChange}
    (hne : ∀ obj lp init, c ≠ .materializeObject obj lp init)
    (h : ∀ (g0 : Game) (evIdx? : Option Nat), (g0.applyEngineChange c evIdx?).format = g0.format) :
    (g.change c).format = g.format := by
  unfold change
  rw [applyEngineEvent_of_ne_materialize g g.turnNumber c none hne, applyChange_format_eq_step]
  exact h _ _

private theorem change_brawl_preserves_format (g : Game) (b : Bool) :
    (g.change (.brawl b)).format = g.format :=
  change_preserves_format (c := .brawl b) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem change_addPlayer_preserves_format (g : Game) (pl : Player) :
    (g.change (.addPlayer pl)).format = g.format :=
  change_preserves_format (c := .addPlayer pl) (fun _ _ _ h => nomatch h) (fun _ _ => rfl)

private theorem allocObject_preserves_format (g : Game) (printed : CardDef) (owner : PlayerId)
    (zone : Zone) (isCommander : Bool) :
    (g.allocObject printed owner zone (isCommander := isCommander)).1.format = g.format := by
  unfold allocObject change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_format_eq_step]
  unfold applyEngineChange applyObjectOrStackChange applyMaterializeObject
  dsimp only
  have hins : ∀ (st : Game) (id : ObjectId) (z : Zone),
      (st.insertIntoZoneList id z none).format = st.format := by
    intro st id z
    cases z with
    | library p | hand p | graveyard p =>
      unfold insertIntoZoneList; dsimp only; unfold modifyPlayer; split <;> rfl
    | battlefield | stack | exile | command | ante | outside _ => rfl
  rw [hins]
  exact (putObject_unchanged_fields _ _).2.2.2.2.2.2.2

end Game

/-! ### 2. `Start` Contracts -/

namespace Start

private theorem foldl_allocObject_players_size (cards : Array CardDef) (g : Game)
    (pid : PlayerId) (zone : Zone) (isCommander : Bool) :
    (cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCommander)).1) g).players.size =
      g.players.size := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, Game.allocObject_players_size (isCommander := isCommander)]

private theorem foldl_allocObject_preserves_coreInv (cards : Array CardDef) (g : Game)
    (pid : PlayerId) (zone : Zone) (isCommander : Bool) (hinv : g.CoreInv) :
    (cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCommander)).1) g).CoreInv := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => exact hinv
  | cons c rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (Game.allocObject_preserves_coreInv c pid zone (isCommander := isCommander) (hinv := hinv))

private theorem foldl_allocObject_preserves_format (cards : Array CardDef) (g : Game)
    (pid : PlayerId) (zone : Zone) (isCommander : Bool) :
    (cards.foldl (fun g c => (g.allocObject c pid zone (isCommander := isCommander)).1) g).format =
      g.format := by
  rw [← Array.foldl_toList]
  induction cards.toList generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, Game.allocObject_preserves_format _ _ _ _ isCommander]

theorem materializeSeat_ok_deckValid {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    DeckValid g.format seat.deck := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      cases u
      exact (validateDeck_ok_iff g.format seat.deck).mp hv

theorem materializeSeat_players_size {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.players.size = g.players.size + 1 := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [foldl_allocObject_players_size _ _ _ _ true, foldl_allocObject_players_size _ _ _ _ false]
      unfold Game.change
      rw [Game.applyEngineEvent_of_ne_materialize _ _ (.addPlayer _) none (fun _ _ _ h => nomatch h),
          Game.applyChange_players_size_eq_step]
      unfold Game.applyEngineChange Game.applyObjectOrStackChange
      simp
      rfl

theorem materializeSeat_preserves_format {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.format = g.format := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at h
      subst h
      rw [foldl_allocObject_preserves_format _ _ _ _ true, foldl_allocObject_preserves_format _ _ _ _ false]
      exact Game.change_addPlayer_preserves_format _ _

theorem materializeSeat_preserves_coreInv {g g' : Game} {seatIdx : Nat} {seat : Seat}
    {teamSize : Nat} (hidx : seatIdx = g.players.size) (hinv : g.CoreInv)
    (h : materializeSeat g seatIdx seat teamSize = .ok g') :
    g'.CoreInv := by
  unfold materializeSeat at h
  by_cases hemp : seat.deck.isEmpty = true
  · simp [hemp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hv : validateDeck g.format seat.deck with
    | error e =>
      simp [hv, throw, throwThe, MonadExceptOf.throw] at h
    | ok u =>
      simp only [hv, pure, Except.pure, Except.ok.injEq] at h
      subst h
      apply foldl_allocObject_preserves_coreInv _ _ _ _ true
      apply foldl_allocObject_preserves_coreInv _ _ _ _ false
      exact Game.change_addPlayer_preserves_coreInv _ hidx rfl rfl rfl hinv

private theorem materializeAllSeatsLoop_ok_inv (cfg : StartConfig) (g : Game) (i : Nat)
    (g' : Game) (hsz : g.players.size = i) (hinv : g.CoreInv)
    (h : materializeAllSeatsLoop cfg g i = .ok g') :
    g'.CoreInv ∧
    g'.players.size = max i cfg.seats.size ∧
    g'.format = g.format ∧
    ∀ j (hj : j < cfg.seats.size), i ≤ j → DeckValid g.format cfg.seats[j].deck := by
  unfold materializeAllSeatsLoop at h
  split at h
  · rename_i hi
    cases hm : materializeSeat g i cfg.seats[i] (seatTeamSize cfg.seats i) with
    | error e =>
      rw [hm] at h; cases h
    | ok g1 =>
      rw [hm] at h
      have hsz1 : g1.players.size = i + 1 := by
        rw [materializeSeat_players_size hm, hsz]
      have hinv1 : g1.CoreInv := materializeSeat_preserves_coreInv hsz.symm hinv hm
      have hfmt1 : g1.format = g.format := materializeSeat_preserves_format hm
      have hdeckI : DeckValid g.format cfg.seats[i].deck := materializeSeat_ok_deckValid hm
      have ⟨hinv', hsz', hfmt', hdecks'⟩ :=
        materializeAllSeatsLoop_ok_inv cfg g1 (i + 1) g' hsz1 hinv1 h
      refine ⟨hinv', by omega, hfmt'.trans hfmt1, fun j hj hle => ?_⟩
      by_cases heq : j = i
      · subst heq; exact hdeckI
      · rw [← hfmt1]; exact hdecks' j hj (by omega)
  · rename_i hge
    cases h
    refine ⟨hinv, by omega, rfl, fun j hj hle => by omega⟩
termination_by cfg.seats.size - i

theorem materializeAllSeats_ok_inv (cfg : StartConfig) (g g' : Game)
    (hsz : g.players.size = 0) (hinv : g.CoreInv)
    (h : materializeAllSeats cfg g = .ok g') :
    g'.CoreInv ∧
    g'.players.size = cfg.seats.size ∧
    g'.format = g.format ∧
    ∀ seat ∈ cfg.seats, DeckValid g.format seat.deck := by
  have ⟨hinv', hsz', hfmt', hdecks'⟩ :=
    materializeAllSeatsLoop_ok_inv cfg g 0 g' hsz hinv h
  refine ⟨hinv', by simpa using hsz', hfmt', fun seat hmem => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hmem
  exact hdecks' j hj (Nat.zero_le j)

theorem startWithRng_ok_decks_valid (cfg : StartConfig) (g : Game) (rng : Rng)
    (h : startWithRng cfg = .ok (g, rng)) :
    2 ≤ cfg.seats.size ∧ ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck := by
  unfold startWithRng at h
  by_cases hlt : cfg.seats.size < 2
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
    have hg0_inv : g0.CoreInv := by
      dsimp only [g0, Game.changes]
      exact Game.change_brawl_preserves_coreInv cfg.brawl
        (Game.change_format_preserves_coreInv cfg.format Game.empty_coreInv)
    have hg0_sz : g0.players.size = 0 := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).players.size = 0
      rw [Game.change_brawl_players_size, Game.change_format_players_size]
      rfl
    have hg0_fmt : g0.format = cfg.format := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = cfg.format
      rw [Game.change_brawl_preserves_format, Game.change_format_eq]
    cases hm : materializeAllSeats cfg g0 with
    | error e =>
      rw [hm] at h; cases h
    | ok gMat =>
      have ⟨_, _, _, hdecks⟩ := materializeAllSeats_ok_inv cfg g0 gMat hg0_sz hg0_inv hm
      exact ⟨by omega, hg0_fmt ▸ hdecks⟩

/-- For deterministic no-random starts without a preset starting player
(`cfg.norandom = true` and `cfg.startingPlayer = none`), `Start.startWithRng`
produces a game satisfying full `CoreInv`, exact seat count `≥ 2`, and valid
decks for every seat (alongside `rng.state ≠ 0` from `startWithRng_ok_rng_ne_zero`). -/
theorem startWithRng_norandom_ok_coreInv (cfg : StartConfig) (g : Game) (rng : Rng)
    (hnorand : cfg.norandom = true) (hsp : cfg.startingPlayer = none)
    (h : startWithRng cfg = .ok (g, rng)) :
    g.CoreInv ∧
    g.players.size = cfg.seats.size ∧
    2 ≤ g.players.size ∧
    rng.state ≠ 0 ∧
    ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck := by
  have hrng := startWithRng_ok_rng_ne_zero cfg g rng h
  unfold startWithRng at h
  by_cases hlt : cfg.seats.size < 2
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    let g0 : Game := ({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]
    have hg0_inv : g0.CoreInv := by
      dsimp only [g0, Game.changes]
      exact Game.change_brawl_preserves_coreInv cfg.brawl
        (Game.change_format_preserves_coreInv cfg.format Game.empty_coreInv)
    have hg0_sz : g0.players.size = 0 := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).players.size = 0
      rw [Game.change_brawl_players_size, Game.change_format_players_size]
      rfl
    have hg0_fmt : g0.format = cfg.format := by
      change ((({} : Game).change (.format cfg.format)).change (.brawl cfg.brawl)).format = cfg.format
      rw [Game.change_brawl_preserves_format, Game.change_format_eq]
    cases hm : materializeAllSeats cfg g0 with
    | error e =>
      rw [hm] at h; cases h
    | ok gMat =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      have ⟨hinvMat, hszMat, _, hdecks⟩ := materializeAllSeats_ok_inv cfg g0 gMat hg0_sz hg0_inv hm
      have hgEq : g = (startAfterSeats cfg gMat).1 := by
        simpa using (congrArg Prod.fst h).symm
      rw [hgEq]
      unfold startAfterSeats
      simp only [hsp, hnorand, ↓reduceIte]
      let g1 : Game := gMat.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
      let g2 : Game := g1.change (.pending (.resolveRandom (.chooseIndex g1.players.size)))
      let g3 : Game := g2.change (.pregameRandom (.setStartingPlayer 0))
      let g4 : Game := g3.logMsg
        "Choose who takes the first turn (CR 103.1); the engine will not roll"
      change g4.CoreInv ∧ g4.players.size = cfg.seats.size ∧ 2 ≤ g4.players.size ∧
        rng.state ≠ 0 ∧ ∀ seat ∈ cfg.seats, DeckValid cfg.format seat.deck
      have hg4_sz : g4.players.size = cfg.seats.size := by
        dsimp only [g4, g3, g2, g1]
        rw [Game.logMsg_players_size, Game.change_pregameRandom_players_size,
            Game.change_pending_players_size, Game.logMsg_players_size, hszMat]
      refine ⟨?_, hg4_sz, by omega, hrng, hg0_fmt ▸ hdecks⟩
      exact Game.logMsg_preserves_coreInv _
        (Game.change_pregameRandom_preserves_coreInv _
          (Game.change_pending_preserves_coreInv _
            (Game.logMsg_preserves_coreInv _ hinvMat)))

end Start
end Mtg.Engine
