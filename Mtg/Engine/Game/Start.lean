import Mtg.Engine.Rng
import Mtg.Engine.Rules
import Mtg.Engine.Game.Allocation
import Mtg.Engine.Game.Decisions

/-!
# Starting a game (CR 103)

Materializing each seat's deck and `Start.start`, which shuffles,
draws opening hands, and begins the mulligan loop.
-/

namespace Mtg.Engine

namespace Start

private def seatsLinked (seats : Array Seat) (a b : Nat) : Bool :=
  if ha : a < seats.size then
    if hb : b < seats.size then
      a != b && (seats[a].teammate == some ⟨b⟩ || seats[b].teammate == some ⟨a⟩)
    else false
  else false

private def seatTeamExpand (seats : Array Seat) (u : Nat) (team : Array Nat) : Array Nat :=
  (Array.range seats.size).foldl (fun acc v =>
    if !acc.contains v && seatsLinked seats u v then acc.push v else acc) team

private theorem seatTeamExpand_size_ge (seats : Array Seat) (u : Nat) (team : Array Nat) :
    team.size ≤ (seatTeamExpand seats u team).size := by
  unfold seatTeamExpand
  rw [← Array.foldl_toList]
  generalize (Array.range seats.size).toList = xs
  induction xs generalizing team with
  | nil => exact Nat.le_refl _
  | cons v rest ih =>
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (ih _)
    split <;> simp

private def seatTeamSizeLoop (seats : Array Seat) (team : Array Nat) (idx fuel : Nat) : Array Nat :=
  match fuel with
  | 0 => team
  | fuel' + 1 =>
    if hidx : idx < team.size then
      seatTeamSizeLoop seats (seatTeamExpand seats team[idx] team) (idx + 1) fuel'
    else team

private theorem seatTeamSizeLoop_size_ge (seats : Array Seat) (team : Array Nat) (idx fuel : Nat) :
    team.size ≤ (seatTeamSizeLoop seats team idx fuel).size := by
  induction fuel generalizing team idx with
  | zero => exact Nat.le_refl _
  | succ fuel' ih =>
    unfold seatTeamSizeLoop
    split
    · exact Nat.le_trans (seatTeamExpand_size_ge seats _ team) (ih _ _)
    · exact Nat.le_refl _

def seatTeamSize (seats : Array Seat) (seatIdx : Nat) : Nat :=
  if seatIdx ≥ seats.size || !seats.any (·.teammate.isSome) then 1
  else (seatTeamSizeLoop seats #[seatIdx] 0 (seats.size + 1)).size

theorem seatTeamSize_pos (seats : Array Seat) (seatIdx : Nat) :
    1 ≤ seatTeamSize seats seatIdx := by
  unfold seatTeamSize
  split
  · exact Nat.le_refl 1
  · exact seatTeamSizeLoop_size_ge seats #[seatIdx] 0 (seats.size + 1)

def materializeSeat (g : Game) (seatIdx : Nat) (seat : Seat) (teamSize : Nat := 1) :
    Except String Game := do
  if seat.deck.isEmpty then
    throw s!"{seat.name} has an empty deck"
  match validateDeck g.format seat.deck with
  | .error e => throw s!"{seat.name}: {e}"
  | .ok _ => pure ()
  if let some comp := seat.companion then
    match validateCompanion comp (seat.deck ++ seat.commanders) with
    | .error e => throw s!"{seat.name}: {e}"
    | .ok _ => pure ()
  let pid : PlayerId := ⟨seatIdx⟩
  let hasCommander := seat.hasCommander || !seat.commanders.isEmpty
  let commanderColorIdentity :=
    if seat.commanderColorIdentity != ColorSet.empty then seat.commanderColorIdentity
    else seat.commanders.foldl (fun acc c => acc.union (cardFullColorIdentity c)) ColorSet.empty
  let commanderCreatureTypes :=
    if !seat.commanderCreatureTypes.isEmpty then seat.commanderCreatureTypes
    else
      seat.commanders.foldl (fun acc c =>
        c.subtypes.foldl (fun acc sub =>
          if sub.isCreatureType && !acc.contains sub then acc.push sub else acc) acc) #[]
  -- CR 400.11b: sideboard cards are outside the game. They become objects
  -- only when an effect reaches outside the game.
  -- CR 810.4 / 810.11: shared starting life total is 30 for a two-player team,
  -- +15 for each additional teammate beyond the second.
  let startingLife : Int := if teamSize ≤ 1 then 20 else Int.ofNat (15 * teamSize)
  let player : Player := {
    id := pid
    name := seat.name
    life := startingLife
    startingLife := startingLife
    hasCommander := hasCommander
    commanderColorIdentity := commanderColorIdentity
    commanderCreatureTypes := commanderCreatureTypes
    startingDeckSize := seat.deck.size + seat.commanders.size
    sideboard := seat.sideboard
    teammate := seat.teammate
    companion? := seat.companion
    companionUsed := false
  }
  let g := g.change (.addPlayer player)
  let g := seat.deck.foldl (fun g card => (g.allocObject card pid (.library pid)).1) g
  let g := seat.commanders.foldl (fun g cmd => (g.allocObject cmd pid .command (isCommander := true)).1) g
  return g

def startAfterSeats (cfg : StartConfig) (g : Game) : Game × Rng :=
  let rng0 := Rng.ofSeed cfg.seed
  let hrng0 : rng0.state ≠ 0 := Rng.ofSeed_ne_zero cfg.seed
  -- Determine starting player (CR 103.1).
  let (rng1, g1) : { r : Rng // r.state ≠ 0 } × Game :=
    match cfg.startingPlayer with
    | none =>
      if cfg.norandom then
        let g1 := g.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
        let g1 := g1.changes #[
          .pending (.resolveRandom (.chooseIndex g1.players.size)),
          .pregameRandom (.setStartingPlayer 0) ]
        let g1 := g1.logMsg
          "Choose who takes the first turn (CR 103.1); the engine will not roll"
        (⟨rng0, hrng0⟩, g1)
      else
        let nextRes := rng0.next hrng0
        let teamFirstSeats : Array PlayerId :=
          g.players.foldl (fun reps pl =>
            if reps.any (fun rep => rep == pl.id || g.areTeammates rep pl.id) then reps
            else reps.push pl.id) #[]
        let sp : PlayerId :=
          if hreps : 0 < teamFirstSeats.size then
            teamFirstSeats[nextRes.2.toNat % teamFirstSeats.size]'(Nat.mod_lt _ hreps)
          else ⟨0⟩
        let g1 := g.changes #[.startingPlayer sp, .priority sp]
        let g1 := g1.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
        let g1 := g1.logMsg s!"Starting player: {g1.playerName sp}"
        (⟨nextRes.1, Rng.next_ne_zero rng0 hrng0⟩, g1.continueOpeningShuffles 0)
    | some i =>
      let startIdx := i % g.players.size
      let sp : PlayerId := ((g.teamMembers ⟨startIdx⟩).find? g.stillInGame).getD ⟨startIdx⟩
      let g1 := g.changes #[.startingPlayer sp, .priority sp]
      let g1 := g1.logMsg s!"Rules: {Mtg.Engine.Rules.identification}"
      let g1 := g1.logMsg s!"Starting player: {g1.playerName sp}"
      (⟨rng0, hrng0⟩, g1.continueOpeningShuffles 0)
  if cfg.norandom then
    (g1, rng1.1)
  else
    let (rng2, g2) := g1.resolvePendingRandom rng1.1 rng1.2
    (g2, rng2)

private theorem startAfterSeats_rng_ne_zero (cfg : StartConfig) (g : Game) :
    (startAfterSeats cfg g).2.state ≠ 0 := by
  unfold startAfterSeats
  dsimp only
  split
  · cases cfg.startingPlayer with
    | none =>
      exact Rng.ofSeed_ne_zero cfg.seed
    | some _ =>
      exact Rng.ofSeed_ne_zero cfg.seed
  · exact Game.resolvePendingRandom_ne_zero _ _ _

def materializeAllSeatsLoop (cfg : StartConfig) (g : Game) (i : Nat) : Except String Game :=
  if hi : i < cfg.seats.size then
    match materializeSeat g i cfg.seats[i] (teamSize := seatTeamSize cfg.seats i) with
    | .ok g' => materializeAllSeatsLoop cfg g' (i + 1)
    | .error e => .error e
  else .ok g
termination_by cfg.seats.size - i

def materializeAllSeats (cfg : StartConfig) (g : Game) : Except String Game :=
  materializeAllSeatsLoop cfg g 0

def startWithRng (cfg : StartConfig) : Except String (Game × Rng) := do
  if cfg.seats.size < 2 then
    throw "A game needs at least two players (CR 100.1)"
  let g0 : Game := ({} : Game).changes #[
    .format cfg.format,
    .brawl cfg.brawl ]
  let g ← materializeAllSeats cfg g0
  return startAfterSeats cfg g

theorem startWithRng_ok_rng_ne_zero (cfg : StartConfig) (g : Game) (rng : Rng)
    (h : startWithRng cfg = .ok (g, rng)) : rng.state ≠ 0 := by
  unfold startWithRng at h
  by_cases hlt : cfg.seats.size < 2
  · simp [hlt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hlt, ↓reduceIte, bind, Except.bind] at h
    cases hm : materializeAllSeats cfg (({} : Game).changes #[.format cfg.format, .brawl cfg.brawl]) with
    | error e =>
      rw [hm] at h
      cases h
    | ok g' =>
      rw [hm] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      have hrng : rng = (startAfterSeats cfg g').2 := by
        simpa using (congrArg Prod.snd h).symm
      rw [hrng]
      exact startAfterSeats_rng_ne_zero cfg g'

def start (cfg : StartConfig) : Except String Game :=
  (·.1) <$> startWithRng cfg

end Start

end Mtg.Engine
