import Mtg.Demo.Cli
import Mtg.Demo.Shortcuts

/-!
# Mtg.Demo.Loop

Interactive REPL, `--auto` heuristic loop, and `--check` script replay driver
for `Mtg.Demo`.
-/

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

/-- Replay scripted game-state commands. Fails on an illegal command, leftover
commands after the game ends, `quit`, or an unfinished game. Pass-until
shortcuts stay active: other players' pass sequences do not cancel them,
and `ignore` is never cancelled. -/
def replayCompleteGameGo (g : Game) (commands : List String)
    (goals : Array PassUntilGoal) (fuel : Nat)
    (norandom : Bool) (rng : Rng) (hrng : rng.state ≠ 0) : Except String Game :=
  match fuel with
  | 0 => .error "Could not finish replay"
  | n + 1 =>
    let (rng1, g) : { r : Rng // r.state ≠ 0 } × Game :=
      if norandom then (⟨rng, hrng⟩, g)
      else
        let res := g.resolvePendingRandom rng hrng
        (⟨res.1, g.resolvePendingRandom_ne_zero rng hrng⟩, res.2)
    let goals := activePassUntilGoals g goals
    if g.over then
      match commands with
      | [] => .ok g
      | line :: rest =>
        if isCheckSkipCommand ((line.splitOn " ").headD "") then
          replayCompleteGameGo g rest goals n norandom rng1.1 rng1.2
        else
          .error s!"Unused command after the game ended: {line}"
    else
      let resumeLine :=
        match resumablePassUntilGoal? g goals with
        | some goal => passUntilGoalCommand? g goal
        | none => none
      match resumeLine with
      | some line =>
        match applyPassUntilLine g line with
        | .error e => .error s!"Invalid command `{line}`: {e}"
        | .ok g' =>
          let (rng2, g') : { r : Rng // r.state ≠ 0 } × Game :=
            if norandom then (rng1, g')
            else
              let res := g'.resolvePendingRandom rng1.1 rng1.2
              (⟨res.1, g'.resolvePendingRandom_ne_zero rng1.1 rng1.2⟩, res.2)
          replayCompleteGameGo g' commands goals n norandom rng2.1 rng2.2
      | none =>
        match commands with
        | [] => .error "Game is not complete"
        | line :: rest =>
          let cmd := (line.splitOn " ").headD ""
          let args := (line.splitOn " ").drop 1
          if isCheckSkipCommand cmd then
            replayCompleteGameGo g rest goals n norandom rng1.1 rng1.2
          else if cmd == "quit" || cmd == "exit" then
            .error "Game is not complete"
          else if cmd == "first" then
            .error "Starting player already chosen (CR 103.1)"
          else
            match actingPlayer g with
            | .error e => .error s!"Invalid command `{line}`: {e}"
            | .ok actor =>
              let accept := otherPlayerHasPassUntilGoal goals actor
              match applyLoggedAction g cmd args line accept with
              | .error e => .error s!"Invalid command `{line}`: {e}"
              | .ok (g', _) =>
                let (rng2, g') : { r : Rng // r.state ≠ 0 } × Game :=
                  if norandom then (rng1, g')
                  else
                    let res := g'.resolvePendingRandom rng1.1 rng1.2
                    (⟨res.1, g'.resolvePendingRandom_ne_zero rng1.1 rng1.2⟩, res.2)
                replayCompleteGameGo g' rest
                  (goalsAfterCommand g g' actor cmd args goals) n norandom rng2.1 rng2.2

/-- Replay scripted game-state commands using an explicit non-zero `rng`. -/
def replayCompleteGameWithRng (g : Game) (commands : List String)
    (norandom : Bool) (rng : Rng) (hrng : rng.state ≠ 0) : Except String Game :=
  replayCompleteGameGo g commands #[] (commands.length * 8 + passUntilFuel) norandom rng hrng

/-- Replay scripted game-state commands. Fails on an illegal command, leftover
commands after the game ends, `quit`, or an unfinished game. -/
def replayCompleteGame (g : Game) (commands : List String)
    (norandom : Bool := false) (seed : UInt64 := 1) : Except String Game :=
  replayCompleteGameWithRng g commands norandom (Rng.ofSeed seed) (Rng.ofSeed_ne_zero seed)

/-- Shared REPL for `first <name>` / `decides <name>` prompts. -/
partial def promptUntilChosen (prompt helpText usage verb : String)
    (parse : List String → Except String Nat) (pending : List String)
    (output : Option IO.FS.Handle) (sameFile : Bool) :
    IO (Option (Nat × List String)) := do
  let mut pending := pending
  let mut chosen : Option Nat := none
  while chosen.isNone do
    IO.print prompt
    (← IO.getStdout).flush
    let (line, rest, fromInput) ← nextSessionCommand pending
    pending := rest
    if line.isEmpty then
      continue
    let parts := line.splitOn " "
    let cmd := parts.headD ""
    match cmd with
    | "quit" | "exit" =>
      IO.println "Goodbye."
      return none
    | "help" =>
      IO.println helpText
    | _ =>
      if cmd == verb then
        match parse (parts.drop 1) with
        | .error e => IO.println s!"! {e}"
        | .ok idx =>
          recordAcceptedCommand output sameFile fromInput line
          chosen := some idx
      else
        IO.println s!"! {usage}"
  match chosen with
  | some idx => return some (idx, pending)
  | none => return none

/-- Record accepted auto-step commands and reprint the updated game. -/
def recordAndRefresh (output : Option IO.FS.Handle) (sameFile : Bool)
    (g g' : Game) (seen : Nat) (playerView controlAll : Bool)
    (cmds : Array String) : IO Nat := do
  for line in cmds do
    recordAcceptedCommand output sameFile false line
  refreshAfterStep g g' seen (currentView g' playerView controlAll)

/-- Apply a unique automatic action and format the failure message. -/
def applyAutoAction (g : Game) (p : PlayerId) (action : Action)
    (failVerb : String) : Except String Game :=
  match g.apply p action with
  | .error e => .error s!"{(g.player p).name} could not automatically {failVerb}: {e}"
  | .ok g' => .ok g'

/-- CR 103.1: the deciding player chooses who takes the first turn. Returns
the seat index and remaining `--input` lines, or `none` if the user quits.
The chooser announcement is printed first by `printFirstChooser`. -/
partial def chooseStartingPlayer (seats : Array Seat) (decider : Nat)
    (controlAll : Bool) (pending : List String)
    (output : Option IO.FS.Handle) (sameFile : Bool := false) :
    IO (Option (Nat × List String)) :=
  let prompt :=
    if controlAll then
      s!"mtg ({seats[decider]!.name})> "
    else
      "mtg> "
  promptUntilChosen prompt helpChooseFirst
    "Choose who takes the first turn (CR 103.1): first <name>"
    "first" (parseFirstPlayer seats) pending output sameFile

private def resolveRngStep (norandom : Bool) (g : Game)
    (rng : { r : Rng // r.state ≠ 0 }) : { r : Rng // r.state ≠ 0 } × Game :=
  if norandom then (rng, g)
  else
    let res := g.resolvePendingRandom rng.1 rng.2
    (⟨res.1, g.resolvePendingRandom_ne_zero rng.1 rng.2⟩, res.2)

partial def interactiveLoop (g : Game) (startVisible : Bool)
    (controlAll : Bool) (pending : List String)
    (output : Option IO.FS.Handle) (sameFile : Bool)
    (norandom : Bool) (rng : Rng) (hrng : rng.state ≠ 0) :
    IO Unit := do
  let mut g := g
  let mut rng : { r : Rng // r.state ≠ 0 } := ⟨rng, hrng⟩
  let mut seen := g.log.size
  let mut playerView := startVisible
  let mut lastActor : Option PlayerId := g.actor
  let mut pending := pending
  let mut passUntilGoals : Array PassUntilGoal := #[]
  let you : PlayerId := ⟨0⟩
  let youName := (g.player you).name
  IO.println (helpInteractive controlAll youName)
  while !g.over do
    if !norandom && g.pendingRandom?.isSome then
      let (rng', g') := resolveRngStep false g rng
      rng := rng'
      seen ← refreshAfterStep g g' seen (currentView g' playerView controlAll)
      g := g'
      continue
    -- Interactive: let the heuristic play every other seat until you must act.
    if !controlAll then
      while !g.over && g.pendingRandom?.isNone &&
          (match g.actor with | some p => p != you | none => false) do
        passUntilGoals := activePassUntilGoals g passUntilGoals
        if (resumablePassUntilGoal? g passUntilGoals).isSome then
          break
        let actorName :=
          match g.actor with
          | some p => (g.player p).name
          | none => "Agent"
        let actorId :=
          match g.actor with
          | some p => p
          | none => you
        let chosen :=
          match g.actor with
          | some p => Agent.choose g p
          | none => none
        if !isPassSequenceAction (chosen.getD .pass) then
          passUntilGoals := interruptPassUntilGoals passUntilGoals actorId
        match Agent.step g with
        | .error e =>
          IO.println s!"{actorName} could not act: {e}"
          break
        | .ok g' =>
          let (rng', g') := resolveRngStep norandom g' rng
          rng := rng'
          seen ← refreshAfterStep g g' seen (humanView playerView)
          g := g'
    if g.over then break
    if controlAll && g.actor != lastActor then
      match g.actor with
      | some p =>
        IO.println s!"{g.player p |>.name} to act."
        if playerView then
          printState g (some p)
      | none => pure ()
      lastActor := g.actor
    if let some step := autoTargetStep? g pending then
      match step with
      | .error e =>
        IO.println s!"{actorDisplayName g} could not automatically target: {e}"
      | .ok (g', line) =>
        let (rng', g') := resolveRngStep norandom g' rng
        rng := rng'
        seen ← recordAndRefresh output sameFile g g' seen playerView controlAll #[line]
        g := g'
      continue
    if let some step := autoPayStep? g pending then
      match step with
      | .error e =>
        IO.println s!"{actorDisplayName g} could not automatically pay: {e}"
      | .ok (g', cmds) =>
        let (rng', g') := resolveRngStep norandom g' rng
        rng := rng'
        seen ← recordAndRefresh output sameFile g g' seen playerView controlAll cmds
        g := g'
      continue
    if shouldAutoNoAttack g pending then
      let some p := g.actor | continue
      match applyAutoAction g p (.declareAttackers #[]) "declare no attackers" with
      | .error e => IO.println e
      | .ok g' =>
        let (rng', g') := resolveRngStep norandom g' rng
        rng := rng'
        seen ← recordAndRefresh output sameFile g g' seen playerView controlAll #["noattack"]
        g := g'
      continue
    if shouldAutoNoBlock g pending then
      let some p := g.actor | continue
      match applyAutoAction g p (.declareBlockers #[]) "declare no blockers" with
      | .error e => IO.println e
      | .ok g' =>
        let (rng', g') := resolveRngStep norandom g' rng
        rng := rng'
        seen ← recordAndRefresh output sameFile g g' seen playerView controlAll #["noblock"]
        g := g'
      continue
    passUntilGoals := activePassUntilGoals g passUntilGoals
    match resumablePassUntilGoal? g passUntilGoals with
    | some goal =>
      match resumePassUntilGoal g goal with
      | .error e =>
        IO.println s!"! {e}"
        passUntilGoals := passUntilGoals.filter (fun existing => existing != goal)
      | .ok r =>
        if !r.commands.isEmpty then
          let (rng', g') := resolveRngStep norandom r.game rng
          rng := rng'
          seen ← recordAndRefresh output sameFile g g' seen playerView controlAll r.commands
          g := g'
          continue
    | none => pure ()
    if shouldAutoPass g pending then
      let some p := g.actor | continue
      match applyAutoAction g p .pass "pass" with
      | .error e => IO.println e
      | .ok g' =>
        let (rng', g') := resolveRngStep norandom g' rng
        rng := rng'
        seen ← recordAndRefresh output sameFile g g' seen playerView controlAll #["pass"]
        g := g'
      continue
    let prompt :=
      if controlAll then
        match g.actor with
        | some p => s!"mtg ({g.player p |>.name})> "
        | none => "mtg> "
      else
        "mtg> "
    IO.print prompt
    (← IO.getStdout).flush
    let (line, rest, fromInput) ← nextSessionCommand pending
    pending := rest
    if line.isEmpty then
      continue
    let parts := line.splitOn " "
    let cmd := parts.headD ""
    match cmd with
    | "quit" | "exit" =>
      IO.println "Goodbye."
      return
    | "help" => IO.println (helpInteractive controlAll youName)
    | "first" =>
      IO.println "! Starting player already chosen (CR 103.1)"
    | "state" => printState g (currentView g playerView controlAll)
    | "visible" =>
      match applyVisible (parts.drop 1) with
      | .error e => IO.println s!"! {e}"
      | .ok none =>
        match currentView g true controlAll with
        | some p => printState g (some p)
        | none => printState g (some you)
      | .ok (some on) =>
        playerView := on
        if on then
          let who :=
            match currentView g true controlAll with
            | some p => (g.player p).name
            | none => youName
          IO.println s!"Showing only information {who} can see."
          printState g (currentView g true controlAll)
        else
          IO.println "Showing full game information."
    | _ =>
      match actingPlayer g with
      | .error e => IO.println s!"! {e}"
      | .ok actor =>
        let args := parts.drop 1
        let accept := otherPlayerHasPassUntilGoal passUntilGoals actor
        match applyLoggedAction g cmd args line accept with
        | .error e => IO.println s!"! {e}"
        | .ok (g', recorded) =>
          let (rng', g') := resolveRngStep norandom g' rng
          rng := rng'
          for rec in recorded do
            recordAcceptedCommand output sameFile fromInput rec
          seen ← refreshAfterStep g g' seen (currentView g' playerView controlAll)
          passUntilGoals := goalsAfterCommand g g' actor cmd args passUntilGoals
          g := g'
          if g.over then
            printState g (currentView g playerView controlAll)
  printResult g

/-- Heuristic game. When `--norandom` leaves a random event pending, the host
supplies the result from `--input` or the console. -/
partial def runAuto (g : Game) (fuel : Nat)
    (pending : List String)
    (output : Option IO.FS.Handle)
    (sameFile : Bool)
    (norandom : Bool) (rng : Rng) (hrng : rng.state ≠ 0) : IO Unit := do
  let mut g := g
  let mut rng : { r : Rng // r.state ≠ 0 } := ⟨rng, hrng⟩
  let mut seen := g.log.size
  let mut remaining := fuel
  let mut pending := pending
  while remaining > 0 && !g.over do
    if !norandom && g.pendingRandom?.isSome then
      let (rng', g') := resolveRngStep false g rng
      rng := rng'
      seen ← refreshAfterStep g g' seen
      g := g'
      continue
    if g.pendingRandom?.isSome then
      IO.print "mtg> "
      (← IO.getStdout).flush
      let (line, rest, fromInput) ← nextSessionCommand pending
      pending := rest
      if line.isEmpty then
        continue
      let parts := line.splitOn " "
      let cmd := parts.headD ""
      match cmd with
      | "quit" | "exit" =>
        IO.println "Goodbye."
        return
      | "help" =>
        IO.println (helpInteractive false)
      | "state" => printState g
      | _ =>
        match applyLoggedAction g cmd (parts.drop 1) line with
        | .error e => IO.println s!"! {e}"
        | .ok (g', recorded) =>
          for rec in recorded do
            recordAcceptedCommand output sameFile fromInput rec
          seen ← refreshAfterStep g g' seen
          g := g'
      continue
    remaining := remaining - 1
    match Agent.step g with
    | .error e =>
      IO.println s!"Agent stopped: {e}"
      break
    | .ok g' =>
      let (rng', g') := resolveRngStep norandom g' rng
      rng := rng'
      seen ← refreshAfterStep g g' seen
      g := g'
  printState g
  if g.result.isSome then
    printResult g
  else
    IO.println s!"Stopped after {fuel} actions (turn {g.turnNumber})."

/-- Start a demo game from an `--input` script and require that the
replay is a valid, complete game. -/
def checkCompleteGame (opt : DemoOptions) (seats : Array Seat) (commands : List String) :
    Except String Game := do
  let decider := assignDecider opt.players opt.seed opt.decides
  let humanChooses := humanChoosesFirst opt.interactive opt.multiplayer decider
  let (startIdx, rest) ← takeStartingPlayer seats humanChooses decider commands
  let cfg : StartConfig := {
    seats
    format := demoFormat opt.constructed
    seed := opt.seed
    startingPlayer := some startIdx
    norandom := opt.norandom }
  match h : Start.startWithRng cfg with
  | .error e => .error e
  | .ok (g, rng) =>
    replayCompleteGameWithRng g rest opt.norandom rng (Start.startWithRng_ok_rng_ne_zero cfg g rng h)

/-- `--norandom` without `--decides`: ask who the random CR 103.1 chooser was. -/
partial def chooseDecider (players : Array DemoPlayer) (pending : List String)
    (output : Option IO.FS.Handle) (sameFile : Bool := false) :
    IO (Option (Nat × List String)) := do
  IO.println "Who is chosen at random to decide who takes the first turn (CR 103.1)?"
  for p in players do
    IO.println s!"  decides {p.name}"
  IO.println ""
  promptUntilChosen "mtg> " (helpChooseDecider players) (decidesUsage players)
    "decides" (parseDecider players) pending output sameFile

/-- Replay `--input` and exit 0 only when it is a valid complete game. -/
def runCheck (opt : DemoOptions) (commands : List String) : IO UInt32 := do
  match (← loadSeats opt.players) with
  | .error e =>
    IO.eprintln e
    return 1
  | .ok seats =>
    match checkCompleteGame opt seats commands with
    | .error e =>
      IO.eprintln e
      return 1
    | .ok g =>
      IO.println (describeCheckResult g)
      return 0
