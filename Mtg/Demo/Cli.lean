import Mtg.Engine.Catalog
import Mtg.Engine.Game
import Mtg.Engine.Rules
import Mtg.Demo.Commands
import Mtg.Demo.DeckList
import Mtg.Demo.MatchupStrategy
import Mtg.Demo.Render
import Mtg.Demo.StandardDecks
import Mtg.Demo.WelcomeDecks

/-!
# Mtg.Demo.Cli

CLI flag parsing, deck/seat loading, game startup, printing/logging helpers,
and `--input`/`--output` script I/O for `Mtg.Demo`.
-/

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

def usage : String :=
  "Mtg.Demo — demonstration of the Mtg.Engine rules engine

Usage:
  lake exe mtg-demo [--auto | --interactive | --multiplayer] [--visible]
                    [--norandom] [--constructed] [--decides NAME]
                    [--input FILE] [--output FILE] [--check] [--seed N] [--fuel N]
                    [--name NAME --deck COLOR|ID|FILE]...

Options:
  --auto          Run a heuristic game (default)
  --interactive   Play as the first named player; others are heuristic
  --multiplayer   Control every player from the console
  --visible       With --interactive or --multiplayer, hide information the
                  acting player cannot see
  --norandom      Never shuffle or roll; ask for each random result
  --constructed   Treat the game as constructed play (CR 100.2a); default
                  is limited play (CR 100.2b)
  --decides NAME  Player who chooses who takes the first turn (CR 103.1);
                  default is a random player using --seed (or a prompt
                  with --norandom)
  --input FILE    With --interactive, --multiplayer, or --norandom, run
                  these commands first, then read from the console. Lines
                  that start with -- are additional flags instead of commands
  --output FILE   With --interactive, --multiplayer, or --norandom, write
                  accepted game-state commands (from --input and from the console)
                  to this file. Flags from --input are written first when
                  this path is different from --input. Incorrect commands and session commands
                  such as state and quit are omitted.
                  The same path as --input replays that file and appends
                  new commands. Unique automatic cost payments are written
                  as tap, pay, and sacrifice commands. Pass-until shortcuts
                  (your turn, my turn, main phase, attack step, ignore) are written
                  as the individual pass commands they perform. your turn,
                  my turn, main phase, and ignore use noattack when declaring
                  attackers. your turn, my turn, main phase, attack step, and ignore
                  only pass for the player who issued them.
                  Other players' pass-until shortcuts do not interrupt a pending shortcut;
                  ignore is never interrupted
  --check         With --input FILE (repeatable with --check), replay those
                  commands without reading the console. Exit 0 only if every
                  command is legal and the game ends (a winner or a draw).
                  Unused commands after the game ends are an error
  --seed N        RNG seed (default 20260807); unused with --norandom
  --fuel N        Maximum heuristic actions (default 800)
  --name NAME     Player name (repeat once per player)
  --deck COLOR    That player's Hobbit Welcome Deck (repeat once per player)
  --deck ID       Built-in Standard deck ID (repeat once per player)
  --deck FILE     Deck list of supported catalog cards (repeat once per player)
  --help          Show this help

COLOR is white, blue, black, red, or green (also W, U, B, R, G). ID is a
built-in 60-card Standard deck (with 15-card sideboard): azorius-momo,
4c-control, azorius-momo-vs-4c-control, or 4c-control-vs-azorius-momo. FILE is a
text file of card names from the supported catalog (optional `N` or `Nx`
counts; `#` comments; `Sideboard` lines ignored). Repeat `--name` and
`--deck` the same number of times; they pair in order. Default is Chandra
(red) and Nissa (green). A game needs at least two players (CR 100.1).
Decklists:
https://magic.wizards.com/en/news/announcements/the-hobbit-welcome-decks

The engine follows the Magic: The Gathering Comprehensive Rules
effective 6 November 2026.

At the start of a game, one player is chosen to decide who takes the
first turn (CR 103.1). `--decides NAME` names that player; the default
is a random player chosen using --seed. `--norandom` asks who was
chosen instead of rolling. `--constructed` validates decks as
constructed play (CR 100.2a); the default is limited play (CR 100.2b).
In --interactive, the first
named player chooses with `first <name>` when they are deciding; a
heuristic opponent otherwise chooses to go first. In --multiplayer,
the deciding player chooses with `first <name>`. In --auto, the
deciding player (heuristic) chooses to go first.
"

/-- A Welcome Deck color, a built-in Standard deck ID, or a path to a text deck list. -/
inductive DemoDeck where
  | welcome (color : Color)
  | standard (deck : StandardDeck)
  | file (path : String)
deriving Repr, Inhabited, DecidableEq

/-- A named player and the deck they sit with. -/
structure DemoPlayer where
  name : String
  deck : DemoDeck
deriving Repr, Inhabited, DecidableEq

/-- Default table: Chandra (red) and Nissa (green). -/
def defaultDemoPlayers : Array DemoPlayer := #[
  { name := "Chandra", deck := .welcome .red },
  { name := "Nissa", deck := .welcome .green }
]

/-- Mainboard cards for a built-in deck. File decks are empty until `loadSeats`. -/
def cardsFor (d : DemoDeck) : Array CardDef :=
  match d with
  | .welcome c => hobbitDeck c
  | .standard s => s.deck
  | .file _ => #[]

/-- Sideboard cards for a built-in deck. File decks are empty until `loadSeats`. -/
def sideboardFor (d : DemoDeck) : Array CardDef :=
  match d with
  | .welcome _ => #[]
  | .standard s => s.sideboard
  | .file _ => #[]

/-- Seat list from named players. File decks resolve later via `loadSeats`. -/
def seatsFromPlayers (players : Array DemoPlayer) : Array Seat :=
  players.map (fun p => { name := p.name, deck := cardsFor p.deck, sideboard := sideboardFor p.deck })

/-- Default seats: Chandra red, Nissa green. -/
def demoSeats : Array Seat := seatsFromPlayers defaultDemoPlayers

private def sortedDeckCardCounts (cards : Array CardDef) : Array (String × Nat) :=
  (countNames cards).toArray.qsort fun a b => a.1 < b.1

private def sameDeckMultiset (a b : Array CardDef) : Bool :=
  a.size == b.size && sortedDeckCardCounts a == sortedDeckCardCounts b

/-- Identify whether a demo player/seat is playing one of the built-in
Azorius Momo or 4c Control Standard decks (either via its built-in `--deck` ID
or via an identical 60-card `--deck FILE` mainboard). -/
def seatAzoriusMomoCtrlSide? (player : DemoPlayer) (seat : Seat) :
    Option AzoriusMomoCtrlSide :=
  match player.deck with
  | .standard .azoriusMomo | .standard .azoriusMomoVs4cControl => some .azoriusMomo
  | .standard .fourColorControl | .standard .fourColorControlVsAzoriusMomo => some .fourColorControl
  | .welcome _ => none
  | .file _ =>
    if sameDeckMultiset seat.deck azoriusMomoDeck ||
        sameDeckMultiset seat.deck azoriusMomoVs4cControlDeck then
      some .azoriusMomo
    else if sameDeckMultiset seat.deck fourColorControlDeck ||
        sameDeckMultiset seat.deck fourColorControlVsAzoriusMomoDeck then
      some .fourColorControl
    else none

/-- Returns `some (momoSeat, ctrlSeat)` iff `players` / `seats` is a two-player
game pitting an Azorius Momo deck directly against a 4c Control deck. -/
def azoriusMomoVs4cControlSeats? (players : Array DemoPlayer) (seats : Array Seat) :
    Option (PlayerId × PlayerId) :=
  if h : players.size = 2 ∧ seats.size = 2 then
    match seatAzoriusMomoCtrlSide? (players[0]'(by omega)) (seats[0]'(by omega)),
          seatAzoriusMomoCtrlSide? (players[1]'(by omega)) (seats[1]'(by omega)) with
    | some .azoriusMomo, some .fourColorControl => some (⟨0⟩, ⟨1⟩)
    | some .fourColorControl, some .azoriusMomo => some (⟨1⟩, ⟨0⟩)
    | _, _ => none
  else none

/-- Choose the agent strategy for the configured demo table. The Azorius Momo
vs. 4c Control strategies are used only when those decks play against each
other; every other table uses `Agent.defaultStrategy`. -/
def demoStrategyFor (players : Array DemoPlayer) (seats : Array Seat) : Agent.Strategy :=
  match azoriusMomoVs4cControlSeats? players seats with
  | some (momoSeat, ctrlSeat) => azoriusMomoVs4cControlStrategy momoSeat ctrlSeat
  | none => Agent.defaultStrategy

/-- First listed player of the same name, ignoring case. -/
def duplicatePlayerName? (players : Array DemoPlayer) : Option String :=
  let rec scan (lower orig : String) (j : Nat) : Option String :=
    if hj : j < players.size then
      if players[j].name.map Char.toLower == lower then some orig
      else scan lower orig (j + 1)
    else none
  termination_by players.size - j
  let rec go (i : Nat) : Option String :=
    if hi : i < players.size then
      let orig := players[i].name
      match scan (orig.map Char.toLower) orig (i + 1) with
      | some dup => some dup
      | none => go (i + 1)
    else none
  termination_by players.size - i
  go 0

/-- Pair `--name` / `--deck` flags into seats, or the default two-player table. -/
def playersFromFlags (names : Array String) (decks : Array DemoDeck) :
    Except String (Array DemoPlayer) := do
  if names.isEmpty && decks.isEmpty then
    return defaultDemoPlayers
  if names.size != decks.size then
    throw s!"--name and --deck must be given the same number of times (got {names.size} names and {decks.size} decks)"
  if names.size < 2 then
    throw "A game needs at least two players (CR 100.1)"
  let players := (names.zip decks).map (fun (n, d) => { name := n, deck := d })
  match duplicatePlayerName? players with
  | some name => throw s!"Duplicate player name: {name}"
  | none => return players

/-- Constructed play (CR 100.2a) when `--constructed` is set; otherwise limited. -/
def demoFormat (constructed : Bool) : Format :=
  if constructed then .constructed else .limited

/-- `startingPlayer` is the seat that takes the first turn after CR 103.1. -/
def demoConfig (seed : UInt64) (startingPlayer : Option Nat := some 0)
    (players : Array DemoPlayer := defaultDemoPlayers)
    (norandom : Bool := false) (constructed : Bool := false) : StartConfig := {
  seats := seatsFromPlayers players
  format := demoFormat constructed
  seed := seed
  startingPlayer := startingPlayer
  norandom := norandom
}

/-- Usage for the CR 103.1 `first` command, listing legal player names. -/
def firstUsage (seats : Array Seat) : String :=
  let names := String.intercalate " or " (seats.toList.map (·.name))
  s!"usage: first <name> ({names})"

/-- Seat index of a player name, ignoring case. -/
def parsePlayerName (seats : Array Seat) (name : String) : Except String Nat :=
  let lower := name.map Char.toLower
  match seats.findIdx? (fun s => s.name.map Char.toLower == lower) with
  | some i => .ok i
  | none => .error s!"No player named {name}"

/-- Seat index of the player who takes the first turn (CR 103.1). -/
def parseFirstPlayer (seats : Array Seat) (tokens : List String) : Except String Nat :=
  match commandTokens tokens with
  | [name] => parsePlayerName seats name
  | _ => .error (firstUsage seats)

/-- Who decides who takes the first turn (CR 103.1). `none` means the RNG
picks a seat from `players` using `seed`. -/
def assignDecider (players : Array DemoPlayer) (seed : UInt64) (specified : Option Nat) : Nat :=
  match specified with
  | some i => i
  | none =>
    match players.size with
    | 0 => 0
    | n =>
      let (_, r) := (Rng.ofSeed seed).next (Rng.ofSeed_ne_zero seed)
      r.toNat % n

/-- True when the console user issues `first <name>` for this decider. -/
def humanChoosesFirst (interactive : Bool) (multiplayer : Bool) (decider : Nat) : Bool :=
  interactive && (multiplayer || decider == 0)

/-- Console line naming the player who chooses who takes the first turn. -/
def describeFirstChooser (players : Array DemoPlayer) (decider : Nat) (atRandom : Bool) : String :=
  let name := (players[decider]?.map (·.name)).getD ""
  if atRandom then
    s!"{name} is chosen at random to decide who takes the first turn (CR 103.1)."
  else
    s!"{name} will choose who takes the first turn (CR 103.1)."

/-- Heuristic deciders always take the first turn themselves. -/
def heuristicChoseToGoFirst (name : String) : String :=
  s!"{name} chooses to take the first turn."

/-- Print the CR 103.1 chooser, and either the heuristic's choice or `first` usage. -/
def printFirstChooser (players : Array DemoPlayer) (decider : Nat)
    (atRandom : Bool) (agentChooses : Bool) : IO Unit := do
  IO.println (describeFirstChooser players decider atRandom)
  if agentChooses then
    IO.println (heuristicChoseToGoFirst ((players[decider]?.map (·.name)).getD ""))
  else
    for p in players do
      IO.println s!"  first {p.name}"
  IO.println ""

def elspethJace : Array DemoPlayer := #[
  { name := "Elspeth", deck := .welcome .white },
  { name := "Jace", deck := .welcome .blue }
]

def elspethJaceLiliana : Array DemoPlayer := #[
  { name := "Elspeth", deck := .welcome .white },
  { name := "Jace", deck := .welcome .blue },
  { name := "Liliana", deck := .welcome .black }
]

def printLog (g : Game) (startIdx : Nat) (viewer : Option PlayerId := none) : IO Nat := do
  for line in newLog g startIdx viewer do
    IO.println s!"  {line}"
  return g.log.size

/-- Print each zone whose occupants, battlefield status, or stack targets
changed. -/
def printChangedZones (before after : Game) (viewer : Option PlayerId := none) : IO Unit := do
  for z in changedZones before after do
    for line in (zoneBlock after z viewer).splitOn "\n" do
      IO.println s!"  {line}"

/-- Print each player's life total when it changed. -/
def printChangedLife (before after : Game) : IO Unit := do
  for pl in changedLifeTotals before after do
    IO.println s!"  {lifeLine pl}"

/-- Print each player's mana pool when it changed. -/
def printChangedMana (before after : Game) : IO Unit := do
  for pl in changedManaPools before after do
    IO.println s!"  {manaLine pl}"

/-- Print each line of an optional multi-line block indented by two spaces. -/
def printIndentedBlock (block? : Option String) : IO Unit := do
  match block? with
  | some block =>
    for line in block.splitOn "\n" do
      IO.println s!"  {line}"
  | none => pure ()

/-- Print the locked-in cost while it still needs to be paid (CR 601.2h). -/
def printPendingCost (g : Game) : IO Unit :=
  printIndentedBlock (pendingCostLine g)

/-- Print how much combat damage each creature must assign and to whom. -/
def printCombatAssignment (g : Game) : IO Unit :=
  printIndentedBlock (combatDamageAssignmentBlock g)

/-- Print which legendary permanents the acting player may keep. -/
def printLegendRule (g : Game) : IO Unit :=
  printIndentedBlock (legendRuleBlock g)

/-- Print which triggered abilities the acting player must put on the stack. -/
def printTriggerOrder (g : Game) : IO Unit :=
  printIndentedBlock (triggerOrderBlock g)

/-- Print a pending library-search prompt and (when searching) the cards the
viewer is allowed to see (CR 701.23a / 400.2). -/
def printLibrarySearch (g : Game) (viewer : Option PlayerId := none) : IO Unit :=
  printIndentedBlock (librarySearchBlock g viewer)

/-- Print a pending library top-or-bottom placement prompt (`mode 1` / `mode 2`). -/
def printLibraryPlacement (g : Game) : IO Unit :=
  printIndentedBlock (libraryPlacementBlock g)

/-- Print a pending object-choice or ordering prompt and its eligible options
(when visible to `viewer`). -/
def printObjectChoice (g : Game) (viewer : Option PlayerId := none) : IO Unit :=
  printIndentedBlock (objectChoiceBlock g viewer)

/-- Print a pending player-choice prompt (`mode 1`, `mode 2`, ...). -/
def printPlayerChoice (g : Game) : IO Unit :=
  printIndentedBlock (playerChoiceBlock g)

/-- Print a pending mandatory additional-cost choice prompt (CR 601.2b). -/
def printAdditionalCostChoice (g : Game) : IO Unit :=
  printIndentedBlock (additionalCostChoiceBlock g)

/-- Print a pending alternative casting cost prompt (CR 118.9a / 601.2b). -/
def printAlternativeCastChoice (g : Game) : IO Unit :=
  printIndentedBlock (alternativeCastChoiceBlock g)

/-- Print a pending kicker or multikicker announcement prompt (CR 702.33 / 601.2b). -/
def printKickerChoice (g : Game) : IO Unit :=
  printIndentedBlock (kickerChoiceBlock g)

/-- Print a pending non-multikicker repeatable cost prompt (squad, replicate, CR 601.2b). -/
def printRepeatableCostChoice (g : Game) : IO Unit :=
  printIndentedBlock (repeatableCostChoiceBlock g)

/-- Print a pending teamwork announcement prompt (CR 702.194 / 601.2b). -/
def printTeamworkChoice (g : Game) : IO Unit :=
  printIndentedBlock (teamworkChoiceBlock g)

/-- Print a pending gift announcement prompt (CR 702.174 / 601.2b). -/
def printGiftChoice (g : Game) : IO Unit :=
  printIndentedBlock (giftChoiceBlock g)

/-- Print a pending replacement-effect choice prompt (CR 614 / 616.1), such as
paying life so a shock land enters untapped or letting it enter tapped. -/
def printReplacementChoice (g : Game) : IO Unit :=
  printIndentedBlock (replacementChoiceBlock g)

/-- Lines listing objects the host must name for a `--norandom` result. -/
def randomChoiceLines (g : Game) (ids : Array ObjectId) : String :=
  String.intercalate "\n"
    (ids.toList.map (fun id =>
      match g.findObject? id with
      | some o => s!"  {o.id} {g.nameWithToken o}"
      | none => s!"  {id}"))

/-- Prompt for a pending random event (`--norandom`). -/
def randomPromptBlock (g : Game) : Option String :=
  match g.pendingRandom? with
  | none => none
  | some (.shuffleLibrary p) =>
    let lib := ((g.findPlayer? p).map (·.library)).getD #[]
    some <|
      s!"{g.playerName p} shuffles their library. Provide the new order (bottom first).\n" ++
      "  shuffle            keep the current order\n" ++
      "  shuffle <id>...\n" ++
      randomChoiceLines g lib
  | some (.orderInto ids dest _ cloak?) =>
    let header :=
      if cloak?.isSome then
        "Provide the random order to cloak these cards face down (first listed = first cloaked).\n"
      else
        s!"Provide the random order of these cards into {zoneLabel g dest} (first listed = first / bottom).\n"
    some <|
      header ++
      "  order              keep their current order\n" ++
      "  order <id>...\n" ++
      randomChoiceLines g ids
  | some (.chooseObject ids) =>
    some <|
      "Choose which object the random event selected.\n" ++
      "  pick <id>\n" ++
      randomChoiceLines g ids
  | some (.chooseIndex n) =>
    if n == 2 then
      some "Coin toss: flip heads  or  flip tails  (also random 0 / random 1)"
    else
      some s!"Choose a number from 0 to {n - 1}: random <n>"

/-- Pending cost, combat-damage assignment, legend-rule, trigger order,
library search, library placement, object/player choice, additional/alternative/
kicker/repeatable/teamwork/gift announcement, replacement choice, or a
`--norandom` result. -/
def printPendingPrompt (g : Game) (viewer : Option PlayerId := none) : IO Unit := do
  printPendingCost g
  printCombatAssignment g
  printLegendRule g
  printTriggerOrder g
  printLibrarySearch g viewer
  printLibraryPlacement g
  printObjectChoice g viewer
  printPlayerChoice g
  printAdditionalCostChoice g
  printAlternativeCastChoice g
  printKickerChoice g
  printRepeatableCostChoice g
  printTeamworkChoice g
  printGiftChoice g
  printReplacementChoice g
  printIndentedBlock (randomPromptBlock g)

/-- Print log, zone, life, mana, and pending-prompt updates after a step. -/
def refreshAfterStep (before after : Game) (seen : Nat)
    (viewer : Option PlayerId := none) : IO Nat := do
  let seen ← printLog after seen viewer
  printChangedZones before after viewer
  printChangedLife before after
  printChangedMana before after
  printPendingPrompt after viewer
  return seen

def printState (g : Game) (viewer : Option PlayerId := none) : IO Unit := do
  IO.println ""
  IO.println (snapshot g viewer)
  IO.println ""

def printEngineBanner : IO Unit := do
  IO.println s!"Mtg.Engine ({Rules.identification})"
  IO.println s!"Rules source: {Rules.sourceUrl}"
  IO.println ""

/-- Announce which deck each player is using. -/
def deckAssignmentLine (p : DemoPlayer) : String :=
  match p.deck with
  | .welcome c => s!"{p.name} uses the {c.englishName} Hobbit Welcome Deck."
  | .standard s => s!"{p.name} uses the {s.displayName} deck ({s.id})."
  | .file path => s!"{p.name} uses the deck list {path}."

def printDeckAssignments (players : Array DemoPlayer) : IO Unit := do
  for p in players do
    IO.println (deckAssignmentLine p)
  IO.println ""

/-- Load built-in decks and any `--deck` files into seats. -/
def loadSeats (players : Array DemoPlayer) : IO (Except String (Array Seat)) := do
  let mut seats : Array Seat := #[]
  for p in players do
    match p.deck with
    | .welcome c =>
      seats := seats.push { name := p.name, deck := hobbitDeck c }
    | .standard s =>
      seats := seats.push { name := p.name, deck := s.deck, sideboard := s.sideboard }
    | .file path =>
      match (← loadDeckListFile path) with
      | .error e => return .error e
      | .ok (cards, sideboard) =>
        seats := seats.push { name := p.name, deck := cards, sideboard }
  return .ok seats

/-- Create the demo game and RNG after the starting player is known (CR 103.1). -/
def startGameWithRng (seed : UInt64) (startingPlayer : Option Nat := some 0)
    (seats : Array Seat := demoSeats) (norandom : Bool := false)
    (constructed : Bool := false) : IO (Game × { r : Rng // r.state ≠ 0 }) := do
  match h : Start.startWithRng { seats, format := demoFormat constructed, seed, startingPlayer, norandom } with
  | .error e =>
    IO.eprintln s!"Failed to start game: {e}"
    throw (IO.userError e)
  | .ok (g, rng) =>
    return (g, ⟨rng, Start.startWithRng_ok_rng_ne_zero _ g rng h⟩)

/-- Print the opening log and board after the game has started. -/
def printOpening (g : Game) (viewer : Option PlayerId := none) : IO Unit := do
  let _ ← printLog g 0 viewer
  printState g viewer
  printPendingPrompt g viewer

/-- Start a demo game, print the opening snapshot, and return the game and RNG. -/
def startDemoWithRng (seed : UInt64) (startingPlayer : Option Nat := some 0)
    (viewer : Option PlayerId := none)
    (seats : Array Seat := demoSeats) (norandom : Bool := false)
    (constructed : Bool := false) : IO (Game × { r : Rng // r.state ≠ 0 }) := do
  let (g, rng) ← startGameWithRng seed startingPlayer seats norandom constructed
  printOpening g viewer
  return (g, rng)

def helpInteractive (controlAll : Bool := false)
    (you : String := "the first player") : String :=
  let viewWho := if controlAll then "the acting player" else you
  s!"Commands:
  help                 Show this help
  first <name>         Choose who takes the first turn (CR 103.1)
  shuffle [id...]      Supply a library shuffle (bottom first); no ids keeps the current order
  order [id...]        Supply the order of cards for a random rearrangement
  pick <id>            Choose the object selected by a random event
  random <n>           Supply a 0-based index for a random roll
  flip heads|tails     Supply a coin toss
  state                Print the board
  visible              Print only information {viewWho} can see (CR 400.2)
  visible on           Use {viewWho}'s view for state and later updates
  visible off          Show full information in state and later updates
  keep                 Keep this opening hand (CR 103.5)
  keep <id>            Choose which legendary permanent to keep (CR 704.5j)
  stack <id> [id...]   Put waiting triggered abilities on the stack in that source order (CR 603.3b)
  mulligan             Declare a mulligan; taken after all declarations (CR 103.5 / 103.5c)
  bottom <id> [id...]  Put cards on the bottom after a mulligan (or bare bottom / top for library placement)
  top                  Put the pending card on top of its owner's library
  pass                 Pass priority
  your turn            Pass until combat of the next turn if that turn is not yours (only you pass; uses noattack)
  my turn              Pass until the main phase of the next turn if that turn is yours (only you pass; uses noattack)
  main phase           Pass until the next main phase (only you pass; uses noattack)
  attack step          Pass until the next declare attackers step (only you pass)
  ignore               Pass until your next main phase (never interrupted; only you pass; uses noattack)
  pay                  Pay a proposed spell, ability, ward, or optional cost (CR 601.2h)
  autopay              Tap mana sources and pay the current cost (CR 601.2g–h)
  pay-extra            Pay extra mana as an additional cost (CR 601.2b)
  pay-life [<n>]       Pay n life (default 1) to add n \{C} (Channel, CR 605.3), or pay life as an additional cost (CR 601.2b)
  forage               Choose to forage as an additional cost (CR 601.2b / 701.61)
  behold               Choose to behold as an additional cost (CR 601.2b / 701.4)
  blight               Choose to blight as an additional cost (CR 601.2b / 701.68)
  sacrifice <id>       Sacrifice a creature or artifact to pay a cost, a creature a resolved trigger requires, or a creature as a resolving effect
  sacrifice            Choose to sacrifice as an additional cost (CR 601.2b)
  play <id> [back]     Play a land (or modal double-faced land back face with `back`, CR 712.8b)
  tap <id> [id...] [color]  Tap listed permanents for mana (optional W/U/B/R/G/C)
  mana <id> <n> [mana|none] [id...]  Activate mana ability n (1-based) of an object, adding the listed mana (e.g. WWU, or none/0 for zero mana); list objects paying its sacrifice, discard, or tap costs
  activate <id> [n]    Begin activating an ability (or turning a face-down permanent face up). n is 1-based when an object has more than one
  unlock <id> [left|right]  Unlock a locked door of a Room permanent you control as a special action (CR 116.2m / 709.5)
  suspend <id>         Exile a card with suspend from your hand as a special action (CR 702.62a / 116.2f)
  foretell <id>        Pay \{2} and exile a card with foretell from your hand face down (CR 702.143a / 116.2h)
  plot <id> [printed|library]  Pay a card's plot cost and exile it face up as plotted (CR 702.170a / 116.2k)
  companion            Pay \{3} at sorcery speed to put your companion into hand (CR 702.139a / 116.2g)
  mode <n>             Choose a 1-based mode for a modal spell, ability, or indexed choice, or enter a literal number for numeric prompts (CR 601.2b / 700.2)
  x <n>                Choose a value for X (CR 107.3a / 601.2b), or enter a literal number for numeric prompts
  cast <id>            Begin casting a spell (CR 601.2a)
  cast <id> adventure  Cast an adventurer card as its Adventure (CR 716.3)
  cast <id> omen       Cast an omen card as its Omen (CR 721.3)
  cast <id> back       Cast the back face of a modal double-faced card (CR 712.8b)
  cast <id> prototype  Cast a prototype card as a prototyped spell (CR 702.160)
  cast <id> right      Cast the right half of a split card (CR 709.3a)
  cast <id> fuse       Cast both halves of a split card with fuse from hand (CR 702.102a)
  cast <id> sneak <attacker>  Cast for the sneak cost, returning that unblocked attacker to hand
  cast <id> beam <creature>   Cast from graveyard for its beam me up cost, returning that creature to hand
  alt [none]           Use a spell's alternative casting cost (morph, evoke, overload, etc.), or pay normal cost with alt none / decline (CR 118.9a)
  kick [<n>|none]      Pay a spell's kicker cost (or multikicker <n> times), or decline with kick none / decline (CR 702.33)
  squad [<n>|none]     Pay a spell's squad cost <n> times (bare squad pays once), or decline with squad none / decline (CR 702.157)
  replicate [<n>|none] Pay a spell's replicate cost <n> times (bare replicate pays once), or decline with replicate none / decline (CR 702.56)
  repeat [<n>|none]    Pay any repeatable optional additional cost <n> times, or decline with repeat none / decline (CR 601.2b)
  teamwork [none]      Announce a spell's teamwork cost, or decline with teamwork none / decline (CR 702.194)
  gift [name|opponent|none]  Promise a gift to an opponent while casting a spell with gift, or decline with gift none (CR 702.174)
  target <id|name|opponent> [n] ...  Announce every target of one “target” word together (CR 601.2c); n is damage when dividing (CR 601.2d)
  scry                 Finish scrying; keep looked-at cards on top
  scry top <id>...     Put listed cards on top (last = new top); rest go to the bottom
  scry bottom <id>...  Put listed cards on the bottom (first = new bottom); rest stay on top
  scry top <id>... bottom <id>...  Choose both piles and their orders (CR 701.22)
  surveil              Finish surveilling; keep looked-at cards on top
  surveil top <id>...  Keep listed cards on top (last = new top); rest go to the graveyard
  surveil graveyard <id>...  Put listed cards into the graveyard in that order; rest stay on top
  surveil top <id>... graveyard <id>...  Choose both piles and their orders (CR 701.25)
  fateseal             Finish fatesealing; keep looked-at cards on top of the opponent's library
  fateseal top <id>...  Put listed cards on top (last = new top); rest go to the bottom
  fateseal bottom <id>...  Put listed cards on the bottom (first = new bottom); rest stay on top
  fateseal top <id>... bottom <id>...  Choose both piles and their orders (CR 701.29)
  convoke <id> [id...]  Tap those creatures to help pay for the spell (CR 702.51)
  improvise <id> [id...]  Tap those artifacts to help pay for the spell (CR 702.126)
  waterbend [<id>...|none]  Tap artifacts/creatures to help pay a waterbend cost (or none for pure mana, CR 701.67)
  proliferate [id|name|opponent ...]  Give each chosen permanent and player another counter of each kind it has (CR 701.34)
  timetravel           Finish time traveling, choosing nothing (CR 701.56)
  timetravel [add <id>...] [remove <id>...]  Put or remove a time counter on chosen permanents/suspended cards (CR 701.56)
  discard <id>         Discard a card (CR 701.9), or pay an additional cost
  discard              Choose to discard as an additional cost (CR 601.2b)
  attach <id>          Attach that Equipment you control
  connive              Have the entering Villain connive (Baron Strucker)
  decline              Decline an optional discard, attach, cast, put, connive, gift, library search, kicker, alternative cast, squad, replicate, teamwork, replacement payment (such as paying life as a land enters), or choose no target
  accept               Agree to an optional action (such as an alternative cast, teamwork, paying life as a land enters, or searching your library)
  choose <id> [id...]  Choose cards or permanents an effect asks for (or `choose none` for an empty selection)
  attack               Attack with every creature that can
  attack <id> [id...]  Attack with the listed creatures
  attack [id...] [at] <name|opponent>  Attack those (or all that can) at that player
  attack <id> [at] <name> <id> [at] <name> ...  Each listed creature attacks that player
  attack <id> at <planeswalker|battle id>  Attack that planeswalker or battle
  attack [id...] ... exert [id...]  Exert listed (or all declared) attacking creatures (CR 701.43)
  name <card name>     Name a card, creature type, or option when asked (Meddling Mage)
  noattack             Declare no attackers
  block                Block each attacker with a legal unused blocker
  block <b> <a> [...]  Assign listed blocker/attacker pairs
  noblock              Declare no blockers
  assign               Use the default combat damage assignment (CR 510.1)
  assign <s> <t> <n> [...]  Divide combat damage: source, creature/planeswalker/battle/defending player, amount (CR 510.1c–d)
  concede              Concede
  quit                 Exit
"

def helpChooseFirst : String :=
  "Commands:
  help                 Show this help
  first <name>         Choose who takes the first turn (CR 103.1)
  quit                 Exit
"

/-- A line that starts with `--` is additional flags, not a game command. -/
def isFlagLine (s : String) : Bool :=
  s.startsWith "--"

/-- Flags and remaining commands from an `--input` file. -/
structure InputScript where
  flags : List String
  commands : List String

/-- Split trimmed non-empty lines into flag lines and commands. -/
def inputScriptFromLines (lines : Array String) : InputScript :=
  let trimmed := lines.toList.map (fun s => s.trimAscii.copy) |>.filter (fun s => !s.isEmpty)
  {
    flags := trimmed.filter isFlagLine
    commands := trimmed.filter (fun s => !isFlagLine s)
  }

/-- Non-empty trimmed commands from an input file (one command per line).
Flag lines that start with `--` are omitted. -/
def commandsFromLines (lines : Array String) : List String :=
  (inputScriptFromLines lines).commands

/-- Command-line tokens from flag lines in `--input`. -/
def flagTokens (flagLines : List String) : List String :=
  flagLines.foldl (fun acc line => acc ++ commandTokens (line.splitOn " ")) []

/-- Load `--input` flags and commands, or empty lists when no file was given. -/
def loadInputScript (inputFile : Option String) : IO (Except String InputScript) := do
  match inputFile with
  | none => return .ok { flags := [], commands := [] }
  | some path =>
    try
      let lines ← IO.FS.lines path
      return .ok (inputScriptFromLines lines)
    catch e =>
      return .error s!"Failed to read input file {path}: {e}"

/-- True when `--input` and `--output` name the same file. -/
def sameInputOutput (inputFile outputFile : Option String) : Bool :=
  match inputFile, outputFile with
  | some i, some o => i == o
  | _, _ => false

/-- Write flags from `--input` at the start of `--output` only when they are
different files. Same-file sessions already contain those lines. -/
def shouldWriteInputFlags (sameFile : Bool) (flags : List String) : Bool :=
  !sameFile && !flags.isEmpty

/-- When input and output are the same file, commands already loaded from the
file stay there; only new console commands are appended. -/
def shouldRecordCommand (sameFile : Bool) (fromInput : Bool) : Bool :=
  !(sameFile && fromInput)

/-- Inspection and session commands never change the game, so they are not
written to `--output`. -/
def isNonStateCommand (cmd : String) : Bool :=
  match cmd with
  | "help" | "state" | "visible" | "quit" | "exit" => true
  | _ => false

/-- Session commands that do not change the game and may appear in a check
script. `quit` / `exit` stop a live session, so they fail a completeness check. -/
def isCheckSkipCommand (cmd : String) : Bool :=
  cmd == "help" || cmd == "state" || cmd == "visible"

/-- Consume `first <name>` when the console user would choose the starting
player (CR 103.1). Session-only lines before that command are ignored. -/
def takeStartingPlayer (seats : Array Seat) (humanChooses : Bool) (decider : Nat)
    (commands : List String) : Except String (Nat × List String) :=
  if !humanChooses then
    .ok (decider, commands)
  else
    match commands with
    | [] => .error "Missing first <name> (CR 103.1)"
    | line :: rest =>
      let parts := line.splitOn " "
      let cmd := parts.headD ""
      if isCheckSkipCommand cmd then
        takeStartingPlayer seats humanChooses decider rest
      else if cmd == "quit" || cmd == "exit" then
        .error "Game is not complete"
      else if cmd == "first" then
        match parseFirstPlayer seats (parts.drop 1) with
        | .error e => .error e
        | .ok idx => .ok (idx, rest)
      else
        .error "Choose who takes the first turn (CR 103.1): first <name>"

/-- One-line result used by `--check`. -/
def describeCheckResult (g : Game) : String :=
  match g.result with
  | some (.won p) => s!"Winner: {g.playerName p}"
  | some .draw => "The game is a draw."
  | none => "Game is not complete"

/-- Print the finished game's result: the winner or a draw. -/
def printResult (g : Game) : IO Unit :=
  match g.result with
  | some (.won p) => IO.println s!"Winner: {g.playerName p}"
  | some .draw => IO.println "The game is a draw."
  | none => pure ()

/-- Write a command to `--output` only when it was accepted as a game action
and is not already stored because `--input` is the same path. Incorrect
commands and session commands such as `state` and `quit` are omitted. -/
def shouldWriteOutput (sameFile fromInput accepted : Bool) (cmd : String) : Bool :=
  accepted && !isNonStateCommand cmd && shouldRecordCommand sameFile fromInput

/-- Next console command: remaining file lines first, then stdin. File lines
are echoed after the prompt so a replay looks like a typed session. -/
def nextCommandLine (pending : List String) : IO (String × List String) := do
  match pending with
  | line :: rest =>
    IO.println line
    return (line, rest)
  | [] =>
    let stdin ← IO.getStdin
    return ((← stdin.getLine).trimAscii.copy, [])

/-- Next command from `--input` or the console. The third result is whether
the line came from the input file. -/
def nextSessionCommand (pending : List String) :
    IO (String × List String × Bool) := do
  let fromInput := !pending.isEmpty
  let (line, rest) ← nextCommandLine pending
  return (line, rest, fromInput)

/-- Open `--output` for writing, or `none` when no file was given. `append`
keeps existing contents (used when the file is also `--input`). -/
def openOutputFile (outputFile : Option String) (append : Bool := false) :
    IO (Except String (Option IO.FS.Handle)) := do
  match outputFile with
  | none => return .ok none
  | some path =>
    try
      let mode := if append then IO.FS.Mode.append else IO.FS.Mode.write
      let h ← IO.FS.Handle.mk path mode
      return .ok (some h)
    catch e =>
      return .error s!"Failed to write output file {path}: {e}"

/-- Append a command to the `--output` file, if any. -/
def recordCommand (output : Option IO.FS.Handle) (line : String) : IO Unit := do
  match output with
  | none => pure ()
  | some h =>
    h.putStrLn line
    h.flush

/-- Append an accepted game-state command to `--output`, unless it is already
in the file because `--input` is the same path. -/
def recordAcceptedCommand (output : Option IO.FS.Handle)
    (sameFile fromInput : Bool) (line : String) : IO Unit := do
  if shouldWriteOutput sameFile fromInput true ((line.splitOn " ").headD "") then
    recordCommand output line

/-- Write flags read from `--input` to `--output` when they are different files. -/
def recordInputFlags (output : Option IO.FS.Handle) (sameFile : Bool)
    (flags : List String) : IO Unit := do
  if shouldWriteInputFlags sameFile flags then
    for line in flags do
      recordCommand output line

/-- Parse a Hobbit Welcome Deck color name or letter. -/
def parseWelcomeDeck (token : String) : Except String Color :=
  match token.map Char.toLower with
  | "w" | "white" => .ok .white
  | "u" | "blue" => .ok .blue
  | "b" | "black" => .ok .black
  | "r" | "red" => .ok .red
  | "g" | "green" => .ok .green
  | _ => .error s!"Unknown Welcome Deck: {token} (white, blue, black, red, or green)"

/-- A path token: has an extension or a directory separator. -/
def looksLikeDeckFile (token : String) : Bool :=
  token.contains '.' || token.contains '/' || token.contains '\\'

/-- A Welcome Deck color, a built-in Standard deck ID, or a deck list file path. -/
def parseDemoDeck (token : String) : Except String DemoDeck :=
  match parseWelcomeDeck token with
  | .ok c => .ok (.welcome c)
  | .error _ =>
    match parseStandardDeck token with
    | .ok s => .ok (.standard s)
    | .error _ =>
      if looksLikeDeckFile token then .ok (.file token)
      else
        .error s!"Unknown deck: {token} (white, blue, black, red, green, azorius-momo, 4c-control, azorius-momo-vs-4c-control, 4c-control-vs-azorius-momo, or a deck list file)"

structure DemoOptions where
  interactive : Bool
  multiplayer : Bool
  playerView : Bool
  norandom : Bool
  /-- Constructed play (CR 100.2a) when true; limited play (CR 100.2b) otherwise. -/
  constructed : Bool
  seed : UInt64
  fuel : Nat
  inputFile : Option String
  inputFiles : Array String := #[]
  outputFile : Option String
  /-- Replay `--input` and require a finished legal game. -/
  check : Bool
  players : Array DemoPlayer
  /-- Seat who chooses who takes the first turn (CR 103.1). `none` is random. -/
  decides : Option Nat

/-- Raw flag values before player-name validation. `seed` / `fuel` are `none`
until those flags appear, so input-file flags can fill the defaults. -/
structure DemoFlagValues where
  interactive : Bool
  multiplayer : Bool
  playerView : Bool
  norandom : Bool
  constructed : Bool
  seed : Option UInt64
  fuel : Option Nat
  inputFile : Option String
  inputFiles : Array String := #[]
  outputFile : Option String
  check : Bool
  names : Array String
  decks : Array DemoDeck
  decidesName : Option String
  /-- True when `--auto`, `--interactive`, or `--multiplayer` was given. -/
  modeSet : Bool

private def defaultFlagValues : DemoFlagValues :=
  {
    interactive := false
    multiplayer := false
    playerView := false
    norandom := false
    constructed := false
    seed := none
    fuel := none
    inputFile := none
    inputFiles := #[]
    outputFile := none
    check := false
    names := #[]
    decks := #[]
    decidesName := none
    modeSet := false
  }

@[noinline] private def parseFlagBoolOrModeStep (v : DemoFlagValues) :
    List String → Option (Except String (DemoFlagValues × List String))
  | "--" :: xs => some (.ok (v, xs))
  | "--help" :: _ => some (.error "help")
  | "--auto" :: xs =>
    some (.ok ({ v with interactive := false, multiplayer := false, modeSet := true }, xs))
  | "--interactive" :: xs =>
    some (.ok ({ v with interactive := true, multiplayer := false, modeSet := true }, xs))
  | "--multiplayer" :: xs =>
    some (.ok ({ v with interactive := true, multiplayer := true, modeSet := true }, xs))
  | "--visible" :: xs => some (.ok ({ v with playerView := true }, xs))
  | "--norandom" :: xs => some (.ok ({ v with norandom := true }, xs))
  | "--constructed" :: xs => some (.ok ({ v with constructed := true }, xs))
  | "--check" :: xs => some (.ok ({ v with check := true }, xs))
  | _ => none

@[noinline] private def parseFlagValueStep (v : DemoFlagValues) :
    List String → Except String (DemoFlagValues × List String)
  | "--decides" :: name :: xs =>
    if name.startsWith "--" then .error "Missing player name for --decides"
    else .ok ({ v with decidesName := some name }, xs)
  | "--decides" :: [] => .error "Missing player name for --decides"
  | "--input" :: path :: xs =>
    if path.startsWith "--" then .error "Missing input file path"
    else .ok ({ v with inputFile := some path, inputFiles := v.inputFiles.push path }, xs)
  | "--input" :: [] => .error "Missing input file path"
  | "--output" :: path :: xs =>
    if path.startsWith "--" then .error "Missing output file path"
    else .ok ({ v with outputFile := some path }, xs)
  | "--output" :: [] => .error "Missing output file path"
  | "--seed" :: n :: xs =>
    match n.toNat? with
    | none => .error s!"Bad seed: {n}"
    | some s => .ok ({ v with seed := some (UInt64.ofNat s) }, xs)
  | "--fuel" :: n :: xs =>
    match n.toNat? with
    | none => .error s!"Bad fuel: {n}"
    | some f => .ok ({ v with fuel := some f }, xs)
  | "--name" :: name :: xs =>
    if name.startsWith "--" then .error "Missing player name"
    else .ok ({ v with names := v.names.push name }, xs)
  | "--name" :: [] => .error "Missing player name"
  | "--deck" :: token :: xs =>
    if token.startsWith "--" then
      .error "Missing deck color, built-in deck ID, or deck list file"
    else
      match parseDemoDeck token with
      | .error e => .error e
      | .ok d => .ok ({ v with decks := v.decks.push d }, xs)
  | "--deck" :: [] => .error "Missing deck color, built-in deck ID, or deck list file"
  | x :: _ => .error s!"Unknown argument: {x}"
  | [] => .ok (v, [])

private theorem parseFlagBoolOrModeStep_length_lt (v v' : DemoFlagValues)
    (args rest : List String)
    (h : parseFlagBoolOrModeStep v args = some (.ok (v', rest))) :
    rest.length < args.length := by
  unfold parseFlagBoolOrModeStep at h
  split at h <;> simp at h
  all_goals rcases h with ⟨_, rfl⟩; simp

private theorem parseFlagValueStep_length_lt (v v' : DemoFlagValues)
    (args rest : List String) (hne : args ≠ [])
    (h : parseFlagValueStep v args = .ok (v', rest)) :
    rest.length < args.length := by
  unfold parseFlagValueStep at h
  split at h
  · split at h
    · cases h
    · cases h; simp only [List.length_cons]; omega
  · cases h
  · split at h
    · cases h
    · cases h; simp only [List.length_cons]; omega
  · cases h
  · split at h
    · cases h
    · cases h; simp only [List.length_cons]; omega
  · cases h
  · split at h
    · cases h
    · cases h; simp only [List.length_cons]; omega
  · split at h
    · cases h
    · cases h; simp only [List.length_cons]; omega
  · split at h
    · cases h
    · cases h; simp only [List.length_cons]; omega
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; simp only [List.length_cons]; omega
  · cases h
  · cases h
  · exact absurd rfl hne

private def parseFlagListAux (v : DemoFlagValues) :
    (args : List String) → Except String DemoFlagValues
  | [] => .ok v
  | a :: tl =>
    match h1 : parseFlagBoolOrModeStep v (a :: tl) with
    | some (.error e) => .error e
    | some (.ok (v', rest)) =>
      have _ : rest.length < (a :: tl).length := parseFlagBoolOrModeStep_length_lt v v' (a :: tl) rest h1
      parseFlagListAux v' rest
    | none =>
      match h2 : parseFlagValueStep v (a :: tl) with
      | .error e => .error e
      | .ok (v', rest) =>
        have _ : rest.length < (a :: tl).length :=
          parseFlagValueStep_length_lt v v' (a :: tl) rest (List.cons_ne_nil a tl) h2
        parseFlagListAux v' rest
termination_by args => args.length

/-- Parse flag tokens without checking that `--input` / `--visible` have a mode. -/
def parseFlagList (args : List String) : Except String DemoFlagValues :=
  parseFlagListAux defaultFlagValues args

/-- Merge CLI flags with additional flags from `--input`. File flags override
mode, seed, fuel, players, and `--decides` when present. `--visible`,
`--norandom`, and `--constructed` are enabled if either side sets them.
`--input` / `--output` stay on the CLI. -/
def mergeFlagValues (cli file : DemoFlagValues) : DemoFlagValues :=
  {
    interactive := if file.modeSet then file.interactive else cli.interactive
    multiplayer := if file.modeSet then file.multiplayer else cli.multiplayer
    playerView := cli.playerView || file.playerView
    norandom := cli.norandom || file.norandom
    constructed := cli.constructed || file.constructed
    seed :=
      match file.seed with
      | some s => some s
      | none => cli.seed
    fuel :=
      match file.fuel with
      | some n => some n
      | none => cli.fuel
    inputFile := cli.inputFile
    inputFiles := cli.inputFiles
    outputFile := cli.outputFile
    check := cli.check || file.check
    names := if file.names.isEmpty then cli.names else file.names
    decks := if file.decks.isEmpty then cli.decks else file.decks
    decidesName :=
      match file.decidesName with
      | some n => some n
      | none => cli.decidesName
    modeSet := file.modeSet || cli.modeSet
  }

/-- Apply defaults and reject illegal flag combinations. -/
def finishOptions (v : DemoFlagValues) : Except String DemoOptions :=
  -- `--check` replays every player's commands, so it is multiplayer unless
  -- `--interactive` or `--multiplayer` already selected a mode.
  let interactive := if v.check && !v.interactive then true else v.interactive
  let multiplayer := if v.check && !v.interactive then true else v.multiplayer
  if v.check && v.inputFile.isNone then
    .error "--check requires --input"
  else if v.playerView && !interactive then
    .error "--visible requires --interactive or --multiplayer"
  else if v.inputFile.isSome && !interactive && !v.norandom then
    .error "--input requires --interactive or --multiplayer"
  else if v.outputFile.isSome && !interactive && !v.norandom then
    .error "--output requires --interactive or --multiplayer"
  else
    match playersFromFlags v.names v.decks with
    | .error e => .error e
    | .ok players =>
      let seed := v.seed.getD 20260807
      let fuel := v.fuel.getD 800
      match v.decidesName with
      | none =>
        .ok {
          interactive := interactive
          multiplayer := multiplayer
          playerView := v.playerView
          norandom := v.norandom
          constructed := v.constructed
          seed := seed
          fuel := fuel
          inputFile := v.inputFile
          outputFile := v.outputFile
          check := v.check
          players := players
          decides := none
        }
      | some name =>
        match parsePlayerName (seatsFromPlayers players) name with
        | .error e => .error e
        | .ok i =>
          .ok {
            interactive := interactive
            multiplayer := multiplayer
            playerView := v.playerView
            norandom := v.norandom
            constructed := v.constructed
            seed := seed
            fuel := fuel
            inputFile := v.inputFile
            outputFile := v.outputFile
            check := v.check
            players := players
            decides := some i
          }

def parseArgs (args : List String) : Except String DemoOptions :=
  match parseFlagList args with
  | .error e => .error e
  | .ok v => finishOptions v

/-- Merge pre-parsed CLI flag values with additional flags from `--input`. -/
def mergeArgsWithFlags (cli : DemoFlagValues) (flagLines : List String) : Except String DemoOptions :=
  match parseFlagList (flagTokens flagLines) with
  | .error e => .error e
  | .ok file => finishOptions (mergeFlagValues cli file)

/-- Parse the command line together with additional flags from `--input`. -/
def parseArgsWithFlags (args flagLines : List String) : Except String DemoOptions :=
  match parseFlagList args with
  | .error e => .error e
  | .ok cli => mergeArgsWithFlags cli flagLines

/-- Usage for reporting who was chosen at random to decide (CR 103.1). -/
def decidesUsage (players : Array DemoPlayer) : String :=
  let names := String.intercalate " or " (players.toList.map (·.name))
  s!"usage: decides <name> ({names})"

def helpChooseDecider (players : Array DemoPlayer) : String :=
  s!"Commands:
  help                 Show this help
  decides <name>       Who was chosen at random to decide who takes the first turn
  quit                 Exit

{decidesUsage players}
"

def parseDecider (players : Array DemoPlayer) (tokens : List String) : Except String Nat :=
  match commandTokens tokens with
  | [name] => parsePlayerName (seatsFromPlayers players) name
  | _ => .error (decidesUsage players)

def printUsageError (e : String) : IO UInt32 := do
  if e == "help" then
    IO.println usage
    return 0
  else
    IO.eprintln e
    IO.println usage
    return 1
