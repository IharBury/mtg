import Mtg.Demo
import Mtg.Engine.Tests.DemoFixtures
import Mtg.Engine.Tests.SharedFixtures

/-! ## Consolidated from `Check5.lean` -/

namespace MtgDemoCheck5

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match applyIgnore Tests.afterDraw ⟨0⟩ [] with
  | .error _ => false
  | .ok r =>
    match r.game.apply ⟨1⟩ .pass with
    | .error _ => false
    | .ok g2 =>
      g2.step == .beginningOfCombat &&
        match applyIgnore g2 ⟨0⟩ [] with
        | .ok r2 =>
          r2.commands == #["pass"] && r2.game.hasPriority ⟨1⟩
        | .error _ => false


#guard isFlagLine "--visible"

#guard !isFlagLine "first Chandra"

#guard commandsFromLines #["", "  \t  "] == []

#guard (inputScriptFromLines #["--visible", "keep", "pass"]).commands == ["keep", "pass"]

#guard (inputScriptFromLines #["  --visible  ", "", "keep"]).flags == ["--visible"]

#guard flagTokens ["--decides", "Nissa"] == ["--decides", "Nissa"]

#guard !sameInputOutput none (some "session.txt")

#guard shouldWriteInputFlags false ["--seed 42", "--visible"]

#guard shouldRecordCommand false false

#guard isNonStateCommand "state"

#guard isNonStateCommand "visible"

#guard !isNonStateCommand "play"


#guard !isCheckSkipCommand "keep"


#guard
  match takeStartingPlayer demoSeats true 0 [] with
  | .error msg => msg == "Missing first <name> (CR 103.1)"
  | _ => false


#guard
  match replayCompleteGame Tests.started [] with
  | .error msg => msg == "Game is not complete"
  | .ok _ => false


#guard
  match replayCompleteGame Tests.started ["not-a-command"] with
  | .error msg => msg == "Invalid command `not-a-command`: Unknown command: not-a-command"
  | .ok _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["attack step", "concede"] with
  | .ok g' =>
    match g'.result with
    | some (.won p) =>
      p == ⟨0⟩ && g'.log.any (fun s => Tests.mentions s "Nissa concedes") &&
        !g'.log.any (fun s => Tests.mentions s "declare attackers")
    | _ => false
  | .error _ => false


#guard
  match replayCompleteGame Tests.afterDraw ["ignore now"] with
  | .error msg => msg == s!"Invalid command `ignore now`: {ignoreUsage}"
  | .ok _ => false


#guard
  let g0 := Tests.ogreDeclaredAttacker
  let ogre := Tests.namedPermanent g0 "Gray Ogre"
  let bears := Tests.namedPermanent g0 "Grizzly Bears"
  match replayCompleteGame g0
      ["main phase", "pass", s!"block {bears.id} {ogre.id}", "concede"] with
  | .ok g' =>
    g'.over && !g'.log.any (fun s => Tests.mentions s "postcombat main")
  | .error _ => false

-- `ignore` is not cancelled when the other player uses `main phase`.

#guard describeCheckResult (Tests.started.record (GameEvent.gameEnded Tests.started.turnNumber (.won ⟨0⟩))) == "Winner: Chandra"

#guard shouldWriteOutput false false true "first"

#guard !shouldWriteOutput false false true "state"

#guard !shouldWriteOutput false false true "visible"

#guard shouldAutoPay Tests.targetedBolt []

#guard !shouldAutoPay Tests.paidHunter []

#guard shouldAutoPay Tests.proposedBauble []

#guard shouldAutoPay Tests.titaniaPaidDiscard []


#guard shouldAutoPass Tests.started []

#guard
  let g := Tests.readyToDeclareAttackers.objects.foldl
    (fun g o => Tests.setTapped g o.id true)
    Tests.readyToDeclareAttackers
  shouldAutoNoAttack g []

#guard
  let g := Tests.readyToDeclareBlockers.objects.foldl (fun g o =>
    if g.controlledBy o ⟨1⟩ then Tests.setTapped g o.id true else g)
    Tests.readyToDeclareBlockers
  !shouldAutoNoBlock g ["noblock"]

#guard !shouldAutoTarget Tests.proposedSmite ["target opponent"]

end MtgDemoCheck5

/-! ## Consolidated from `Check6.lean` -/

namespace MtgDemoCheck6

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard shouldAutoTarget Tests.proposedEquip []

#guard targetCommand Tests.proposedBolt ⟨0⟩ (Target.player ⟨1⟩) == "target opponent"

#guard (autoTargetStep? Tests.proposedBolt []).isNone

#guard
  let tid := (Tests.namedPermanent Tests.proposedSmite "Grizzly Bears").id
  match autoTargetStep? Tests.proposedSmite [] with
  | some (.ok (_, cmd)) =>
    let parts := cmd.splitOn " "
    match applyInteractiveAsActor Tests.proposedSmite (parts.headD "") (parts.drop 1) with
    | .ok g' => g'.stack.back!.targets == #[Target.permanent tid]
    | .error _ => false
  | _ => false


#guard looksLikeDeckFile "alice.txt"

#guard !looksLikeDeckFile "red"


#guard deckAssignmentLine { name := "Chandra", deck := .welcome .red } ==
  "Chandra uses the red Hobbit Welcome Deck."

#guard
  match parseArgs ["--multiplayer"] with
  | .ok opt => opt.interactive && opt.multiplayer && !opt.playerView
  | _ => false


#guard
  match parseArgs ["--visible"] with
  | .error msg => msg == "--visible requires --interactive or --multiplayer"
  | .ok _ => false


#guard
  match parseArgs ["--input", "opening.txt"] with
  | .error msg => msg == "--input requires --interactive or --multiplayer"
  | .ok _ => false


#guard
  match parseArgs [] with
  | .ok opt => !opt.constructed
  | _ => false


#guard
  match parseArgsWithFlags [] ["--constructed"] with
  | .ok opt => opt.constructed
  | _ => false


#guard
  match Start.start (demoConfig 1) with
  | .ok g => g.format == .limited
  | .error _ => false


#guard
  match parseArgsWithFlags ["--norandom", "--input", "opening.txt"] ["--norandom"] with
  | .ok opt => opt.norandom
  | _ => false


#guard
  match parseArgs ["--check", "--multiplayer", "--input", "foo.txt"] with
  | .ok opt => opt.check && opt.interactive && opt.multiplayer
  | _ => false

end MtgDemoCheck6

/-! ## Consolidated from `Check7.lean` -/

namespace MtgDemoCheck7

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match parseArgs ["--check", "--input", "foo.txt"] with
  | .ok opt =>
    match checkCompleteGame opt demoSeats ["first Chandra", "keep", "keep", "concede"] with
    | .ok g => g.over && describeCheckResult g == "Winner: Nissa"
    | .error _ => false
  | _ => false


#guard
  match parseArgs ["--interactive", "--input", "--visible"] with
  | .error msg => msg == "Missing input file path"
  | .ok _ => false


#guard
  match parseArgs ["--interactive", "--input", "opening.txt", "--output", "session.txt"] with
  | .ok opt => opt.inputFile == some "opening.txt" && opt.outputFile == some "session.txt"
  | _ => false


#guard
  match parseArgs ["--auto", "--output", "session.txt"] with
  | .error msg => msg == "--output requires --interactive or --multiplayer"
  | .ok _ => false

end MtgDemoCheck7

/-! ## Consolidated from `Check8.lean` -/

namespace MtgDemoCheck8

open Mtg.Engine
open Mtg.Engine.Catalog
open Mtg.Engine.Game
open Mtg.Demo
open Mtg.Demo.Render

#guard
  match parseArgs ["--deck", "--seed", "1"] with
  | .error msg => msg == "Missing Welcome Deck color or deck list file"
  | .ok _ => false


#guard
  match parseArgs ["--chandra", "white"] with
  | .error msg => msg == "Unknown argument: --chandra"
  | .ok _ => false


#guard
  match parseArgs ["--multiplayer", "--decides", "Chandra"] with
  | .ok opt => opt.interactive && opt.multiplayer && opt.decides == some 0
  | _ => false


#guard
  match parseArgs [
      "--name", "Elspeth", "--deck", "white",
      "--name", "Jace", "--deck", "blue",
      "--decides", "Nissa"] with
  | .error msg => msg == "No player named Nissa"
  | .ok _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"] ["--visible"] with
  | .ok opt => opt.interactive && opt.playerView && opt.inputFile == some "opening.txt"
  | _ => false


#guard
  match parseArgsWithFlags ["--input", "opening.txt"] ["--interactive"] with
  | .ok opt => opt.interactive && !opt.multiplayer && opt.inputFile == some "opening.txt"
  | _ => false


#guard
  match parseArgsWithFlags
      ["--interactive", "--input", "opening.txt"]
      ["--name Elspeth --deck white", "--name Jace --deck blue"] with
  | .ok opt => opt.players == elspethJace
  | _ => false


#guard
  match parseDecider defaultDemoPlayers ["Nissa"] with
  | .ok 1 => true
  | _ => false

end MtgDemoCheck8
