import Mtg.Demo.Loop

/-!
# Mtg.Demo

Console demonstration of `Mtg.Engine`. Implementation is split across
`Mtg.Demo.Cli` (flags, decks, printing, script I/O), `Mtg.Demo.Commands`
(command parsers, scry/surveil, one-shot `autopay`), `Mtg.Demo.Shortcuts`
(pass-until and unique-choice automatic steps), and `Mtg.Demo.Loop`
(interactive REPL, `--auto`, and `--check` replay), while mana solving,
uniqueness probing, and priority-action legality live in `Mtg.Engine.Game`.
-/

def main (args : List String) : IO UInt32 := do
  match parseFlagList args with
  | .error e =>
    printUsageError e
  | .ok cli =>
    if cli.check && cli.inputFiles.size > 1 then
      runCheckBatch cli cli.inputFiles
    else
      match (← loadInputScript cli.inputFile) with
      | .error e =>
        IO.eprintln e
        return 1
      | .ok script =>
        match mergeArgsWithFlags cli script.flags with
        | .error e =>
          printUsageError e
        | .ok opt =>
          if opt.check then
            runCheck opt script.commands
          else
            let pending := script.commands
            let sameFile := sameInputOutput opt.inputFile opt.outputFile
            match (← openOutputFile opt.outputFile sameFile) with
            | .error e =>
              IO.eprintln e
              return 1
            | .ok output =>
              match (← loadSeats opt.players) with
              | .error e =>
                IO.eprintln e
                return 1
              | .ok seats =>
                recordInputFlags output sameFile script.flags
                printEngineBanner
                printDeckAssignments opt.players
                match (←
                  if opt.norandom && opt.decides.isNone then
                    chooseDecider opt.players pending output sameFile
                  else
                    pure (some (assignDecider opt.players opt.seed opt.decides, pending))) with
                | none => return 0
                | some (decider, pending) =>
                  let humanChooses :=
                    humanChoosesFirst opt.interactive opt.multiplayer decider
                  let atRandom := opt.decides.isNone
                  printFirstChooser opt.players decider atRandom (!humanChooses)
                  let strategy := demoStrategyFor opt.players seats
                  if opt.interactive then
                    match (←
                      if humanChooses then
                        chooseStartingPlayer seats decider
                          opt.multiplayer pending output sameFile
                      else
                        pure (some (decider, pending))) with
                    | none => return 0
                    | some (startIdx, pending) =>
                      let (g, rng) ← startGameWithRng opt.seed (some startIdx) seats opt.norandom
                        opt.constructed
                      printOpening g (currentView g opt.playerView opt.multiplayer)
                      interactiveLoop g opt.playerView opt.multiplayer pending output sameFile
                        opt.norandom rng.1 rng.2 (strategy := strategy)
                      return 0
                  else
                    let (g, rng) ←
                      startDemoWithRng opt.seed (some decider) (seats := seats)
                        (norandom := opt.norandom)
                        (constructed := opt.constructed)
                    runAuto g opt.fuel pending output sameFile opt.norandom rng.1 rng.2
                      (strategy := strategy)
                    return 0
