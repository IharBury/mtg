import Mtg.Demo.Commands

/-!
# Mtg.Demo.Shortcuts

Pass-until console shortcuts (`your turn`, `my turn`, `main phase`,
`attack step`, `ignore`), command dispatch (`applyInteractiveAction` /
`applyLoggedAction`), and automatic unique-choice steps (`shouldAutoPay`,
`shouldAutoPass`, `shouldAutoNoAttack`, `shouldAutoNoBlock`, `shouldAutoTarget`)
delegating legality and payment uniqueness to `Mtg.Engine.Game`.
-/

open Mtg.Engine
open Mtg.Engine.Game

/-- Target a pass-until shortcut stops at. -/
inductive PassUntilTarget where
  | nextTurnCombat
  | nextTurnMain
  | nextMain
  | nextDeclareAttackers
deriving DecidableEq, Repr

/-- Game after a pass-until shortcut, and the primitive lines `--output` records. -/
structure PassUntilResult where
  game : Game
  commands : Array String

def yourTurnUsage : String := "usage: your turn"
def myTurnUsage : String := "usage: my turn"
def mainPhaseUsage : String := "usage: main phase"
def attackStepUsage : String := "usage: attack step"

/-- The player who will be active on the next turn. -/
def nextTurnPlayer (g : Game) : PlayerId :=
  g.nextLiving g.activePlayer

/-- Whether `g` has reached the snapshot target from `startTurn` / `startStep`. -/
def reachedPassUntil (g : Game) (startTurn : Nat) (startStep : Step) :
    PassUntilTarget → Bool
  | .nextTurnCombat =>
    g.turnNumber > startTurn && g.step.isCombatPhase
  | .nextTurnMain =>
    g.turnNumber > startTurn && g.step.isMainPhase
  | .nextMain =>
    g.step.isMainPhase && !(g.turnNumber == startTurn && g.step == startStep)
  | .nextDeclareAttackers =>
    g.step == .declareAttackers &&
      !(g.turnNumber == startTurn && g.step == startStep)

/-- `your turn`, `my turn`, and `main phase` declare no attackers even when
creatures can attack. `attack step` still stops so attackers can be chosen. -/
def passUntilSkipsAttackers : PassUntilTarget → Bool
  | .nextDeclareAttackers => false
  | _ => true

/-- A primitive command the shortcut may issue without asking. `pass` when
someone has priority; `noattack` when `alwaysNoAttack` is set (`your turn`,
`my turn`, `main phase`, `ignore`) or when that is the sole legal declaration;
`noblock` only when that is the sole legal combat declaration (same rule as
the automatic console steps). `forceEmptyCombat` treats empty combat as
passing because another player accepted a pending shortcut. -/
def passUntilCommand? (g : Game) (forceEmptyCombat := false)
    (alwaysNoAttack := false) : Option String :=
  match g.pending, g.actor with
  | .none, some p =>
    if g.hasPriority p then some "pass" else none
  | .declareAttackers, some _ =>
    if forceEmptyCombat || alwaysNoAttack || !(g.battlefield.any g.canAttack) then
      some "noattack" else none
  | .declareBlockers, some _ =>
    if forceEmptyCombat || !hasLegalBlock g then some "noblock" else none
  | _, _ => none

/-- Apply one recorded pass-until line as the current actor. -/
def applyPassUntilLine (g : Game) (line : String) : Except String Game := do
  let p ← actingPlayer g
  match line with
  | "pass" => g.apply p .pass
  | "noattack" => g.apply p (.declareAttackers #[])
  | "noblock" => g.apply p (.declareBlockers #[])
  | _ => throw s!"Unknown pass-until command: {line}"

/-- Fuel for crossing a few turns of priority windows and empty combat. -/
def passUntilFuel : Nat := 200

/-- Kind of pending pass-until goal stored by the console and `--check` replay. -/
inductive PassUntilKind where
  | named (target : PassUntilTarget)
  | ignore
deriving DecidableEq, Repr

/-- A shortcut that stays active until its target, unless an interruptible
goal is cancelled by another player's non-pass action. -/
structure PassUntilGoal where
  issuer : PlayerId
  startTurn : Nat
  startStep : Step
  kind : PassUntilKind
deriving DecidableEq, Repr

def PassUntilGoal.uninterruptible (goal : PassUntilGoal) : Bool :=
  match goal.kind with
  | .ignore => true
  | .named _ => false

def passUntilGoalAt (g : Game) (p : PlayerId) (kind : PassUntilKind) : PassUntilGoal :=
  { issuer := p, startTurn := g.turnNumber, startStep := g.step, kind }

def ignoreUsage : String := "usage: ignore"

/-- True when `g` is a main phase of the issuer that is not the starting step. -/
def reachedIgnore (g : Game) (goal : PassUntilGoal) : Bool :=
  g.step.isMainPhase && g.activePlayer == goal.issuer &&
    !(g.turnNumber == goal.startTurn && g.step == goal.startStep)

def reachedPassUntilGoal (g : Game) (goal : PassUntilGoal) : Bool :=
  match goal.kind with
  | .named t => reachedPassUntil g goal.startTurn goal.startStep t
  | .ignore => reachedIgnore g goal

/-- Only issue pass-until commands as `issuer`; other players may still act. -/
def issuerPassUntilCommand? (g : Game) (issuer : PlayerId)
    (forceEmptyCombat := false) (alwaysNoAttack := false) : Option String :=
  match g.actor with
  | some p =>
    if p == issuer then
      passUntilCommand? g forceEmptyCombat (alwaysNoAttack := alwaysNoAttack)
    else none
  | none => none

/-- `ignore` only issues commands as the issuer; other players may still act. -/
def ignoreCommand? (g : Game) (issuer : PlayerId) (forceEmptyCombat := false) : Option String :=
  issuerPassUntilCommand? g issuer forceEmptyCombat (alwaysNoAttack := true)

def passUntilGoalCommand? (g : Game) (goal : PassUntilGoal)
    (forceEmptyCombat := false) : Option String :=
  match goal.kind with
  | .named t =>
    issuerPassUntilCommand? g goal.issuer forceEmptyCombat
      (alwaysNoAttack := passUntilSkipsAttackers t)
  | .ignore => ignoreCommand? g goal.issuer forceEmptyCombat

/-- Error when `passUntilFuel` runs out before this goal is reached. -/
def PassUntilKind.fuelError : PassUntilKind → String
  | .named _ => "Could not finish passing to that step"
  | .ignore => "Could not finish passing to your next main phase"

/-- Keep issuing the goal's commands (`pass`, and empty combat declarations
where the goal allows them) until the goal is reached, the game ends, or no
command can be issued. Every pass-until shortcut only issues commands as the
issuer, so another player can act. A named goal with nothing done yet errors
because a player must take a non-pass action; `ignore` stops quietly. -/
def applyPassUntilGoalSteps (g : Game) (goal : PassUntilGoal) (fuel : Nat)
    (cmds : Array String) (forceEmptyCombat := false) :
    Except String PassUntilResult :=
  match fuel with
  | 0 => throw goal.kind.fuelError
  | n + 1 =>
    if g.over || reachedPassUntilGoal g goal then
      .ok { game := g, commands := cmds }
    else
      match passUntilGoalCommand? g goal forceEmptyCombat with
      | none =>
        match goal.kind with
        | .named _ =>
          if cmds.isEmpty then
            .error "A player must take an action other than pass"
          else
            .ok { game := g, commands := cmds }
        | .ignore => .ok { game := g, commands := cmds }
      | some line =>
        match applyPassUntilLine g line with
        | .error e =>
          if cmds.isEmpty then .error e
          else .ok { game := g, commands := cmds }
        | .ok g' => applyPassUntilGoalSteps g' goal n (cmds.push line) forceEmptyCombat

def applyPassUntil (g : Game) (p : PlayerId) (target : PassUntilTarget)
    (forceEmptyCombat := false) : Except String PassUntilResult :=
  applyPassUntilGoalSteps g (passUntilGoalAt g p (.named target)) passUntilFuel #[]
    forceEmptyCombat

/-- `your turn`: pass until combat of the next turn, when that turn is not
the issuer's. Only the issuer passes; other players may still act. -/
def applyYourTurn (g : Game) (p : PlayerId) (tokens : List String)
    (forceEmptyCombat := false) : Except String PassUntilResult := do
  match commandTokens tokens with
  | ["turn"] =>
    if nextTurnPlayer g == p then
      throw "The next turn is yours"
    else
      applyPassUntil g p .nextTurnCombat forceEmptyCombat
  | _ => throw yourTurnUsage

/-- `my turn`: pass until the main phase of the next turn, when that turn
is the issuer's. Only the issuer passes; other players may still act. -/
def applyMyTurn (g : Game) (p : PlayerId) (tokens : List String)
    (forceEmptyCombat := false) : Except String PassUntilResult := do
  match commandTokens tokens with
  | ["turn"] =>
    if nextTurnPlayer g != p then
      throw "The next turn is not yours"
    else
      applyPassUntil g p .nextTurnMain forceEmptyCombat
  | _ => throw myTurnUsage

/-- `main phase`: pass until the next main phase. Only the issuer passes;
other players may still act. -/
def applyMainPhase (g : Game) (p : PlayerId) (tokens : List String)
    (forceEmptyCombat := false) : Except String PassUntilResult := do
  match commandTokens tokens with
  | ["phase"] => applyPassUntil g p .nextMain forceEmptyCombat
  | _ => throw mainPhaseUsage

/-- `attack step`: pass until the next declare attackers step. Only the
issuer passes; other players may still act. -/
def applyAttackStep (g : Game) (p : PlayerId) (tokens : List String)
    (forceEmptyCombat := false) : Except String PassUntilResult := do
  match commandTokens tokens with
  | ["step"] => applyPassUntil g p .nextDeclareAttackers forceEmptyCombat
  | _ => throw attackStepUsage

/-- `ignore`: pass until the issuer's next main phase. Stops when another
player must act so they can take that action; the console loop resumes
passing for the issuer afterward. Other players' actions never cancel this
goal. -/
def applyIgnore (g : Game) (p : PlayerId) (tokens : List String)
    (forceEmptyCombat := false) : Except String PassUntilResult := do
  match commandTokens tokens with
  | [] =>
    applyPassUntilGoalSteps g (passUntilGoalAt g p .ignore) passUntilFuel #[]
      forceEmptyCombat
  | _ => throw ignoreUsage

def shortcutKind? (cmd : String) (args : List String) : Option PassUntilKind :=
  match cmd, commandTokens args with
  | "your", ["turn"] => some (.named .nextTurnCombat)
  | "my", ["turn"] => some (.named .nextTurnMain)
  | "main", ["phase"] => some (.named .nextMain)
  | "attack", ["step"] => some (.named .nextDeclareAttackers)
  | "ignore", [] => some .ignore
  | _, _ => none

/-- Two-word shortcuts that expand to `pass` (and empty combat declarations). -/
def isPassShortcut (cmd : String) (args : List String) : Bool :=
  (shortcutKind? cmd args).isSome

/-- First word of a pass-until shortcut, including incomplete `your` / `my` /
`main` so usage errors are reported. `attack` is only a shortcut with `step`. -/
def isPassShortcutCmd (cmd : String) (args : List String) : Bool :=
  cmd == "your" || cmd == "my" || cmd == "main" || cmd == "ignore" ||
    (cmd == "attack" && commandTokens args == ["step"])

def applyPassShortcut (g : Game) (p : PlayerId) (cmd : String) (args : List String)
    (forceEmptyCombat := false) : Except String PassUntilResult := do
  match cmd with
  | "your" => applyYourTurn g p args forceEmptyCombat
  | "my" => applyMyTurn g p args forceEmptyCombat
  | "main" => applyMainPhase g p args forceEmptyCombat
  | "attack" => applyAttackStep g p args forceEmptyCombat
  | "ignore" => applyIgnore g p args forceEmptyCombat
  | _ => throw s!"Unknown command: {cmd}"

/-- Issue a pass-until shortcut as the player who currently must act. -/
def applyPassShortcutAsActor (g : Game) (cmd : String) (args : List String)
    (forceEmptyCombat := false) : Except String PassUntilResult := do
  let p ← actingPlayer g
  applyPassShortcut g p cmd args forceEmptyCombat

/-- `pass` / empty combat declarations, or a pass-until shortcut that expands
to those commands. These do not cancel another player's interruptible shortcut. -/
def isPassSequenceCommand (cmd : String) (args : List String) : Bool :=
  cmd == "pass" || cmd == "noattack" || cmd == "noblock" || isPassShortcut cmd args

def isPassSequenceAction : Action → Bool
  | .pass => true
  | .declareAttackers ids => ids.isEmpty
  | .declareBlockers ids => ids.isEmpty
  | _ => false

def activePassUntilGoals (g : Game) (goals : Array PassUntilGoal) : Array PassUntilGoal :=
  if g.over then #[]
  else goals.filter (fun goal => !reachedPassUntilGoal g goal)

def upsertPassUntilGoal (goals : Array PassUntilGoal) (goal : PassUntilGoal) :
    Array PassUntilGoal :=
  goals.filter (fun existing => existing.issuer != goal.issuer) |>.push goal

/-- Drop interruptible goals issued by anyone other than `actor`. `ignore`
never drops. -/
def interruptPassUntilGoals (goals : Array PassUntilGoal) (actor : PlayerId) :
    Array PassUntilGoal :=
  goals.filter (fun goal => goal.uninterruptible || goal.issuer == actor)

def otherPlayerHasPassUntilGoal (goals : Array PassUntilGoal) (actor : PlayerId) : Bool :=
  goals.any (fun goal => goal.issuer != actor)

def resumablePassUntilGoal? (g : Game) (goals : Array PassUntilGoal) : Option PassUntilGoal :=
  goals.find? (fun goal => (passUntilGoalCommand? g goal).isSome)

/-- Update stored shortcuts after a command: pass sequences keep other
players' goals, other actions cancel interruptible ones, and a new shortcut
is recorded when its target is not yet reached. -/
def goalsAfterCommand (before after : Game) (actor : PlayerId) (cmd : String)
    (args : List String) (goals : Array PassUntilGoal) : Array PassUntilGoal :=
  let goals := activePassUntilGoals after goals
  let goals :=
    if isPassSequenceCommand cmd args then goals
    else interruptPassUntilGoals goals actor
  match shortcutKind? cmd args with
  | none => goals
  | some kind =>
    let goal := passUntilGoalAt before actor kind
    if !after.over && !reachedPassUntilGoal after goal then
      upsertPassUntilGoal goals goal
    else
      goals.filter (fun existing => existing.issuer != actor)

/-- Resume one stored shortcut as far as it can go without asking. -/
def resumePassUntilGoal (g : Game) (goal : PassUntilGoal) :
    Except String PassUntilResult :=
  applyPassUntilGoalSteps g goal passUntilFuel #[]

/-- Game-changing interactive commands. `help`/`state`/`visible`/`quit` are
handled by the console loop. Actions are issued as `p`. -/
def applyInteractiveAction (g : Game) (p : PlayerId) (cmd : String) (args : List String) :
    Except String Game :=
  match cmd with
  | "keep" => applyKeep g p args
  | "stack" => applyStack g p args
  | "mulligan" => g.apply p .takeMulligan
  | "bottom" => applyBottom g p args
  | "top" => applyTop g p args
  | "pass" => g.apply p .pass
  | "your" => applyYourTurn g p args |>.map (·.game)
  | "my" => applyMyTurn g p args |>.map (·.game)
  | "main" => applyMainPhase g p args |>.map (·.game)
  | "ignore" => applyIgnore g p args |>.map (·.game)
  | "pay" =>
    match g.pending with
    | .resolutionChoice _ (.chooseBool _ (some _) ..) =>
      g.apply p .payGeneric
    | .resolutionChoice _ (.chooseObjects { action := .waterbendResolutionTap .., .. }) =>
      g.apply p (.choosePermanents #[])
    | .payWard _ _ cost _ =>
      let hasManaOption :=
        cost.waterbendExpr?.isSome ||
          (cost.isManaOnly && cost.mana.includesManaPayment) ||
          cost.items.any fun
            | .or choices => choices.any fun ch => ch.isManaOnly && ch.mana.includesManaPayment
            | _ => false
      if hasManaOption then g.apply p .payGeneric else g.apply p .pay
    | _ => g.apply p .pay
  | "autopay" => applyAutopay g p args |>.map (·.game)
  | "pay-extra" => applyPayExtra g p args
  | "pay-life" => applyPayLife g p args
  | "forage" => applyForage g p args
  | "behold" => applyBehold g p args
  | "blight" => applyBlight g p args
  | "sacrifice" => applySacrifice g p args
  | "concede" => g.apply p .concede
  | "attack" =>
    match commandTokens args with
    | ["step"] => applyAttackStep g p args |>.map (·.game)
    | _ => applyAttack g p args
  | "noattack" => g.apply p (.declareAttackers #[])
  | "block" => applyBlock g p args
  | "noblock" => g.apply p (.declareBlockers #[])
  | "assign" => applyAssign g p args
  | "play" => applyPlay g p args
  | "activate" => applyActivate g p args
  | "unlock" => applyUnlock g p args
  | "mode" => applyMode g p args
  | "x" => applyX g p args
  | "tap" => applyTap g p args
  | "mana" => applyManaAbility g p args
  | "cast" => applyCast g p args
  | "alt" => applyAlt g p args
  | "kick" => applyKick g p args
  | "squad" => applySquad g p args
  | "replicate" => applyReplicate g p args
  | "repeat" => applyRepeat g p args
  | "teamwork" => applyTeamwork g p args
  | "gift" => applyGift g p args
  | "suspend" => applyObjectCommand g p args "usage: suspend <id>" Action.suspend
  | "foretell" => applyObjectCommand g p args "usage: foretell <id>" Action.foretell
  | "plot" =>
    match commandTokens args with
    | [idStr] =>
      applyObjectCommand g p [idStr] "usage: plot <id> [printed|library]" (fun id => Action.plot id none)
    | [idStr, "printed"] =>
      applyObjectCommand g p [idStr] "usage: plot <id> [printed|library]" (fun id => Action.plot id (some false))
    | [idStr, "library"] =>
      applyObjectCommand g p [idStr] "usage: plot <id> [printed|library]" (fun id => Action.plot id (some true))
    | _ => .error "usage: plot <id> [printed|library]"
  | "companion" =>
    match commandTokens args with
    | [] => g.apply p .companionToHand
    | _ => .error "usage: companion"
  | "target" => applyTarget g p args
  | "scry" => applyScry g p args
  | "surveil" => applySurveil g p args
  | "fateseal" => applyFateseal g p args
  | "proliferate" => applyProliferate g p args
  | "timetravel" => applyTimeTravel g p args
  | "convoke" => applyConvoke g p args
  | "improvise" => applyConvoke g p args
  | "waterbend" => applyWaterbend g p args
  | "discard" => applyDiscard g p args
  | "attach" => applyAttach g p args
  | "connive" => applyConniveChoice g p args
  | "decline" => applyDecline g p args
  | "accept" => applyAccept g p args
  | "choose" => applyChoose g p args
  | "name" =>
    let joined := (" ".intercalate (commandTokens args)).trimAscii.copy
    if joined.isEmpty then .error "usage: name <card name>"
    else g.apply p (.chooseName joined)
  | "shuffle" => applyShuffle g args
  | "order" => applyOrder g args
  | "pick" => applyPick g args
  | "random" => applyRandomIndex g args
  | "flip" => applyFlip g args
  | _ => .error s!"Unknown command: {cmd}"

/-- Issue a console command as the player who currently must act. -/
def applyInteractiveAsActor (g : Game) (cmd : String) (args : List String) : Except String Game := do
  let p ← actingPlayer g
  applyInteractiveAction g p cmd args

/-- Apply a game-state command. `autopay` expands to the `tap`/`pay` lines
that `--output` should record. Pass-until shortcuts expand to the `pass`
lines (and `noattack` / `noblock`) rather than the shortcut text.
`your turn`, `my turn`, `main phase`, and `ignore` use `noattack` when
declaring attackers. `forceEmptyCombat` is set when another player's pending
shortcut is being accepted, so empty combat declarations count as passing. -/
def applyLoggedAction (g : Game) (cmd : String) (args : List String) (line : String)
    (forceEmptyCombat := false) : Except String (Game × Array String) := do
  if cmd == "autopay" then
    let r ← applyAutopayAsActor g args
    return (r.game, r.commands)
  else if isPassShortcutCmd cmd args then
    let r ← applyPassShortcutAsActor g cmd args forceEmptyCombat
    return (r.game, r.commands)
  else
    let g' ← applyInteractiveAsActor g cmd args
    return (g', #[line])

/-- `sacrifice <id>` when exactly one permanent can pay that cost. -/
def uniqueSacrificeCommand (g : Game) : Option String :=
  match g.pending with
  | .resolutionChoice p (.payProposalCost sourceId .sacrificeArtifactOrCreature) =>
    let choices := g.sacrificeCreatureOrArtifactChoices p sourceId
    match choices[0]? with
    | some o => if choices.size == 1 then some s!"sacrifice {o.id}" else none
    | none => none
  | _ => none

/-- `discard <id>` when exactly one card can pay a discard additional cost. -/
def uniqueDiscardCommand (g : Game) : Option String :=
  match g.pending with
  | .resolutionChoice p (.payProposalCost _ (.discardCard filter?)) =>
    let hand := g.discardableHandIdsMatching p filter?
    match hand[0]? with
    | some id => if hand.size == 1 then some s!"discard {id}" else none
    | none => none
  | _ => none

/-- Automatically pay a cost only after scripted input is exhausted and
there is only one legal way to pay it. -/
def shouldAutoPay (g : Game) (pending : List String) : Bool :=
  pending.isEmpty &&
    (g.hasUniqueManaPayment || (uniqueSacrificeCommand g).isSome ||
      (uniqueDiscardCommand g).isSome)

/-- Apply the unique payment via `autopay` or `sacrifice`, and the `--output`
lines that record it. -/
def autoPayStep? (g : Game) (pending : List String) :
    Option (Except String (Game × Array String)) :=
  if !shouldAutoPay g pending then none
  else
    match uniqueSacrificeCommand g <|> uniqueDiscardCommand g with
    | some line =>
      let parts := line.splitOn " "
      some (applyInteractiveAsActor g (parts.headD "") (parts.drop 1) |>.map
        (fun g' => (g', #[line])))
    | none =>
      some (applyAutopayAsActor g [] |>.map (fun r => (r.game, r.commands)))

/-- Automatically pass only after scripted input is exhausted and priority
offers no other legal game-state action. -/
def shouldAutoPass (g : Game) (pending : List String) : Bool :=
  pending.isEmpty &&
    match g.actor with
    | some p => g.hasPriority p && !g.hasGameStatePriorityAction p
    | none => false

/-- Automatically declare no attackers after scripted input is exhausted when
there are no creatures that can legally attack. -/
def shouldAutoNoAttack (g : Game) (pending : List String) : Bool :=
  pending.isEmpty && g.pending == .declareAttackers &&
    !(g.battlefield.any g.canAttack)

/-- Automatically declare no blockers after scripted input is exhausted when
that is the only legal declaration. -/
def shouldAutoNoBlock (g : Game) (pending : List String) : Bool :=
  pending.isEmpty && g.pending == .declareBlockers && !hasLegalBlock g

/-- The unique legal target while announcing targets (CR 601.2c / 603.3d). -/
def soleLegalTarget? (g : Game) : Option Target :=
  match g.actor with
  | none => none
  | some p =>
    match g.pending with
    | .chooseTargets _ =>
      match g.objectAwaitingTargets with
      | none => none
      | some obj =>
        let spec := g.targetSpecOf obj
        if g.canSkipCurrentOptionalSlot obj || g.canFinishOptionalTargets obj || spec.allowsZero then
          none
        else
          let legal := g.legalProposedTargets p obj
          if legal.size == 1 then legal[0]? else none
    | _ => none

/-- Token for a `target` command so `--output` can replay the announcement. -/
def targetCommandArg (g : Game) (p : PlayerId) : Target → String
  | .player pid =>
    if pid == g.opponent p then "opponent" else g.playerName pid
  | .permanent id | .card id => toString id

/-- Accepted `target` line written for an automatically chosen target. -/
def targetCommand (g : Game) (p : PlayerId) (t : Target) : String :=
  s!"target {targetCommandArg g p t}"

/-- Automatically announce the only legal target after scripted input is
exhausted. -/
def shouldAutoTarget (g : Game) (pending : List String) : Bool :=
  pending.isEmpty && (soleLegalTarget? g).isSome

/-- Apply the unique legal target and the `--output` line that records it. -/
def autoTargetStep? (g : Game) (pending : List String) :
    Option (Except String (Game × String)) :=
  if !shouldAutoTarget g pending then none
  else
    match g.actor, soleLegalTarget? g with
    | some p, some t =>
      some (g.apply p (.target t) |>.map (fun g' => (g', targetCommand g p t)))
    | _, _ => some (.error "no actor or unique legal target")
