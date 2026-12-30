import Mtg.Engine.Game.Concede
import Mtg.Engine.Game.Continuations
import Mtg.Engine.Game.LandsAndMana

/-!
# Unified `TaskFrame` Stack Trampoline

Single trampoline (`runUntilIdleOrPrompt`) stepping `Game.tasks` in LIFO order
across atomic `WorkStep` frames, suspended `Instruction` interpreter frames,
CR 704.3 / 800.4a SBA + player-departure fixpoints, and explicit control-flow
drivers (`ControlDriver`), stopping at delimited `.proposalScope` boundaries,
open prompts, or `stopDepth`.

Lower modules parameterize their trampoline-draining entry points by
`TrampolineDrain` (`*With` variants); this module ties the recursive knot in
pure Lean (`mutual`) and exposes the standard hook-free entry points with zero
`@[extern]` / `@[export]` declarations.
-/

namespace Mtg.Engine
namespace Game

/-- Whether `f?` is a `.restorePending (.resolveRandom _) ..` work frame, which
must run even while `g.afterRandom ≠ .none` to restore a pending random prompt. -/
def isRestoreResolveRandom (f? : Option TaskFrame) : Bool :=
  match f? with
  | some (.work (.restorePending (.resolveRandom _) ..)) => true
  | _ => false

/-- Extract the `CheckpointReplayState` if `f?` is a top-level
`.work (.continueCheckpointReplay st)` frame. -/
def continueCheckpointReplayState? (f? : Option TaskFrame) : Option CheckpointReplayState :=
  match f? with
  | some (.work (.continueCheckpointReplay st)) => some st
  | _ => none

/-- Whether the trampoline stopping condition holds for `g` at stop depth `stop`:
the game is over, a prompt is open, `g.tasks.size ≤ stop`, an unhandled
`afterRandom` continuation is pending without a `.restorePending (.resolveRandom _)`
frame on top, or the top task frame is a delimited `.proposalScope`. -/
def trampolineShouldStop (g : Game) (stop : Nat) : Bool :=
  g.over ||
    g.pending != .none ||
    g.tasks.size ≤ stop ||
    (g.afterRandom != .none && !isRestoreResolveRandom g.tasks.back?) ||
    g.tasks.back?.any TaskFrame.isProposalScope

/-- Dispatch a popped `WorkStep`, routing `.beginRestartedGame` to opening shuffles
without expanding all `WorkStep` constructors inside `stepTaskFrameWith`'s top-level
`TaskFrame` match. -/
@[noinline] private def stepWorkOrRestartWith (g : Game) (drain : TrampolineDrain)
    (step : WorkStep) : Game :=
  match step with
  | .beginRestartedGame => g.continueOpeningShufflesWith drain 0
  | _ => g.stepWorkStepWith drain step

/-- Execute one popped `TaskFrame` using an explicit `drain` callback. -/
def stepTaskFrameWith (g : Game) (drain : TrampolineDrain) (frame : TaskFrame) : Game :=
  match frame with
  | .work step => stepWorkOrRestartWith g drain step
  | .interp st => g.stepInterpreter st
  | .proposalScope .. => g
  | .sbaFixpoint st => g.stepSbaFixpointWith drain st
  | .driver owner =>
    match owner with
    | .receivePriority p stage => g.stepReceivePriority p stage
    | .finishResolution => g.stepFinishResolution
    | .turnStep st => g.stepTurnMachineWith drain st
    | .afterWard => g.stepAfterWardWith drain
    | .concedeTail st => g.stepConcedeTailWith drain st

/-- Finalize `runTrampolineLoop` once `g.over = true` and no checkpoint replay
frame remains runnable on top of `g.tasks`. -/
def finalizeOverTrampolineWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g :=
    if !g.suppressInteractiveReplay &&
        g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
      (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
        (resumeContinuation := true) (alwaysGrantPriority := true)
    else g
  if g.activeStopDepth == 0 && !g.suppressInteractiveReplay &&
      (!g.continuations.isEmpty || !g.tasks.isEmpty) then
    g.completeActiveResolutions
  else g

/-- Execute one iteration of `runTrampolineLoop` using `drain`.
Returns `(g', stopped)` where `stopped = true` indicates the loop terminates at `g'`. -/
def stepTrampolineOnceWith (g : Game) (drain : TrampolineDrain) : Game × Bool :=
  let stop := g.activeStopDepth
  if g.over then
    match continueCheckpointReplayState? g.tasks.back? with
    | some st =>
      if g.tasks.size > stop && g.pending == .none && g.afterRandom == .none then
        let g := g.change .popTask
        let (g, _) := g.withFreshTaskScope fun g =>
          (g.stepWorkStepWith drain (.continueCheckpointReplay st), ())
        (g, false)
      else (g, true)
    | none => (g.finalizeOverTrampolineWith drain, true)
  else if g.pending != .none || g.tasks.size ≤ stop ||
      (g.afterRandom != .none && !isRestoreResolveRandom g.tasks.back?) then
    (g, true)
  else
    match g.tasks.back? with
    | none | some (.proposalScope ..) => (g, true)
    | some frame =>
      let gBefore := g
      let g := g.popEmptyTopContinuationFrames.change .popTask
      let (g, _) := g.withFreshTaskScope fun g => (g.stepTaskFrameWith drain frame, ())
      let newlyDeparted :=
        g.players.foldl (fun acc pl =>
          if pl.leftTheGame && !(gBefore.findPlayer? pl.id).any (·.leftTheGame) &&
              !acc.contains pl.id then
            acc.push pl.id
          else acc) #[]
      let g := if newlyDeparted.isEmpty then g else g.appendDepartedManyToTasks newlyDeparted
      (g, false)

/-- Total fueled counterpart of `runTrampolineLoop`, returning `(g', stopped)`
where `stopped = true` witnesses termination before exhausting `fuel`. -/
def runTrampolineLoopFuelWith (g : Game) (drain : TrampolineDrain) : Nat → Game × Bool
  | 0 => (g, false)
  | fuel + 1 =>
    let (g', stopped) := g.stepTrampolineOnceWith drain
    if stopped then (g', true)
    else runTrampolineLoopFuelWith g' drain fuel

/-- Total exit bookkeeping for `runUntilIdleOrPrompt`: restore `taskStopDepths`
and `taskInsertBase`, pop empty continuation frames, reverse any orphaned
proposed spell whose caster departed or spell left the stack, and flush
`pendingPfeCheck` at the top-level exit boundary (`finalStop == 0`). -/
def finishRunUntilIdleOrPromptWith (g : Game) (drain : TrampolineDrain)
    (prevBase : Option Nat) (preTasks : Array TaskFrame) : Game :=
  let finalStop := g.activeStopDepth
  let g := g.popStopDepth
  let g := { g with taskInsertBase := prevBase.map (Game.remapTaskInsertBase preTasks g.tasks) }
  if finalStop != 0 || g.suppressInteractiveReplay then g
  else
    let g :=
      if !g.over && g.pending == .none && g.afterRandom == .none then
        g.popEmptyContinuationFrames
      else g
    if !g.over && g.pending == .none && g.afterRandom == .none &&
        g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
      let g' := g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true)
      if !g'.over && g'.pending == .none && g'.afterRandom == .none &&
          !g'.tasks.isEmpty && !(g'.tasks.back?.any TaskFrame.isProposalScope) then
        drain g' 0
      else
        g'.flushPendingPfeCheck (keepStillPlayable := g'.hasPendingPfeWork)
    else
      g.flushPendingPfeCheck (keepStillPlayable := g.hasPendingPfeWork)

/-- Total fueled counterpart of `runUntilIdleOrPrompt`, running at most `fuel`
steps of `runTrampolineLoopFuelWith` followed by `finishRunUntilIdleOrPromptWith`.
Returns `(g', stopped)` where `stopped = true` witnesses termination of the
inner trampoline loop before exhausting `fuel`. -/
def runUntilIdleOrPromptFuelWith (g : Game) (drain : TrampolineDrain)
    (stopDepth fuel : Nat) : Game × Bool :=
  let prevBase := g.taskInsertBase
  let preTasks := g.tasks
  let g0 := ({ g with taskInsertBase := none }).pushStopDepth stopDepth
  let (g1, stopped) := g0.runTrampolineLoopFuelWith drain fuel
  (finishRunUntilIdleOrPromptWith g1 drain prevBase preTasks, stopped)

mutual

/-- Execute one popped `TaskFrame` inside a fresh synchronous task-chaining scope. -/
partial def stepTaskFrame (g : Game) (frame : TaskFrame) : Game :=
  g.stepTaskFrameWith (fun st depth => runUntilIdleOrPromptCore st depth) frame

/-- Tail-recursive core trampoline loop: steps `Game.tasks` in LIFO order until
the game ends (after finishing any pending checkpoint replay), a player/random
prompt opens, a delimited `.proposalScope` boundary is reached, or
`g.tasks.size ≤ g.activeStopDepth`. Compiles to a constant-space loop with no
artificial step cap. -/
private partial def runTrampolineLoop (g : Game) : Game :=
  let (g', stopped) := g.stepTrampolineOnceWith (fun st depth => runUntilIdleOrPromptCore st depth)
  if stopped then g' else runTrampolineLoop g'

private partial def runUntilIdleOrPromptCore (g : Game) (stopDepth : Nat := 0) : Game :=
  let drain : TrampolineDrain := fun st depth => runUntilIdleOrPromptCore st depth
  let prevBase := g.taskInsertBase
  let preTasks := g.tasks
  let g := ({ g with taskInsertBase := none }).pushStopDepth stopDepth
  let g := runTrampolineLoop g
  finishRunUntilIdleOrPromptWith g drain prevBase preTasks

end

/-- Step `Game.tasks` until the game ends, a player/random prompt opens, a
delimited `.proposalScope` boundary is reached, or `g.tasks.size ≤ g.activeStopDepth`.
Tracks `stopDepth` live on `Game.taskStopDepths` (clamped at or above any
enclosing stop depth), saves and restores `Game.taskInsertBase`, propagates
newly departed players to lower waiting frames, and flushes `pendingPfeCheck` at
the top-level exit boundary. Executes up to 24 bounded steps via total
`runTrampolineLoopFuelWith` before delegating to `runTrampolineLoop`, preserving
exact runtime semantics while making idle, priority-granting, and auto-stacking
trigger drains transparent to the kernel. -/
def runUntilIdleOrPrompt (g : Game) (stopDepth : Nat := 0) : Game :=
  let drain : TrampolineDrain := fun st depth => runUntilIdleOrPromptCore st depth
  let prevBase := g.taskInsertBase
  let preTasks := g.tasks
  let g0 := ({ g with taskInsertBase := none }).pushStopDepth stopDepth
  let (g1, stopped) := g0.runTrampolineLoopFuelWith drain 24
  let g := if stopped then g1 else runTrampolineLoop g1
  finishRunUntilIdleOrPromptWith g drain prevBase preTasks

/-- Concrete `TrampolineDrain` callback tying lower-module `*With` helpers to
`runUntilIdleOrPrompt` without cross-module `@[extern]` / `@[export]` hooks. -/
def trampolineDrain : TrampolineDrain :=
  fun st depth => st.runUntilIdleOrPrompt depth

/-- Total fueled trampoline loop specialized to `trampolineDrain`. -/
def runTrampolineLoopFuel (g : Game) (fuel : Nat) : Game × Bool :=
  g.runTrampolineLoopFuelWith trampolineDrain fuel

/-! ### Hook-Free Public Wrappers for Lower-Module Trampoline Callers -/

def reverseToProposalCheckpoint? (g : Game) : Except String Game :=
  g.reverseToProposalCheckpoint?With trampolineDrain

def receivePriority (g : Game) (p : PlayerId) (recheckSba := true) : Game :=
  g.receivePriorityWith trampolineDrain p (recheckSba := recheckSba)

def finishActivateManaAbilityPostSac (g : Game) (p : PlayerId) (id : ObjectId) (oname : String)
    (srcSnap : EventObject) (mana : Array ManaType) (tap : Bool)
    (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
    (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
    (powerUp : Bool := false) (exhaust : Bool := false)
    (riders : Array SpellRiderSpec := #[])
    (extraEffect? : Option Effect := none)
    (keepUntilEot : Bool := false)
    (wasPaused : Bool := true)
    (untap : Bool := false) : Game :=
  g.finishActivateManaAbilityPostSacWith trampolineDrain p id oname srcSnap mana tap activatedIdx
    restriction damageYou isMountain prevPending powerUp exhaust riders extraEffect? keepUntilEot wasPaused untap

def finishActivateManaAbilityPicks (g : Game) (p : PlayerId) (id : ObjectId) (oname : String)
    (mana : Array ManaType) (picks : Array CostPick) (costIds : Array ObjectId)
    (tap sacrificeSelf : Bool) (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
    (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
    (exileSelf : Bool := false) (powerUp : Bool := false) (exhaust : Bool := false)
    (riders : Array SpellRiderSpec := #[])
    (exileFromZone? : Option ZoneKind := none) (discardSelf : Bool := false)
    (exileSymIds : Array ObjectId := #[]) (extraEffect? : Option Effect := none)
    (removeIndestructible : Bool := false) (removePlusOnesCount : Nat := 0)
    (crewIds : Array ObjectId := #[]) (putSelfCounterOnSource? : Option CounterKind := none)
    (crewPower? : Option Nat := none)
    (keepUntilEot : Bool := false)
    (wasPaused : Bool := true)
    (untap : Bool := false) : Game :=
  g.finishActivateManaAbilityPicksWith trampolineDrain p id oname mana picks costIds tap sacrificeSelf
    activatedIdx restriction damageYou isMountain prevPending exileSelf powerUp exhaust riders
    exileFromZone? discardSelf exileSymIds extraEffect? removeIndestructible removePlusOnesCount
    crewIds putSelfCounterOnSource? crewPower? keepUntilEot wasPaused untap

def activateManaAbility (g : Game) (p : PlayerId) (id : ObjectId) (idx : Nat)
    (mana : Array ManaType) (costIds : Array ObjectId := #[]) : Except String Game :=
  g.activateManaAbilityWith trampolineDrain p id idx mana costIds

def tapForMana (g : Game) (p : PlayerId) (id : ObjectId) (mana : ManaType) : Except String Game :=
  g.tapForManaWith trampolineDrain p id mana

def playLand (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game :=
  g.playLandWith trampolineDrain p id

def playBackFaceLand (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game :=
  g.playBackFaceLandWith trampolineDrain p id

def reverseProposedSpellCore? (g : Game) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Except String (Game × Bool × Bool) :=
  g.reverseProposedSpellCore?With trampolineDrain resumeContinuation extraLog
    alwaysGrantPriority skipDepartureReconcile suppressPriorityGrant

def reverseProposedSpell? (g : Game) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Except String Game :=
  g.reverseProposedSpell?With trampolineDrain resumeContinuation extraLog
    alwaysGrantPriority skipDepartureReconcile suppressPriorityGrant

def reverseProposedSpell (g : Game) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Game :=
  g.reverseProposedSpellWith trampolineDrain resumeContinuation extraLog
    alwaysGrantPriority skipDepartureReconcile suppressPriorityGrant

def payCostPickItemsChecked (g : Game) (p : PlayerId) (abilityId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game × Bool :=
  g.payCostPickItemsCheckedWith trampolineDrain p abilityId sourceId pick ids counterKinds

def payCostPickItems (g : Game) (p : PlayerId) (abilityId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game :=
  g.payCostPickItemsWith trampolineDrain p abilityId sourceId pick ids counterKinds

def payCostPick (g : Game) (p : PlayerId) (abilityId sourceId : Option ObjectId) (pick : CostPick)
    (ids : Array ObjectId)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (exileGraveyardSource : Bool := false)
    (counterKinds : Array CounterKind := #[])
    (untapSource : Bool := false) : Except String Game :=
  g.payCostPickWith trampolineDrain p abilityId sourceId pick ids
    tapSource sacrificeOrExileSource discardOrExileHandSource exileGraveyardSource counterKinds untapSource

def finishActivationExtraCosts (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (sacrificeSource exileSource : Bool)
    (stage : ActivationExtraCostStage := .sacrificeAndExile)
    (sinceIdx : Nat := 0)
    (removeIndestructible : Bool := false)
    (removePlusOnes : Option Nat := none)
    (loyaltyDelta : Option Int := none)
    (putSelfCounter? : Option CounterKind := none)
    (tapSourceAfterUntap : Bool := false) : Game :=
  g.finishActivationExtraCostsWith trampolineDrain p sourceId forObject sacrificeSource exileSource
    stage sinceIdx removeIndestructible removePlusOnes loyaltyDelta putSelfCounter? tapSourceAfterUntap

def payActivationExtraCosts (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (tapSource sacrificeSource : Bool) (payLife : Nat := 0)
    (discardSource : Bool := false)
    (ab : Option ActivatedAbility := none) (removePlusOnes : Nat := 0)
    (forObject? : Option ObjectId := none)
    (untapSource : Bool := false) : Except String Game :=
  g.payActivationExtraCostsWith trampolineDrain p sourceId tapSource sacrificeSource
    payLife discardSource ab removePlusOnes forObject? untapSource

def afterWardResolved (g : Game) : Game :=
  g.afterWardResolvedWith trampolineDrain

def finishPostCast (g : Game) (p : PlayerId) (grantPriority : Bool := true) : Game :=
  g.finishPostCastWith trampolineDrain p grantPriority

def becomeCast (g : Game) (p : PlayerId) (spell : GameObject)
    (grantPriority : Bool := true) : Game :=
  g.becomeCastWith trampolineDrain p spell grantPriority

def finishPostLoyaltyActivated (g : Game) (p : PlayerId) (sourceName : String)
    (sourceId : Option ObjectId := none) (activation : Option ActivatedAbility := none)
    (abilityId : Option ObjectId := none)
    (sourceSnap : Option EventObject := none)
    (srcObj? : Option GameObject := none) : Game :=
  g.finishPostLoyaltyActivatedWith trampolineDrain p sourceName sourceId activation
    abilityId sourceSnap srcObj?

def completeTurnFaceUp (g : Game) (caster : PlayerId) (spellId : ObjectId) : Game :=
  g.completeTurnFaceUpWith trampolineDrain caster spellId

def completeUnlockDoor (g : Game) (caster : PlayerId) (spellId : ObjectId) (rightDoor : Bool) : Game :=
  g.completeUnlockDoorWith trampolineDrain caster spellId rightDoor

def becomeActivated (g : Game) (p : PlayerId) (sourceName : String)
    (sourceId : Option ObjectId := none) (activation : Option ActivatedAbility := none)
    (abilityId : Option ObjectId := none)
    (sourceSnapshot : Option EventObject := none)
    (sourceOriginal : Option GameObject := none) : Game :=
  g.becomeActivatedWith trampolineDrain p sourceName sourceId activation
    abilityId sourceSnapshot sourceOriginal

def completeActivation (g : Game) (prop : ProposedSpell) : Except String Game :=
  g.completeActivationWith trampolineDrain prop

def sacrificeForActivation (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game :=
  g.sacrificeForActivationWith trampolineDrain p id

def declareAttackers (g : Game) (p : PlayerId) (ids : Array ObjectId)
    (defender : Option PlayerId := none) (each : Array (Option PlayerId) := #[])
    (planeswalkers : Array (Option ObjectId) := #[])
    (exertAttackers : Array ObjectId := #[]) : Except String Game :=
  g.declareAttackersWith trampolineDrain p ids defender each planeswalkers exertAttackers

def commitDeclaredBlockers (g : Game) (p : PlayerId) (assignments : Array (ObjectId × ObjectId))
    (rest : Array PlayerId) : Game :=
  g.commitDeclaredBlockersWith trampolineDrain p assignments rest

/-- CR 509.1f: pay `p`'s locked blocking tax `tax`, advancing to the next taxed controller
in `remTaxes` or committing `assignments` once every controller has paid. -/
def payBlockTaxForPlayer (g : Game) (p declarer : PlayerId)
    (assignments : Array (ObjectId × ObjectId)) (tax : Nat)
    (remTaxes : Array (PlayerId × Nat)) (restQueue : Array PlayerId) : Except String Game := do
  if !(g.findPlayer? p).any (fun pl => pl.manaPool.canPay (ManaCost.ofGeneric tax)) then
    throw s!"{g.playerName p} must pay {tax} to block"
  let g ← g.withProposalActionM .costAction fun g0 =>
    g0.payCost p (ManaCost.ofGeneric tax)
  let g := g.logMsg s!"{g.playerName p} pays {tax} to block"
  if hne : 0 < remTaxes.size then
    let (nextPayer, nextTax) := remTaxes[0]'hne
    let rest' := remTaxes.extract 1 remTaxes.size
    let g := g.change (.pending (.resolutionChoice nextPayer
      (.chooseOption (.payBlockTax declarer assignments nextTax rest' restQueue))))
    return g.logMsg
      s!"{g.playerName nextPayer} may activate mana abilities and pay \{{nextTax}} to block (CR 509.1e–f)"
  else
    let g := g.clearProposalScope.change (.pending .none)
    return g.commitDeclaredBlockers declarer assignments restQueue

/-- CR 734.1 / 509.1e–f: cancel an unpaid blocker declaration and reverse back to `.declareBlockers`,
undoing any reversible mana abilities activated or partial taxes paid during the window. -/
def cancelBlockTax (g : Game) (p : PlayerId) : Except String Game := do
  let gRev ← g.reverseToProposalCheckpoint?
  return gRev.logMsg s!"{gRev.playerName p} declines to pay blocking tax (CR 509.1f / 734.1)"

def declareBlockers (g : Game) (p : PlayerId) (assignments : Array (ObjectId × ObjectId)) :
    Except String Game :=
  g.declareBlockersWith trampolineDrain p assignments

def dealAssignedCombatDamage (g : Game) (startIdx : Nat := 0) (isResume : Bool := false) : Game :=
  g.dealAssignedCombatDamageWith trampolineDrain startIdx isResume

def combatDamage (g : Game) : Game :=
  g.combatDamageWith trampolineDrain

def announceCombatDamage (g : Game) (p : PlayerId)
    (listed : Array CreatureCombatAssignment) : Except String Game :=
  g.announceCombatDamageWith trampolineDrain p listed

def runTurnStep (g : Game) (st : TurnMachineState) : Game :=
  g.runTurnStepWith trampolineDrain st

/-- Begin the active player's turn (CR 500.4 / 502). -/
def beginTurn (g : Game) : Game :=
  g.runTurnStep .beginTurn

/-- Begin step `st` of the current turn. -/
def beginStep (g : Game) (st : Step) : Game :=
  g.runTurnStep (.beginStep st)

/-- Advance after all living players pass with an empty stack (CR 500.2). -/
def advanceStep (g : Game) : Game :=
  g.runTurnStep .advanceStep

/-- Advance to the next living player's turn after a cleanup step ends.
A player who has left does not begin a turn (CR 800.4k); effects that last
until that turn expire when it would have begun (CR 800.4m). -/
def startNextTurn (g : Game) : Game :=
  g.runTurnStep (.startNextTurn false)

/-- Advance to the next living player's turn after a cleanup step ends, and begin that turn. -/
def startNextTurnAndBegin (g : Game) : Game :=
  g.runTurnStep (.startNextTurn true)

/-- Run `clearEOT` and cleanup SBAs once `discardToMaxHandSize` finishes (CR 514.2–514.3). -/
def finishCleanupStepAfterDiscard (g : Game) : Game :=
  g.runTurnStep .cleanupAfterDiscard

/-- Complete `.cleanup` once cleanup SBAs finish (CR 514.3 / 514.3a). -/
def finishPostSbaCleanup (g : Game) (sba : Bool) : Game :=
  g.runTurnStep (.postSbaCleanup sba)

def continueOpeningBegin (g : Game) (rest : Array ObjectId) : Game :=
  g.continueOpeningBeginWith trampolineDrain rest

def finishBeginOnBattlefield (g : Game) (fromId : ObjectId) (remainingIds : Array ObjectId)
    (exileOwner? : Option PlayerId := none) : Game :=
  g.finishBeginOnBattlefieldWith trampolineDrain fromId remainingIds exileOwner?

def applyOpeningHandActions (g : Game) : Game :=
  g.applyOpeningHandActionsWith trampolineDrain

def afterDeclaration (g : Game) (who : PlayerId) : Game :=
  g.afterDeclarationWith trampolineDrain who

def afterBottom (g : Game) (who : PlayerId) : Game :=
  g.afterBottomWith trampolineDrain who

def resolveTop (g : Game) : Game :=
  g.resolveTopWith trampolineDrain

def continueOpeningShuffles (g : Game) (next : Nat) : Game :=
  g.continueOpeningShufflesWith trampolineDrain next

def continuePregameCommanderColors (g : Game) (rest : Array ObjectId) : Game :=
  g.continuePregameCommanderColorsWith trampolineDrain rest

def resumeAfterBecomeCast (g : Game) : Game :=
  g.resumeAfterBecomeCastWith trampolineDrain

def continueCostPicks (g : Game) (prop : ProposedSpell) (picks : Array CostPick)
    (paid : Bool) : Except String Game :=
  g.continueCostPicksWith trampolineDrain prop picks paid

def finishLibraryLook (g : Game) : Game :=
  g.finishLibraryLookWith trampolineDrain

def finishProposedSpellCosts (g : Game) (stage : ProposedSpellCostStage)
    (grantPriority : Bool) (drainResCast : Bool := true) : Except String Game :=
  g.finishProposedSpellCostsWith trampolineDrain stage grantPriority drainResCast

def payAndFinishProposedSpell (g : Game) (prop : ProposedSpell)
    (alwaysGrantPriorityOnReverse : Bool := false) : Except String Game :=
  g.payAndFinishProposedSpellWith trampolineDrain prop alwaysGrantPriorityOnReverse

def afterTriggerTargetsChosen (g : Game) : Game :=
  g.afterTriggerTargetsChosenWith trampolineDrain

def beginActivationPayment (g : Game) (prop : ProposedSpell) : Except String Game :=
  g.beginActivationPaymentWith trampolineDrain prop

def advanceProposalWindow (g : Game) (stage : ProposalStage)
    (prop? : Option ProposedSpell := none)
    (drainResCast : Bool := true)
    (beginCastingLog? : Option String := none) : Game :=
  g.advanceProposalWindowWith trampolineDrain stage prop? drainResCast beginCastingLog?

def afterTargetsChosen (g : Game) : Game :=
  g.afterTargetsChosenWith trampolineDrain

def afterAdditionalCostAnnounced (g : Game) : Game :=
  g.afterAdditionalCostAnnouncedWith trampolineDrain

def afterModesChosen (g : Game) (p : PlayerId) : Game :=
  g.afterModesChosenWith trampolineDrain p

def beginSpellProposal (g : Game) (spec : SpellProposalSpec) : Except String (Game × ObjectId) :=
  g.beginSpellProposalWith trampolineDrain spec

def castAsPartOfResolution (g : Game) (p : PlayerId) (id : ObjectId)
    (ignoreTiming := true) (withoutManaCost := true)
    (exileInstantSorceryInstead := false) (callerCheckpoint := false)
    (maxManaValue? : Option Nat := none) (onlyExplicitPerm : Bool := false)
    (grantHasteWhileControlled : Bool := false)
    (payLifeInsteadOfMana : Bool := false) (anyMana : Bool := false)
    (extraGenericCost : Nat := 0) (extraCostSpec? : Option CostSpec := none) (altCostSpec? : Option CostSpec := none)
    (grantCreatureHasteAndEndStepSacrifice : Bool := false)
    (asBackFace : Bool := false) (asAdventure : Bool := false) (asOmen : Bool := false) (castTransformed : Bool := false)
    (allowFaceDown : Bool := true) (asPrototyped : Bool := false)
    (bottomOfLibraryOnGraveyard : Bool := false)
    (madnessCast : Bool := false) (mustCastFaceDown : Bool := false)
    (asSplitRight : Bool := false) : Game :=
  g.castAsPartOfResolutionWith trampolineDrain p id ignoreTiming withoutManaCost
    exileInstantSorceryInstead callerCheckpoint maxManaValue? onlyExplicitPerm
    grantHasteWhileControlled payLifeInsteadOfMana anyMana extraGenericCost extraCostSpec? altCostSpec?
    grantCreatureHasteAndEndStepSacrifice (asBackFace := asBackFace) (asAdventure := asAdventure) (asOmen := asOmen)
    (castTransformed := castTransformed) (allowFaceDown := allowFaceDown) (asPrototyped := asPrototyped)
    (bottomOfLibraryOnGraveyard := bottomOfLibraryOnGraveyard) (madnessCast := madnessCast)
    (mustCastFaceDown := mustCastFaceDown) (asSplitRight := asSplitRight)

def finishHostRandom (g : Game) : Game :=
  g.finishHostRandomWith trampolineDrain

def finishAfterRandom (g : Game) (grantPriority : Bool) : Game :=
  g.finishAfterRandomWith trampolineDrain grantPriority

def autoResolveSingleChooseObject (g : Game) (id : ObjectId) : Game :=
  g.autoResolveSingleChooseObjectWith trampolineDrain id

def redirectPendingAfterLeave (g : Game) (p : PlayerId)
    (abortedProposal : Bool := false) (pending : Pending := g.pending)
    (alreadyClearedProposalCkpt : Bool := false) : Game × Pending :=
  g.redirectPendingAfterLeaveWith trampolineDrain p abortedProposal pending alreadyClearedProposalCkpt

def restoreSavedPostLeave (g : Game) (saved? : Option Pending)
    (departed : Array PlayerId := #[]) (rewindProposal : Bool := false) : Game :=
  g.restoreSavedPostLeaveWith trampolineDrain saved? departed rewindProposal

def playerLeavesGameCore (g : Game) (p : PlayerId)
    (deferRestore : Bool := false)
    (pendingIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false) : Game × Option Pending × Bool :=
  g.playerLeavesGameCoreWith trampolineDrain p deferRestore pendingIn departedIn rewindProposalIn

def playerLeavesGame (g : Game) (p : PlayerId) : Game :=
  g.playerLeavesGameWith trampolineDrain p

def leavePlayersWhoLostCore (g : Game)
    (savedIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false)
    (flushDismissed : Bool := true) : Game × Option Pending × Array PlayerId × Bool :=
  g.leavePlayersWhoLostCoreWith trampolineDrain savedIn departedIn rewindProposalIn flushDismissed

def leavePlayersWhoLost (g : Game)
    (savedIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false) : Game :=
  g.leavePlayersWhoLostWith trampolineDrain savedIn departedIn rewindProposalIn

def runSbaFixpointCore (g : Game) (st : SbaFixpointState) :
    Game × SbaFixpointState × Bool :=
  g.runSbaFixpointCoreWith trampolineDrain st

def checkSBACountedWithLeaves (g : Game)
    (savedIn : Option Pending := none)
    (departedIn : Array PlayerId := #[])
    (rewindProposalIn : Bool := false) : Game × Bool × Array PlayerId :=
  g.checkSBACountedWithLeavesWith trampolineDrain savedIn departedIn rewindProposalIn

def checkSBACounted (g : Game) : Game × Bool :=
  g.checkSBACountedWith trampolineDrain

def checkSBA (g : Game) : Game :=
  g.checkSBAWith trampolineDrain

def stepConcedeTail (g : Game) (st : ConcedeTailState) : Game :=
  g.stepConcedeTailWith trampolineDrain st

def runConcedeTail (g : Game) (st : ConcedeTailState) : Game :=
  g.runConcedeTailWith trampolineDrain st

def stepPostStep (g : Game) (step : PostStep) : Game :=
  g.stepPostStepWith trampolineDrain step

def stepWorkStep (g : Game) (step : WorkStep) : Game :=
  g.stepWorkStepWith trampolineDrain step

/-! ### Top-Level Trampoline Entry Points -/

/-- Drain all ready task frames on `g.tasks` until idle or a prompt opens. -/
def drainPendingContinuations (g : Game) : Game :=
  g.runUntilIdleOrPrompt 0

private def finishOverWithOrphanedProposal (g : Game) : Game :=
  let g :=
    if !g.suppressInteractiveReplay &&
        g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
      (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpell
        (resumeContinuation := true) (alwaysGrantPriority := true)
    else g
  g.completeActiveResolutions

/-- Ensure a bottom-most priority owner (unless inside an active proposal),
complete any active resolutions, and drive the trampoline until idle or a prompt opens. -/
def finishAndGrantPriority (g : Game)
    (p : PlayerId := (g.queuedPriorityRecipient?).getD g.activePlayer) : Game :=
  if g.over then g.finishOverWithOrphanedProposal
  else if g.proposedSpell.isSome then
    g.runUntilIdleOrPrompt 0
  else
    let g := g.ensureControlOwner p
    let g :=
      if g.continuations.any (· != {}) ||
          (g.proposedSpell.isNone &&
            (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)) then
        g.ensureFinishResolutionDriver
      else g
    g.runUntilIdleOrPrompt 0

/-- Finish a `Pending.resolutionChoice` and let the trampoline continue through
any open replacement, active resolution, or enclosing priority owner. -/
def finishResolutionChoice (g : Game) : Game :=
  if g.over then g.finishOverWithOrphanedProposal
  else if g.pending != .none && !g.sbaPaused then g
  else if g.proposedSpell.isSome then
    if g.pending == .none && g.afterRandom == .none then g.runUntilIdleOrPrompt 0
    else g
  else
    let g := g.ensureControlOwner ((g.queuedPriorityRecipient?).getD g.activePlayer)
    let g :=
      if g.continuations.any (· != {}) ||
          (g.proposedSpell.isNone &&
            (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome)) then
        g.ensureFinishResolutionDriver
      else g
    if g.pending != .none || g.afterRandom != .none then g
    else g.runUntilIdleOrPrompt 0

/-- Clear `.payWard` and drain any queued tasks on the trampoline. -/
def finishWardAndDrain (g : Game) : Game :=
  let g := g.afterWardResolved
  g.runUntilIdleOrPrompt 0

/-- Complete plotting `id` as `p` by paying `(manaCost, lifeCost)` and exiling `id` face up as a
plotted card (CR 702.170a / 116.2k). Shared by `Game.plotCard` and `OptionChoiceKind.plotCost`. -/
def completePlotCard (g : Game) (p : PlayerId) (id : ObjectId)
    (manaCost : ManaCost) (lifeCost : Nat) : Except String Game := do
  let some o := g.findObject? id | throw "no such object"
  let bc := g.baseCard o
  let some pl := g.findPlayer? p | throw "no such player"
  if lifeCost > 0 && !g.canPayLife p lifeCost then
    throw s!"{pl.name} cannot pay {lifeCost} life to plot {bc.name}"
  let cause := EventCause.specialAction .plot p
  let mut g := g
  if manaCost.includesManaPayment then
    let spend := g.withSpendAsAnyColor p {}
    let some (_, spentUnits) := pl.manaPool.payUnits? manaCost spend
      | throw s!"{pl.name} cannot pay {manaCost} to plot {bc.name}; add mana first"
    g := g.record (GameEvent.manaSpent g.turnNumber p spentUnits
      (forObject := some id) (cause := some cause))
  if lifeCost > 0 then
    g ← g.payLifeCost p lifeCost (forObject := some id) (cause := some cause)
  let g'' := g.withBatch (some cause) fun g =>
    let (g', newId) := g.move id .exile none
      (verb := some .exile) (actor := some p) (faceDown? := some false) (cause := some cause)
    match g'.findObject? newId with
    | some newObj =>
      g'.record (GameEvent.becamePlotted g.turnNumber (g'.snapshot newObj)
        (actor := some p) (cause := cause))
    | none => g'
  return (g''.change (.consecutivePasses 0)).logMsg
    s!"{pl.name} plots {bc.name} (CR 702.170a)"

end Game
end Mtg.Engine
