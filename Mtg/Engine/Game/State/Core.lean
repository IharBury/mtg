import Std.Data.HashSet
import Mtg.Engine.Game.Player
import Mtg.Engine.Game.State.Index

/-!
# Game state core

The `Game` structure itself and basic accessors: players, opponents, and
turn order, object lookup, battlefield queries, restoring expired copy
effects, and who controls, sees, or decides for whom
(CR 800.4 / MSH player control).
-/

namespace Mtg.Engine

/-- Spec for one extra combat phase scheduled after the current main phase (CR 500.8). -/
structure QueuedMainExtraCombat where
  followedByMain : Bool := true
  untapAttacked : Bool := false
  untapAllControlled : Bool := false
deriving DecidableEq, Inhabited, BEq

/-- One extra phase queued after the current phase in LIFO order (CR 500.8, e.g. Obeka, Cyclonus + extra combat). -/
inductive ExtraAfterPhaseKind where
  | combat
  | upkeepOnlyBeginning
  | fullBeginning
deriving DecidableEq, Inhabited, BEq

/-- Core game state shared between `Game` and `ProposalCheckpoint` so
CR 734.1 checkpoints capture and restore authoritative state without field
duplication or manual marshaling. -/
structure CoreGameState where
  players : Array Player := #[]
  objects : Array GameObject := #[]
  /-- Derived $O(1)$ object, zone, effect-timestamp, and per-turn event indices. -/
  stateIndex : StateIndex := {}
  stack : Array StackEntry := #[]
  activePlayer : PlayerId := ⟨0⟩
  priority : PlayerId := ⟨0⟩
  step : Step := .untap
  turnNumber : Nat := 1
  startingPlayer : PlayerId := ⟨0⟩
  isFirstTurn : Bool := true
  pending : Pending := .none
  nextObjectId : Nat := 0
  /-- Next unique effect identifier (CR 610 / 611), independent of `nextObjectId`. -/
  nextEffectId : Nat := 0
  /-- Next unique batch identifier for simultaneous rules events (CR 603.2c / 608.2c / 704.3). -/
  nextBatchId : Nat := 0
  /-- Active batch `(batchId, sharedCause?)` while recording simultaneous rules events. -/
  currentBatch : Option (BatchId × Option EventCause) := none
  /-- Pre-batch state captured when an outermost rules-event batch opens so it can
  close and evaluate CR 603.10 look-back triggers after `Pending.chooseReplacement` finishes. -/
  openBatch : OpenBatchSnapshot := {}
  /-- Active continuous effects paired with their unique `EffectId` (CR 611). -/
  activeEffects : Array (EffectId × ContinuousEffectSpec) := #[]
  timestamp : Nat := 0
  /-- Pre-game `--norandom` continuation state (CR 103.1–103.5). -/
  pregameRandom : PregameRandom := .none
  result : Option GameResult := none
  log : Array String := #[]
  format : Format := .constructed
  /-- CR 903.12 Brawl option (free first mulligan, CR 103.5c / 903.12g). -/
  brawl : Bool := false
  consecutivePasses : Nat := 0
  /-- Set when CR 514.3a grants priority during the current cleanup step. -/
  cleanupGivesPriority : Bool := false
  /-- Spell or ability proposed and waiting for mana abilities / payment
  (CR 601.2f–h / 602.2b). -/
  proposedSpell : Option ProposedSpell := none
  /-- Opening hands are kept and a “may begin on the battlefield” choice is
  still unfinished. The first turn starts when that choice ends. -/
  awaitingOpeningBegin : Bool := false
  /-- Players still to declare keep-or-mulligan in the current CR 103.5 round. -/
  mulliganToDeclare : Array PlayerId := #[]
  /-- Players who declared they will mulligan this round; taken together after
  every remaining player has declared (CR 103.5). -/
  willMulligan : Array PlayerId := #[]
  /-- Players who still must put cards on the bottom after simultaneous mulligans. -/
  mulliganToBottom : Array PlayerId := #[]
  /-- Combat damage assigned this step and not yet dealt (CR 510.1 / 510.2). -/
  assignedCombatDamage : Array CreatureCombatAssignment := #[]
  /-- Partial blocker combat damage assignments accumulated across defending players in APNAP order (CR 510.1d / 802.5). -/
  pendingBlockerAssignments : Array CreatureCombatAssignment := #[]
  /-- Defending players who still must declare blockers, in APNAP order
  (CR 509.1 / 802). -/
  blockersQueue : Array PlayerId := #[]
  /-- Triggered abilities waiting to be put onto the stack the next time a
  player would receive priority (CR 603.3 / 603.3b). Distinguished by
  `WaitingTrigger.pattern`. -/
  waitingTriggers : Array WaitingTrigger := #[]
  /-- Exiled `ObjectId`s linked via CR 610.3 “until ~ leaves” waiting to return
  once the enclosing departure batch closes. -/
  queuedLinkedExile : Array ObjectId := #[]
  /-- Exiled `ObjectId`s whose `.playFromExile` continuous effect expired and are
  pending a post-transition playability check before logging expiration (CR 611.2). -/
  pendingPfeCheck : Array ObjectId := #[]
  /-- It is night (CR 732 / 702.145). Used by Nick Fury / daybound (MSH 191). -/
  isNight : Bool := false
  /-- Stack of mid-resolution continuation frames (CR 608.2). Top of stack
  is `continuations.back?.getD {}`. -/
  continuations : Array ContinuationFrame := #[]
  /-- Unified LIFO stack of pending work, suspended interpreter states,
  delimited CR 734.1 proposal scopes, SBA/leave fixpoints, and explicit
  control-flow drivers stepped by `Trampoline.runUntilIdleOrPrompt`. -/
  tasks : Array TaskFrame := #[]
  /-- Ordered `ReplacementId` preferences supplied by players via `chooseReplacement`
  (CR 616.1); consulted by the replacement/prevention loop when multiple
  candidates tie in the lowest applicable priority tier (CR 616.1a–e). -/
  replacementOrder : Array ReplacementId := #[]
  /-- True while a spell is being cast from the top of a library
  (Elven Chorus cannot show the new top until that finishes). -/
  castingFromTop : Bool := false
  /-- Delayed triggered abilities waiting for their trigger condition (CR 603.7). -/
  delayedTriggers : Array DelayedTrigger := #[]
  /-- Extra turns to take before the next player in turn order (Kang), each paired
  with the `EventCause` that created it (CR 500.7 / 800.4a). -/
  extraTurns : Array QueuedExtraTurn := #[]
  /-- Extra combat phases still to begin after the current combat (Hulk enrage). -/
  additionalCombatPhases : Nat := 0
  /-- Attacker restrictions queued for extra combat phases (Bumi, Unleashed; LIFO with `additionalCombatPhases`). -/
  additionalCombatAttackerPreds : Array (Option ObjectPred) := #[]
  /-- Attacker restriction active during the current combat phase, if any (Bumi, Unleashed). -/
  activeCombatAttackerPred? : Option ObjectPred := none
  /-- Extra `[combat, main]` pairs scheduled after the first postcombat main phase
  (CR 500.8, e.g. World at War); each `Bool` records `untapAttackedAtStart`. -/
  scheduledPostMainCombats : Array Bool := #[]
  /-- Extra beginning phases queued after the current phase (CR 500.8, e.g. Shadow of the Second Sun). -/
  pendingExtraBeginningPhases : Nat := 0
  /-- True while executing an additional beginning phase added after postcombat main (CR 500.8),
  so its draw step proceeds to the next extra beginning phase or the end step. -/
  inExtraBeginningPhase : Bool := false
  /-- Extra combat phases scheduled after the current main phase (CR 500.8, e.g. Own the Day, Moraug). -/
  pendingAfterCurrentMainCombats : Array QueuedMainExtraCombat := #[]
  /-- Extra main phases owed immediately after the current/upcoming combat phase. -/
  pendingExtraMainAfterCombat : Nat := 0
  /-- Set once the turn's first postcombat main phase ends (World at War ruling). -/
  firstPostcombatMainEnded : Bool := false
  /-- True until the turn's regular combat phase has begun (CR 505 / 500.8). -/
  regularCombatPending : Bool := true
  /-- True when the entering extra combat phase must untap all creatures that attacked this turn. -/
  extraCombatUntapAttacked : Bool := false
  /-- True when the entering extra combat phase must untap all creatures the active player controls (Moraug). -/
  extraCombatUntapAllControlled : Bool := false
  /-- Extra steps queued after the current step in LIFO order (CR 500.9, e.g. Paradox Haze). -/
  pendingExtraSteps : Array Step := #[]
  /-- Extra phases queued after the current combat phase in LIFO order (CR 500.8, e.g. Obeka + extra combat). -/
  pendingAfterPhaseStack : Array ExtraAfterPhaseKind := #[]
  /-- True while executing an upkeep-only additional beginning phase (CR 500.8, Obeka),
  so its upkeep step ends the beginning phase directly without entering a draw step. -/
  inUpkeepOnlyBeginningPhase : Bool := false
  /-- True while executing a full additional beginning phase added after combat (CR 500.8, Cyclonus),
  so its draw step returns to the next stacked after-combat phase or postcombat main (not precombat main). -/
  inCombatExtraBeginningPhase : Bool := false
  /-- True when turn order has been reversed (CR 901 / Temple of Atropos). -/
  turnOrderReversed : Bool := false
  /-- Event-log index where the current restarted game began (CR 727.1, Karn Liberated);
  `0` in an unrestarted game. -/
  restartEventIdx : Nat := 0
  /-- Cards left in exile by a game-restarting effect (`Karn Liberated`), paired with the
  controller under whom they enter the battlefield after pregame and before Turn 1. -/
  postRestartEnter : Array (ObjectId × PlayerId) := #[]
deriving Inhabited, BEq

/-- Pre-proposal game checkpoint for CR 734.1 reversal, paired with the length
of `Game.events` immediately before the proposal began so speculative proposal
and mana-ability events can be truncated cleanly. -/
structure ProposalCheckpoint where
  eventsSize : Nat := 0
  state : CoreGameState := {}
deriving Inhabited, BEq

structure Game extends CoreGameState where
  openBatchSuppressInteractive : Bool := false
  /-- Transient insertion base on `g.tasks` active only during a synchronous
  trampoline step or player action (`withFreshTaskScope`); always `none` at rest. -/
  taskInsertBase : Option Nat := none
  /-- Transient stack of active trampoline protected-prefix depths (`stopDepth`),
  maintained live across every task-stack mutation and checkpoint restoration;
  always `#[]` at rest. -/
  taskStopDepths : Array Nat := #[]
  /-- Pre-proposal checkpoints paired by `eventsSize` with active
  `TaskFrame.proposalScope` frames on `g.tasks` (CR 734.1). -/
  proposalCheckpoints : Array ProposalCheckpoint := #[]
  /-- State changes that happened this game, oldest first (CR 603.2 / 614.1).
  Conditions ask this log whether an action happened. Triggers and
  replacement effects match the same events. A replaced change is not
  recorded (CR 614.6). -/
  events : Array GameEvent := #[]
deriving Inhabited, BEq

/-- Pre-batch game state snapshot for CR 603.10 look-back trigger evaluation. -/
abbrev GameSnapshot := Game

namespace Game

/-- True while a suppressed CR 734.1 checkpoint replay frame is active on `g.tasks`. -/
@[inline] def suppressInteractiveReplay (g : Game) : Bool :=
  g.tasks.any TaskFrame.hasSuppressedCheckpointReplay

/-- True while any explicit control-flow owner (priority, turn, ward, or concede)
is active on `g.tasks`. -/
@[inline] def hasControlOwner (g : Game) : Bool :=
  g.tasks.any TaskFrame.isControlOwner

/-- True while any `.driver` frame (including `.finishResolution`) is on `g.tasks`. -/
@[inline] def hasDriver (g : Game) : Bool :=
  g.tasks.any TaskFrame.isDriver

/-- True while any delimited CR 734.1 `.proposalScope` frame is on `g.tasks`. -/
@[inline] def hasProposalScope (g : Game) : Bool :=
  g.tasks.any TaskFrame.isProposalScope

/-- Topmost (innermost) delimited `.proposalScope` frame on `g.tasks`. -/
def currentProposalScope? (g : Game) : Option (Nat × PlayerId × ProposalCompleteStep) :=
  g.tasks.findSomeRev? fun
    | .proposalScope evSz caster onComplete => some (evSz, caster, onComplete)
    | _ => none

/-- Look up the `ProposalCheckpoint` paired with `.proposalScope evSz ..`. -/
def proposalCheckpointFor? (g : Game) (evSz : Nat) : Option ProposalCheckpoint :=
  g.proposalCheckpoints.findSomeRev? fun c =>
    if c.eventsSize == evSz then some c else none

/-- Active innermost CR 734.1 `ProposalCheckpoint`, if any `.proposalScope` is open. -/
def currentProposalCheckpoint? (g : Game) : Option ProposalCheckpoint :=
  g.currentProposalScope?.bind fun (evSz, _, _) => g.proposalCheckpointFor? evSz

/-- Number of open `.proposalScope` frames on `g.tasks`. -/
def proposalScopeCount (g : Game) : Nat :=
  g.tasks.foldl (fun n f => if f.isProposalScope then n + 1 else n) 0

/-- True when the innermost open `.proposalScope` is a mana ability (CR 605.3). -/
def isTopProposalScopeMana (g : Game) : Bool :=
  match g.currentProposalScope? with
  | some (_, _, .manaAbility _) => true
  | _ => false

/-- True when the innermost open `.proposalScope` is a mana ability nested inside
an enclosing proposal scope (CR 601.2 / 602.2 / 605.3 / 734.1). -/
def isNestedManaProposalScope (g : Game) : Bool :=
  g.isTopProposalScopeMana && g.proposalScopeCount ≥ 2

/-- True when a mana-ability `.proposalScope` is currently active (nested or standalone). -/
@[inline] def hasActiveManaProposalScope (g : Game) : Bool :=
  g.isTopProposalScopeMana

private def findSecondProposalScope (tasks : Array TaskFrame) (i : Nat) (seenTop : Bool)
    (hi : i ≤ tasks.size) : Option (Nat × PlayerId × ProposalCompleteStep) :=
  match i with
  | 0 => none
  | i' + 1 =>
    match tasks[i']'(by omega) with
    | .proposalScope evSz caster onComplete =>
      if seenTop then some (evSz, caster, onComplete)
      else findSecondProposalScope tasks i' true (by omega)
    | _ => findSecondProposalScope tasks i' seenTop (by omega)

/-- The active spell/ability `.proposalScope` targeted by an aborted proposal
rewind: skips one nested mana-ability scope when `g.isNestedManaProposalScope`
holds, otherwise returns `g.currentProposalScope?`. -/
def targetProposalScope? (g : Game) : Option (Nat × PlayerId × ProposalCompleteStep) :=
  if g.isNestedManaProposalScope then
    (findSecondProposalScope g.tasks g.tasks.size false (Nat.le_refl _)).orElse
      fun _ => g.currentProposalScope?
  else
    g.currentProposalScope?

/-- The `ProposalCheckpoint` paired with `g.targetProposalScope?`. -/
def targetProposalCheckpoint? (g : Game) : Option ProposalCheckpoint :=
  g.targetProposalScope?.bind fun (evSz, _, _) => g.proposalCheckpointFor? evSz

/-- Whether `g.currentBatch` is the pre-existing open batch recorded on
`g.targetProposalCheckpoint?`. -/
def isPreProposalCheckpointBatch (g : Game) : Bool :=
  match g.currentBatch, g.targetProposalCheckpoint? with
  | some (curBid, _), some ckpt => ckpt.state.currentBatch.map Prod.fst == some curBid
  | _, _ => false

/-- Topmost suspended `InterpState` on `g.tasks`, if any. -/
def topInterp? (g : Game) : Option InterpState :=
  g.tasks.findSomeRev? fun | .interp st => some st | _ => none

/-- Capture the current pre-batch board snapshot together with its event-log index. -/
@[inline] def captureOpenBatchSnapshot (g : Game) : OpenBatchSnapshot :=
  { objects := g.objects
    players := g.players
    effects := g.activeEffects
    pending := g.pending
    stack := g.stack
    startIdx? := some g.events.size }

/-- Project `snap` onto `g` to form a pre-batch `GameSnapshot`. -/
@[inline] def withOpenBatchSnapshot (g : Game) (snap : OpenBatchSnapshot := g.openBatch)
    (eventsEnd? : Option Nat := none) : Game :=
  let evs :=
    match eventsEnd? with
    | some n => g.events.extract 0 (min n g.events.size)
    | none => g.events
  let ix0 := g.stateIndex.rebuildObjects snap.objects
  let ix :=
    if evs.size == g.events.size then ix0
    else if h : evs.size ≤ ix0.indexedEventsSize then ix0.truncateEvents evs.size h
    else { ix0 with indexedEventsSize := 0 }
  { g with
    objects := snap.objects
    stateIndex := ix
    players := snap.players
    activeEffects := snap.effects
    pending := snap.pending
    stack := snap.stack
    openBatchSuppressInteractive := false
    taskInsertBase := none
    taskStopDepths := #[]
    events := evs }

/-- Top continuation frame, or `{}` when no frame has been pushed yet. -/
@[inline] def topFrame (g : Game) : ContinuationFrame :=
  g.continuations.back?.getD {}

/-- Update the top continuation frame when an active frame is on `g.continuations`. -/
@[inline] def modifyTopFrame (g : Game) (f : ContinuationFrame → ContinuationFrame) : Game :=
  match g.continuations.back? with
  | none => g
  | some top => { g with continuations := g.continuations.pop.push (f top) }

@[inline] def pendingDrawAfterScry (g : Game) := g.topFrame.pendingDrawAfterScry
@[inline] def recentTokenIds (g : Game) := g.topFrame.recentTokenIds
@[inline] def pendingFreeCopies (g : Game) := g.topFrame.pendingFreeCopies
@[inline] def pendingFreeCopiesSpec (g : Game) := g.topFrame.pendingFreeCopiesSpec
@[inline] def pendingMayCastFromExile (g : Game) := g.topFrame.pendingMayCastFromExile
@[inline] def pendingMayCastSpec (g : Game) := g.topFrame.pendingMayCastSpec
@[inline] def postCastCleanup (g : Game) := g.topFrame.postCastCleanup
@[inline] def surveilReturnMvAtMost (g : Game) := g.topFrame.surveilReturnMvAtMost
@[inline] def conniveSource (g : Game) := g.topFrame.conniveSource
@[inline] def thirstDiscardsLeft (g : Game) := g.topFrame.thirstDiscardsLeft
@[inline] def thirstDiscardType (g : Game) := g.topFrame.thirstDiscardType
@[inline] def pendingDiscardsLeft (g : Game) := g.topFrame.pendingDiscardsLeft
@[inline] def discardCountPerPlayer (g : Game) := g.topFrame.discardCountPerPlayer
@[inline] def discardBatch (g : Game) := g.topFrame.discardBatch
@[inline] def stagedAttackTokenBatches (g : Game) := g.topFrame.stagedAttackTokenBatches
@[inline] def resolvingContext (g : Game) := g.topFrame.resolvingContext
@[inline] def stashedCause (g : Game) := g.topFrame.stashedCause
@[inline] def resolvingSpell (g : Game) : Option ObjectId :=
  g.continuations.reverse.findSome? (·.resolvingSpell)
@[inline] def resolvingAbility (g : Game) : Option ObjectId :=
  g.continuations.reverse.findSome? (·.resolvingAbility)
@[inline] def resolvingModes (g : Game) : Option (Array Nat) :=
  g.topFrame.resolvingModes
@[inline] def resolvingDivision (g : Game) := g.topFrame.resolvingDivision
@[inline] def resolvingSkippedSlots (g : Game) := g.topFrame.resolvingSkippedSlots
@[inline] def afterRandom (g : Game) := g.topFrame.afterRandom
@[inline] def resolutionFinish (g : Game) := g.topFrame.resolutionFinish
@[inline] def pendingResolvedEvent (g : Game) := g.topFrame.pendingResolvedEvent
@[inline] def currentStepEnv (g : Game) : Array (VarId × StepOutcome) := g.topFrame.stepEnv
@[inline] def currentTriggerLkiObjects (g : Game) : Array (ObjectId × EventObject) := g.topFrame.triggerLkiObjects
@[inline] def extraTurnPlayers (g : Game) : Array PlayerId := g.extraTurns.map (·.player)

/-- Update `p` in place if `p` is in `g.players`. -/
def modifyPlayer (g : Game) (p : PlayerId) (f : Player → Player) : Game :=
  if h : p.idx < g.players.size then
    let pl := g.players[p.idx]
    { g with players := g.players.set p.idx (f pl) h }
  else g

/-- Index of object `id` in `g.objects` in $O(1)$ via `g.stateIndex` (falling back
to a linear scan only if `g.objects` was replaced externally without updating `stateIndex`). -/
@[inline] def findObjectIdx? (g : Game) (id : ObjectId) : Option Nat :=
  let ix := g.stateIndex
  if ix.objCount == g.objects.size then
    match ix.findObjIdx? id with
    | some idx =>
      if h : idx < g.objects.size then
        if g.objects[idx].id == id then some idx
        else g.objects.findIdx? (·.id == id)
      else g.objects.findIdx? (·.id == id)
    | none => none
  else
    g.objects.findIdx? (·.id == id)

/-- Look up object `id` in $O(1)$ via `g.stateIndex`. -/
@[inline] def findObject? (g : Game) (id : ObjectId) : Option GameObject :=
  match g.findObjectIdx? id with
  | some idx => g.objects[idx]?
  | none => none

/-- `p` is a valid seat index in `g.players`. -/
def HasPlayer (g : Game) (p : PlayerId) : Prop :=
  p.idx < g.players.size

instance instDecidableHasPlayer (g : Game) (p : PlayerId) : Decidable (g.HasPlayer p) :=
  inferInstanceAs (Decidable (p.idx < g.players.size))

/-- `id` is present in `g.objects` (as observed by `g.findObject?`). -/
def HasObject (g : Game) (id : ObjectId) : Prop :=
  (g.findObject? id).isSome = true

/-- Every seat in `players` has `players[i].id.idx = i`. -/
def PlayerSeatsAligned (players : Array Player) : Prop :=
  ∀ (i : Nat) (h : i < players.size), players[i].id.idx = i

/-- Every object in `objs` carries a unique `ObjectId`. -/
def DistinctObjectIds (objs : Array GameObject) : Prop :=
  ∀ (i j : Nat) (hi : i < objs.size) (hj : j < objs.size), objs[i].id = objs[j].id → i = j

/-- Cohesive core state invariant for `Game`, bundling seat alignment, unique
object IDs, `StateIndex` synchronization, monotonic ID allocator bounds,
owned-zone and stack referential integrity, and CR 734.1 proposal-scope pairing. -/
structure CoreInv (g : Game) : Prop where
  seatsAligned : PlayerSeatsAligned g.players
  distinctIds : DistinctObjectIds g.objects
  indexValid : StateIndex.Valid g.stateIndex g.objects g.events
  objIdBounds : ∀ o ∈ g.objects, o.id.raw < g.nextObjectId
  effectIdBounds : ∀ e ∈ g.activeEffects, e.1.raw < g.nextEffectId
  ownedZonesIntegrity : ∀ pl ∈ g.players,
    (∀ id ∈ pl.library, g.HasObject id) ∧
    (∀ id ∈ pl.hand, g.HasObject id) ∧
    (∀ id ∈ pl.graveyard, g.HasObject id)
  stackIntegrity : ∀ se ∈ g.stack, g.HasObject se.objectId
  proposalScopePairing :
    (∀ f ∈ g.tasks, ∀ evSz : Nat,
      f.proposalScopeEventsSize? = some evSz →
      ∃ c ∈ g.proposalCheckpoints, c.eventsSize = evSz) ∧
    (∀ c ∈ g.proposalCheckpoints,
      ∃ f ∈ g.tasks, f.proposalScopeEventsSize? = some c.eventsSize)

theorem CoreInv.indexObjectsValid {g : Game} (h : g.CoreInv) :
    g.stateIndex.ObjectsValid g.objects :=
  h.indexValid.1

theorem CoreInv.indexEventsValid {g : Game} (h : g.CoreInv) :
    g.stateIndex.EventsValid g.events :=
  h.indexValid.2

theorem CoreInv.hasPlayer_of_mem {g : Game} (h : g.CoreInv) {pl : Player}
    (hmem : pl ∈ g.players) : g.HasPlayer pl.id := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hmem
  unfold HasPlayer
  rw [h.seatsAligned i hi]
  exact hi

private theorem objectId_eq_of_beq {a b : ObjectId} (h : (a == b) = true) : a = b := by
  cases a; cases b
  rename_i r1 r2
  change (r1 == r2) = true at h
  simp only [beq_iff_eq] at h
  exact congrArg ObjectId.mk h

theorem findObjectIdx?_lt (g : Game) (id : ObjectId) (i : Nat)
    (h : g.findObjectIdx? id = some i) : i < g.objects.size := by
  unfold findObjectIdx? at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · simp only [Option.some.injEq] at h
          subst h
          assumption
        · exact (Array.findIdx?_eq_some_iff_getElem.mp h).1
      · exact (Array.findIdx?_eq_some_iff_getElem.mp h).1
    · cases h
  · exact (Array.findIdx?_eq_some_iff_getElem.mp h).1

theorem findObjectIdx?_get_id (g : Game) (id : ObjectId) (i : Nat)
    (h : g.findObjectIdx? id = some i) :
    (g.objects[i]'(g.findObjectIdx?_lt id i h)).id = id := by
  unfold findObjectIdx? at h
  dsimp only at h
  split at h
  · split at h
    · split at h
      · split at h
        · rename_i _ _ _ hbeq
          simp only [Option.some.injEq] at h
          subst h
          exact objectId_eq_of_beq hbeq
        · exact objectId_eq_of_beq (Array.findIdx?_eq_some_iff_getElem.mp h).2.1
      · exact objectId_eq_of_beq (Array.findIdx?_eq_some_iff_getElem.mp h).2.1
    · cases h
  · exact objectId_eq_of_beq (Array.findIdx?_eq_some_iff_getElem.mp h).2.1

theorem option_bind_findObjectIdx?_lt (g : Game) (id? : Option ObjectId) (i : Nat)
    (h : id?.bind g.findObjectIdx? = some i) : i < g.objects.size := by
  cases id? with
  | none => cases h
  | some id => exact g.findObjectIdx?_lt id i h

theorem findObject?_get_id (g : Game) (id : ObjectId) (o : GameObject)
    (h : g.findObject? id = some o) : o.id = id := by
  unfold findObject? at h
  cases hidx : g.findObjectIdx? id with
  | none => simp [hidx] at h
  | some i =>
    have hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    simp only [hidx, Array.getElem?_eq_getElem hi, Option.some.injEq] at h
    subst h
    exact g.findObjectIdx?_get_id id i hidx

theorem findObject?_some_iff_findObjectIdx?_some (g : Game) (id : ObjectId) :
    (g.findObject? id).isSome = (g.findObjectIdx? id).isSome := by
  unfold findObject?
  cases hidx : g.findObjectIdx? id with
  | none => rfl
  | some i =>
    have hi : i < g.objects.size := g.findObjectIdx?_lt id i hidx
    simp [Array.getElem?_eq_getElem hi]

/-- Proof-carrying lookup of player `p` in `g.players`. -/
@[inline] def playerOf (g : Game) (p : PlayerId) (h : g.HasPlayer p) : Player :=
  g.players[p.idx]'h

/-- Checked lookup of player `p` in `g.players` via `Game.playerOf`. -/
@[inline] def findPlayer? (g : Game) (p : PlayerId) : Option Player :=
  if h : g.HasPlayer p then some (g.playerOf p h) else none

/-- Display name of player `p` (or `""` if `p` is not a valid seat). -/
@[inline] def playerName (g : Game) (p : PlayerId) : String :=
  if h : g.HasPlayer p then (g.playerOf p h).name else ""

/-- Proof-carrying lookup of object `id` in `g.objects`. -/
@[inline] def object (g : Game) (id : ObjectId) (h : g.HasObject id) : GameObject :=
  (g.findObject? id).get h

theorem findPlayer?_some_hasPlayer {g : Game} {p : PlayerId} {pl : Player}
    (h : g.findPlayer? p = some pl) : g.HasPlayer p := by
  unfold findPlayer? at h
  split at h
  · assumption
  · cases h

private theorem objectId_beq_self (id : ObjectId) : (id == id) = true := by
  cases id with
  | mk r => exact beq_self_eq_true r

theorem findPlayer?_eq_some_of_hasPlayer (g : Game) (p : PlayerId) (hp : g.HasPlayer p) :
    g.findPlayer? p = some (g.playerOf p hp) := by
  unfold findPlayer?
  simp [hp]

theorem findObject?_some_hasObject {g : Game} {id : ObjectId} {o : GameObject}
    (h : g.findObject? id = some o) : g.HasObject id := by
  unfold HasObject
  simp [h]

theorem object_eq_of_findObject? {g : Game} {id : ObjectId} {o : GameObject}
    (h : g.findObject? id = some o) :
    g.object id (findObject?_some_hasObject h) = o := by
  unfold object
  simp [h]

theorem object_id (g : Game) (id : ObjectId) (h : g.HasObject id) :
    (g.object id h).id = id := by
  unfold object
  exact g.findObject?_get_id id ((g.findObject? id).get h) (Option.some_get h).symm

theorem hasObject_exists_idx {g : Game} {id : ObjectId} (h : g.HasObject id) :
    ∃ (k : Nat) (hk : k < g.objects.size), g.objects[k].id = id := by
  unfold HasObject at h
  rw [findObject?_some_iff_findObjectIdx?_some] at h
  cases hf : g.findObjectIdx? id with
  | none => simp [hf] at h
  | some i => exact ⟨i, g.findObjectIdx?_lt id i hf, g.findObjectIdx?_get_id id i hf⟩

private theorem array_findIdx?_eq_of_same_id {a b : Array GameObject}
    (hsz : a.size = b.size)
    (hid : ∀ (k : Nat) (hk : k < a.size), a[k].id = (b[k]'(hsz ▸ hk)).id)
    (id : ObjectId) :
    a.findIdx? (·.id == id) = b.findIdx? (·.id == id) := by
  have hmap : a.map (·.id == id) = b.map (·.id == id) := by
    apply Array.ext
    · simp [hsz]
    · intro k hk1 hk2
      simp only [Array.size_map] at hk1
      simp only [Array.getElem_map]
      rw [hid k hk1]
  have haux : ∀ (xs : Array GameObject),
      xs.findIdx? (·.id == id) = (xs.map (·.id == id)).findIdx? (· == true) := by
    intro xs
    cases h1 : xs.findIdx? (·.id == id) with
    | none =>
      symm
      rw [Array.findIdx?_eq_none_iff]
      intro v hv
      obtain ⟨o, ho, rfl⟩ := Array.mem_map.mp hv
      have hfalse := Array.findIdx?_eq_none_iff.mp h1 o ho
      simp [hfalse]
    | some i =>
      symm
      obtain ⟨hi, hti, hprev⟩ := Array.findIdx?_eq_some_iff_getElem.mp h1
      rw [Array.findIdx?_eq_some_iff_getElem]
      refine ⟨by simp [hi], by simp [hti], fun j hj => by simp [hprev j hj]⟩
  rw [haux a, haux b, hmap]

theorem findObjectIdx?_eq_of_sameObjIds {g1 g2 : Game}
    (hsz : g1.objects.size = g2.objects.size)
    (hid : ∀ (k : Nat) (hk : k < g1.objects.size), g1.objects[k].id = (g2.objects[k]'(hsz ▸ hk)).id)
    (hcnt : g1.stateIndex.objCount = g2.stateIndex.objCount)
    (hslots : g1.stateIndex.objSlots = g2.stateIndex.objSlots)
    (hov : g1.stateIndex.objOverflow = g2.stateIndex.objOverflow)
    (id : ObjectId) :
    g1.findObjectIdx? id = g2.findObjectIdx? id := by
  have hfind : g1.stateIndex.findObjIdx? id = g2.stateIndex.findObjIdx? id := by
    unfold StateIndex.findObjIdx?
    rw [hslots, hov]
  have hlin : g1.objects.findIdx? (·.id == id) = g2.objects.findIdx? (·.id == id) :=
    array_findIdx?_eq_of_same_id hsz hid id
  have hcntEq : (g1.stateIndex.objCount == g1.objects.size) = (g2.stateIndex.objCount == g2.objects.size) := by
    rw [hcnt, hsz]
  unfold findObjectIdx?
  dsimp only
  rw [hcntEq, hfind, hlin]
  split
  · cases g2.stateIndex.findObjIdx? id with
    | none => rfl
    | some idx =>
      by_cases hlt1 : idx < g1.objects.size
      · have hlt2 : idx < g2.objects.size := hsz ▸ hlt1
        simp only [hlt1, hlt2, ↓reduceDIte, hid idx hlt1]
      · have hlt2 : ¬(idx < g2.objects.size) := fun h => hlt1 (hsz.symm ▸ h)
        simp only [hlt1, hlt2, ↓reduceDIte]
  · rfl

theorem hasObject_iff_of_sameObjIds {g1 g2 : Game}
    (hsz : g1.objects.size = g2.objects.size)
    (hid : ∀ (k : Nat) (hk : k < g1.objects.size), g1.objects[k].id = (g2.objects[k]'(hsz ▸ hk)).id)
    (hcnt : g1.stateIndex.objCount = g2.stateIndex.objCount)
    (hslots : g1.stateIndex.objSlots = g2.stateIndex.objSlots)
    (hov : g1.stateIndex.objOverflow = g2.stateIndex.objOverflow)
    (id : ObjectId) :
    g1.HasObject id ↔ g2.HasObject id := by
  unfold HasObject
  rw [findObject?_some_iff_findObjectIdx?_some, findObject?_some_iff_findObjectIdx?_some,
    findObjectIdx?_eq_of_sameObjIds hsz hid hcnt hslots hov id]

theorem modifyPlayer_hasPlayer_iff (g : Game) (p q : PlayerId) (f : Player → Player) :
    (g.modifyPlayer p f).HasPlayer q ↔ g.HasPlayer q := by
  unfold HasPlayer modifyPlayer
  split <;> simp

theorem modifyPlayer_hasObject_iff (g : Game) (p : PlayerId) (f : Player → Player) (id : ObjectId) :
    (g.modifyPlayer p f).HasObject id ↔ g.HasObject id := by
  unfold modifyPlayer
  split
  · exact hasObject_iff_of_sameObjIds rfl (fun _ _ => rfl) rfl rfl rfl id
  · exact Iff.rfl

/-- Update the object at array slot `i` when its `id` and `zone` are unchanged ($O(1)$,
leaving `g.stateIndex` untouched). -/
@[noinline] def setObjectAt (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size)
    (_hid : g.objects[i].id = o.id)
    (_hzone : g.objects[i].zone = o.zone) : Game :=
  { g with objects := g.objects.set i o hi }

theorem setObjectAt_hasObject_iff (g : Game) (i : Nat) (o : GameObject)
    (hi : i < g.objects.size) (hid : g.objects[i].id = o.id) (hzone : g.objects[i].zone = o.zone)
    (id : ObjectId) :
    (g.setObjectAt i o hi hid hzone).HasObject id ↔ g.HasObject id := by
  refine hasObject_iff_of_sameObjIds (g1 := g.setObjectAt i o hi hid hzone) (g2 := g)
    (by simp [setObjectAt]) ?_ rfl rfl rfl id
  intro k hk
  simp only [setObjectAt, Array.size_set] at hk
  simp only [setObjectAt, Array.getElem_set]
  split
  · rename_i heq; subst heq; exact hid.symm
  · rfl

/-- Replace `g.objects` with `objs` and rebuild the object/zone portion of `g.stateIndex`. -/
def withObjects (g : Game) (objs : Array GameObject) : Game :=
  { g with
    objects := objs
    stateIndex := g.stateIndex.rebuildObjects objs }

/-- Insert `o` (or replace an existing object with the same `id`), keeping `g.stateIndex` synced. -/
def putObject (g : Game) (o : GameObject) : Game :=
  let g :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hcnt : g.stateIndex.objCount = g.objects.size := by
    dsimp only [g]
    split
    · rename_i h
      exact beq_iff_eq.mp h
    · exact StateIndex.rebuildObjects_objCount _ _
  match h : g.findObjectIdx? o.id with
  | some i =>
    have hi : i < g.objects.size := g.findObjectIdx?_lt o.id i h
    let oldObj := g.objects[i]
    { g with
      objects := g.objects.set i o hi
      stateIndex := g.stateIndex.recordReplace oldObj o i }
  | none =>
    let idx := g.objects.size
    { g with
      objects := g.objects.push o
      stateIndex := g.stateIndex.recordInsert o idx hcnt.symm }

/-- Remove object `id` from `g.objects` if present, preserving order and syncing `g.stateIndex`. -/
def removeObjectById (g : Game) (id : ObjectId) : Game :=
  let g :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  match h : g.findObjectIdx? id with
  | some k =>
    have hk : k < g.objects.size := g.findObjectIdx?_lt id k h
    let oldObj := g.objects[k]
    let objs' := g.objects.eraseIdx k hk
    { g with
      objects := objs'
      stateIndex := g.stateIndex.recordRemove oldObj k objs' }
  | none => g

/-- Remove `oldId` (if present) and append `fresh` at the end of `g.objects` (matching
`(g.objects.filter (·.id != oldId)).push fresh` element-for-element while syncing `g.stateIndex`). -/
def replaceObjectMoved (g : Game) (oldId : ObjectId) (fresh : GameObject) : Game :=
  (g.removeObjectById oldId).putObject fresh

/-- Replace existing object `oldId` in place with `fresh`, syncing `g.stateIndex` in place
without scanning or copying `g.objects` (used for transient projections such as `afterSnap`). -/
def swapObjectById (g : Game) (oldId : ObjectId) (fresh : GameObject) : Game :=
  let g :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  match h : g.findObjectIdx? oldId with
  | some i =>
    have hi : i < g.objects.size := g.findObjectIdx?_lt oldId i h
    let oldObj := g.objects[i]
    { g with
      objects := g.objects.set i fresh hi
      stateIndex := g.stateIndex.recordReplace oldObj fresh i }
  | none => g.putObject fresh

/-- Append `e` to `g.events` while keeping `g.stateIndex` effect-timestamp and
per-turn event caches synchronized in $O(1)$. -/
@[inline] def pushEvent (g : Game) (e : GameEvent) : Game :=
  let idx := g.events.size
  let evs := g.events.push e
  let ix :=
    if g.stateIndex.indexedEventsSize == idx then
      g.stateIndex.recordEvent e idx
    else
      g.stateIndex.rebuildEvents evs
  { g with events := evs, stateIndex := ix }

theorem pushEvent_hasObject_iff (g : Game) (e : GameEvent) (id : ObjectId) :
    (g.pushEvent e).HasObject id ↔ g.HasObject id := by
  have hobj : (g.pushEvent e).stateIndex.objCount = g.stateIndex.objCount ∧
      (g.pushEvent e).stateIndex.objSlots = g.stateIndex.objSlots ∧
      (g.pushEvent e).stateIndex.objOverflow = g.stateIndex.objOverflow := by
    unfold pushEvent
    dsimp only
    split
    · exact StateIndex.recordEvent_objFields g.stateIndex e g.events.size
    · exact StateIndex.rebuildEvents_objFields g.stateIndex (g.events.push e)
  exact hasObject_iff_of_sameObjIds (g1 := g.pushEvent e) (g2 := g)
    rfl (fun _ _ => rfl) hobj.1 hobj.2.1 hobj.2.2 id

theorem putObject_hasObject (g : Game) (o : GameObject) :
    (g.putObject o).HasObject o.id := by
  unfold HasObject
  rw [findObject?_some_iff_findObjectIdx?_some]
  unfold putObject
  let g0 :=
    if g.stateIndex.objCount == g.objects.size then g
    else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
  have hcnt : g0.stateIndex.objCount = g0.objects.size := by
    dsimp only [g0]; split
    · rename_i h; exact beq_iff_eq.mp h
    · exact StateIndex.rebuildObjects_objCount _ _
  have hcntB : (g0.stateIndex.objCount == g0.objects.size) = true := beq_iff_eq.mpr hcnt
  dsimp only
  split
  · rename_i i hfind
    have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i hfind
    have hid : g0.objects[i].id = o.id := g0.findObjectIdx?_get_id o.id i hfind
    have hidxNotNone : g0.stateIndex.findObjIdx? o.id ≠ none := by
      intro hnone
      unfold findObjectIdx? at hfind
      dsimp only at hfind
      change (if (g0.stateIndex.objCount == g0.objects.size) = true then
        match g0.stateIndex.findObjIdx? o.id with
        | some idx =>
          if h : idx < g0.objects.size then
            if (g0.objects[idx].id == o.id) = true then some idx
            else g0.objects.findIdx? (fun x => x.id == o.id)
          else g0.objects.findIdx? (fun x => x.id == o.id)
        | none => none
      else g0.objects.findIdx? (fun x => x.id == o.id)) = some i at hfind
      rw [hcntB, hnone] at hfind
      cases hfind
    let g1 : Game :=
      { g0 with
        objects := g0.objects.set i o hi
        stateIndex := g0.stateIndex.recordReplace g0.objects[i] o i }
    have hrepObj : g1.stateIndex.objCount = g0.stateIndex.objCount ∧
        g1.stateIndex.objSlots = g0.stateIndex.objSlots ∧
        g1.stateIndex.objOverflow = g0.stateIndex.objOverflow := by
      dsimp only [g1]
      unfold StateIndex.recordReplace
      dsimp only
      have hb : (g0.objects[i].id == o.id) = true := by rw [hid]; exact objectId_beq_self o.id
      simp only [hb, ↓reduceIte, Bool.true_and]
      split
      · exact ⟨rfl, rfl, rfl⟩
      · have hr := StateIndex.removeZoneId_objFields g0.stateIndex g0.objects[i].id g0.objects[i].zone
        have ha := StateIndex.addZoneId_objFields (g0.stateIndex.removeZoneId g0.objects[i].id g0.objects[i].zone) o.id o.zone
        exact ⟨ha.1.trans hr.1, ha.2.1.trans hr.2.1, ha.2.2.trans hr.2.2⟩
    have hg1Cnt : g1.stateIndex.objCount = g1.objects.size := by
      rw [hrepObj.1, hcnt]; simp [g1]
    have hg1Find : g1.stateIndex.findObjIdx? o.id = g0.stateIndex.findObjIdx? o.id := by
      unfold StateIndex.findObjIdx?; rw [hrepObj.2.1, hrepObj.2.2]
    have hlinSome : ((g0.objects.set i o hi).findIdx? (·.id == o.id)).isSome = true := by
      cases hf : (g0.objects.set i o hi).findIdx? (·.id == o.id) with
      | some _ => rfl
      | none =>
        have hfalse := Array.findIdx?_eq_none_iff.mp hf o (by
          rw [Array.mem_iff_getElem]
          exact ⟨i, by simp [hi], by simp⟩)
        rw [objectId_beq_self o.id] at hfalse
        cases hfalse
    change (g1.findObjectIdx? o.id).isSome = true
    unfold findObjectIdx?
    dsimp only
    simp only [beq_iff_eq.mpr hg1Cnt, ↓reduceIte, hg1Find]
    cases h0 : g0.stateIndex.findObjIdx? o.id with
    | none => exact absurd h0 hidxNotNone
    | some j =>
      dsimp only
      split
      · split
        · rfl
        · exact hlinSome
      · exact hlinSome
  · rename_i hnone
    let idx := g0.objects.size
    let g1 : Game :=
      { g0 with
        objects := g0.objects.push o
        stateIndex := g0.stateIndex.recordInsert o idx hcnt.symm }
    have hg1Cnt : (g1.stateIndex.objCount == g1.objects.size) = true := by
      simp [g1, StateIndex.recordInsert, idx]
    have hg1Find : g1.stateIndex.findObjIdx? o.id = some idx := by
      have ha := StateIndex.addZoneId_objFields (g0.stateIndex.setObjIdx o.id (some idx)) o.id o.zone
      change (({ (g0.stateIndex.setObjIdx o.id (some idx)).addZoneId o.id o.zone with objCount := idx + 1 }).findObjIdx? o.id) = some idx
      unfold StateIndex.findObjIdx?
      dsimp only
      rw [ha.2.1, ha.2.2]
      exact StateIndex.setObjIdx_findObjIdx?_self g0.stateIndex o.id (some idx)
    have hltIdx : idx < g1.objects.size := by simp [g1, idx]
    have hgetIdx : (g1.objects[idx]'hltIdx).id = o.id := by simp [g1, idx]
    have hbeq : (o.id == o.id) = true := objectId_beq_self o.id
    change (g1.findObjectIdx? o.id).isSome = true
    unfold findObjectIdx?
    dsimp only
    simp only [hg1Cnt, ↓reduceIte, hg1Find, hltIdx, ↓reduceDIte, hgetIdx, hbeq, Option.isSome_some]

theorem putObject_hasObject_of_hasObject (g : Game) (o : GameObject) (id : ObjectId)
    (h : g.HasObject id) : (g.putObject o).HasObject id := by
  by_cases heq : id = o.id
  · subst heq; exact putObject_hasObject g o
  · obtain ⟨k, hk, hkid⟩ := hasObject_exists_idx h
    unfold HasObject
    rw [findObject?_some_iff_findObjectIdx?_some]
    unfold putObject
    let g0 :=
      if g.stateIndex.objCount == g.objects.size then g
      else { g with stateIndex := g.stateIndex.rebuildObjects g.objects }
    have hg0Objs : g0.objects = g.objects := by dsimp only [g0]; split <;> rfl
    have hcnt : g0.stateIndex.objCount = g0.objects.size := by
      dsimp only [g0]; split
      · rename_i hc; exact beq_iff_eq.mp hc
      · exact StateIndex.rebuildObjects_objCount _ _
    have hcntB : (g0.stateIndex.objCount == g0.objects.size) = true := beq_iff_eq.mpr hcnt
    have hidxNotNone : g0.stateIndex.findObjIdx? id ≠ none := by
      dsimp only [g0]
      split
      · rename_i hc
        intro hnone
        unfold HasObject at h
        rw [findObject?_some_iff_findObjectIdx?_some] at h
        unfold findObjectIdx? at h
        dsimp only at h
        rw [hc, hnone] at h
        simp at h
      · have hsome := StateIndex.rebuildObjects_findObjIdx?_isSome_of_mem g.stateIndex g.objects id ⟨k, hk, hkid⟩
        intro hnone
        simp [hnone] at hsome
    dsimp only
    split
    · rename_i i hfind
      have hi : i < g0.objects.size := g0.findObjectIdx?_lt o.id i hfind
      have hid : g0.objects[i].id = o.id := g0.findObjectIdx?_get_id o.id i hfind
      let g1 : Game :=
        { g0 with
          objects := g0.objects.set i o hi
          stateIndex := g0.stateIndex.recordReplace g0.objects[i] o i }
      have hrepObj : g1.stateIndex.objCount = g0.stateIndex.objCount ∧
          g1.stateIndex.objSlots = g0.stateIndex.objSlots ∧
          g1.stateIndex.objOverflow = g0.stateIndex.objOverflow := by
        dsimp only [g1]
        unfold StateIndex.recordReplace
        dsimp only
        have hb : (g0.objects[i].id == o.id) = true := by rw [hid]; exact objectId_beq_self o.id
        simp only [hb, ↓reduceIte, Bool.true_and]
        split
        · exact ⟨rfl, rfl, rfl⟩
        · have hr := StateIndex.removeZoneId_objFields g0.stateIndex g0.objects[i].id g0.objects[i].zone
          have ha := StateIndex.addZoneId_objFields (g0.stateIndex.removeZoneId g0.objects[i].id g0.objects[i].zone) o.id o.zone
          exact ⟨ha.1.trans hr.1, ha.2.1.trans hr.2.1, ha.2.2.trans hr.2.2⟩
      have hg1Cnt : g1.stateIndex.objCount = g1.objects.size := by
        rw [hrepObj.1, hcnt]; simp [g1]
      have hg1Find : g1.stateIndex.findObjIdx? id = g0.stateIndex.findObjIdx? id := by
        unfold StateIndex.findObjIdx?; rw [hrepObj.2.1, hrepObj.2.2]
      have hk0 : k < g0.objects.size := hg0Objs ▸ hk
      have hkid0 : g0.objects[k].id = id := by
        have : g0.objects[k]'hk0 = g.objects[k]'hk := by simp [hg0Objs]
        rw [this, hkid]
      have hne_ik : i ≠ k := fun h => heq (by subst h; rw [← hkid0, hid])
      have hlinSome : ((g0.objects.set i o hi).findIdx? (·.id == id)).isSome = true := by
        cases hf : (g0.objects.set i o hi).findIdx? (·.id == id) with
        | some _ => rfl
        | none =>
          have hmem : g0.objects[k] ∈ g0.objects.set i o hi := by
            rw [Array.mem_iff_getElem]
            exact ⟨k, by simp [hk0], by simp [Array.getElem_set, hne_ik]⟩
          have hfalse := Array.findIdx?_eq_none_iff.mp hf g0.objects[k] hmem
          rw [hkid0, objectId_beq_self id] at hfalse
          cases hfalse
      change (g1.findObjectIdx? id).isSome = true
      unfold findObjectIdx?
      dsimp only
      simp only [beq_iff_eq.mpr hg1Cnt, ↓reduceIte, hg1Find]
      cases h0 : g0.stateIndex.findObjIdx? id with
      | none => exact absurd h0 hidxNotNone
      | some j =>
        dsimp only
        split
        · split
          · rfl
          · exact hlinSome
        · exact hlinSome
    · rename_i hnone
      let idx := g0.objects.size
      let g1 : Game :=
        { g0 with
          objects := g0.objects.push o
          stateIndex := g0.stateIndex.recordInsert o idx hcnt.symm }
      have hg1Cnt : (g1.stateIndex.objCount == g1.objects.size) = true := by
        simp [g1, StateIndex.recordInsert, idx]
      have hg1Find : g1.stateIndex.findObjIdx? id = g0.stateIndex.findObjIdx? id := by
        have ha := StateIndex.addZoneId_objFields (g0.stateIndex.setObjIdx o.id (some idx)) o.id o.zone
        change (({ (g0.stateIndex.setObjIdx o.id (some idx)).addZoneId o.id o.zone with objCount := idx + 1 }).findObjIdx? id) = _
        unfold StateIndex.findObjIdx?
        dsimp only
        rw [ha.2.1, ha.2.2]
        exact StateIndex.setObjIdx_findObjIdx?_ne g0.stateIndex o.id id (some idx) heq
      have hk0 : k < g0.objects.size := hg0Objs ▸ hk
      have hkid0 : g0.objects[k].id = id := by
        have : g0.objects[k]'hk0 = g.objects[k]'hk := by simp [hg0Objs]
        rw [this, hkid]
      have hlinSome : ((g0.objects.push o).findIdx? (·.id == id)).isSome = true := by
        cases hf : (g0.objects.push o).findIdx? (·.id == id) with
        | some _ => rfl
        | none =>
          have hmem : g0.objects[k] ∈ g0.objects.push o := Array.mem_push_of_mem o (Array.getElem_mem hk0)
          have hfalse := Array.findIdx?_eq_none_iff.mp hf g0.objects[k] hmem
          rw [hkid0, objectId_beq_self id] at hfalse
          cases hfalse
      change (g1.findObjectIdx? id).isSome = true
      unfold findObjectIdx?
      dsimp only
      simp only [hg1Cnt, ↓reduceIte, hg1Find]
      cases h0 : g0.stateIndex.findObjIdx? id with
      | none => exact absurd h0 hidxNotNone
      | some j =>
        dsimp only
        split
        · split
          · rfl
          · exact hlinSome
        · exact hlinSome

/-- Half-open `[lo, hi)` event-index slice covering all events on `targetTurn` in $O(1)$
when turns are monotonic, falling back to `(0, g.events.size)` otherwise. -/
@[inline] def turnEventRange (g : Game) (targetTurn : Nat) : Nat × Nat :=
  let ix := g.stateIndex
  let (lo, hi) :=
    if ix.indexedEventsSize == g.events.size && ix.turnsMonotonic then
      ix.turnRangeFor targetTurn
    else
      (0, g.events.size)
  (min (max lo g.restartEventIdx) hi, hi)

/-- Event slice belonging to the current game (`[g.restartEventIdx, g.events.size)`),
preserving the full `g.events` replay log while isolating game-history queries across
CR 727 game restarts (e.g. *Karn Liberated*). -/
@[inline] def currentGameEvents (g : Game) : Array GameEvent :=
  if g.restartEventIdx == 0 then g.events
  else g.events.extract g.restartEventIdx g.events.size

theorem mem_events_of_mem_currentGameEvents {g : Game} {e : GameEvent}
    (h : e ∈ g.currentGameEvents) : e ∈ g.events := by
  unfold currentGameEvents at h
  split at h
  · exact h
  · rw [Array.mem_iff_getElem] at h ⊢
    rcases h with ⟨i, hi, rfl⟩
    rw [Array.size_extract] at hi
    refine ⟨g.restartEventIdx + i, by omega, ?_⟩
    rw [Array.getElem_extract]

/-- Objects currently in a non-player-owned zone (`battlefield`, `stack`, `exile`,
`command`, `ante`, `outside`), iterated via `g.stateIndex` instead of scanning all
`g.objects`. For `.battlefield`, includes phased-out permanents (callers check
`isOnBattlefield` or `!o.status.phasedOut`). -/
def zoneObjects (g : Game) (zk : ZoneKind) : Array GameObject :=
  let ix := g.stateIndex
  if ix.objCount == g.objects.size then
    match ix.zoneIds? zk with
    | some ids =>
      ids.filterMap fun id =>
        match g.findObject? id with
        | some o => if o.zone.kind == zk then some o else none
        | none => none
    | none =>
      g.objects.filter (·.zone.kind == zk)
  else
    g.objects.filter (·.zone.kind == zk)

/-- Number of combat phases that have begun on `turn` within `g.events[0..bound)`
(CR 506 / 611.2a, Illusionist's Gambit). -/
def combatPhasesBegunThisTurn (g : Game) (turn : Nat) (bound : Nat := g.events.size) : Nat := Id.run do
  let (lo, hi0) := g.turnEventRange turn
  let hi := min (min hi0 bound) g.events.size
  let mut cnt : Nat := 0
  for h : i in [lo:hi] do
    let e := g.events[i]'(Nat.lt_of_lt_of_le h.upper (Nat.min_le_right _ _))
    if e.turn == turn then
      match e.change with
      | .rules (.turn (.phaseBegan .combat)) => cnt := cnt + 1
      | _ => pure ()
  return cnt

/-- Non-control-dependent core of `durationActive` (CR 611.2). -/
private def durationActiveCore (g : Game) (d : EffectDuration) : Bool :=
  match d with
  | .duringNextCombat t targetC =>
    g.turnNumber == t && g.step.phase == .combat && g.combatPhasesBegunThisTurn t == targetC
  | .duringNextTurnOf p createdTurn =>
    g.turnNumber > createdTurn &&
      (g.activePlayer == p ||
        (g.players[p.idx]?).any (·.teammate == some g.activePlayer) ||
        (g.players[g.activePlayer.idx]?).any (·.teammate == some p))
  | .whileSourceOnBattlefield src =>
    (g.findObject? src).any (·.isOnBattlefield)
  | .whileTapped src =>
    (g.findObject? src).any (fun o => o.isOnBattlefield && o.status.tapped)
  | .untilSourceLeaves src =>
    (g.findObject? src).any (fun o => o.zone == .battlefield)
  | .untilControllersNextUntap oid =>
    (g.findObject? oid).any (fun o => o.zone == .battlefield)
  | .whileSourceHasCounter src k =>
    (g.findObject? src).any (fun o => o.isOnBattlefield && o.status.counterCount k > 0)
  | .whilePlayerHasCounter p k =>
    (g.players[p.idx]?).any (fun pl => !pl.lost && !pl.leftTheGame && pl.counterCount k > 0)
  | .whilePlayerIsMonarch p =>
    (g.players[p.idx]?).any (fun pl => !pl.lost && !pl.leftTheGame && pl.isMonarch)
  | .whileAttached att host =>
    (g.findObject? att).any (fun o => o.isOnBattlefield && o.attachedTo == some host) &&
      (g.findObject? host).any (·.isOnBattlefield)
  | .whileInZone oid z =>
    (g.findObject? oid).any (fun o => o.zone == z)
  | .untilLeaveHandOrNonUpkeep oid =>
    g.step == .upkeep && (g.findObject? oid).any (fun o => o.zone == .hand o.owner)
  | .whileEncoded exId crId =>
    (g.findObject? exId).any (fun o => o.zone == .exile && o.encodedOn? == some crId) &&
      (g.findObject? crId).any (·.isOnBattlefield)
  | .whileFaceUp src =>
    (g.findObject? src).any (fun o => (o.zone == .command || o.zone == .battlefield) && !o.status.faceDown)
  | .untilPlaneswalkAwayFromPlane createdIdx =>
    Id.run do
      let start := min createdIdx g.events.size
      for h : i in [start : g.events.size] do
        match (g.events[i]'h.upper).change with
        | .rules (.player (.planeswalked _ _ fromIds _)) =>
          if fromIds.any (fun fid => (g.findObject? fid).any (fun o => o.printed.types.contains .plane)) then
            return false
        | _ => pure ()
      return true
  | _ => true

def isOneShotEffectCause : EventCause → Bool
  | .oneShotEffect .. => true
  | .replaced _ orig => isOneShotEffectCause orig
  | _ => false

private def findEffectCreatedRev (evs : Array GameEvent) (eid : EffectId) (i : Nat)
    (hi : i ≤ evs.size) : Option (Nat × EventCause) :=
  match i with
  | 0 => none
  | i' + 1 =>
    match evs[i']'(by omega) with
    | .rules _ (.continuousEffect (.created id _)) cause _ =>
      if id == eid then some (i', cause) else findEffectCreatedRev evs eid i' (by omega)
    | _ => findEffectCreatedRev evs eid i' (by omega)

/-- `(createdIdx, cause)` recorded on `ContinuousEffectEvent.created` for `eid` (CR 611.2b–c). -/
def effectCreatedInfo? (g : Game) (eid : EffectId) : Option (Nat × EventCause) :=
  let ix := g.stateIndex
  match ix.effectCreatedIdx? eid with
  | some i =>
    if h : i < g.events.size then
      match g.events[i] with
      | .rules _ (.continuousEffect (.created id _)) cause _ =>
        if id == eid then some (i, cause) else none
      | _ => none
    else none
  | none =>
    if ix.indexedEventsSize == g.events.size then none
    else findEffectCreatedRev g.events eid g.events.size (Nat.le_refl _)

/-- Pre-event `EventObject` snapshot recorded for `oid` on `ch`, if any (CR 113.7a). -/
@[noinline] def eventObjectPreSnapshotOf? (ch : GameChange) (oid : ObjectId) : Option EventObject :=
  match ch with
  | .rules (.permanent (.counters (.object eo) ..))
  | .rules (.permanent (.tapped eo _ _))
  | .rules (.permanent (.untapped eo))
  | .rules (.permanent (.phasedOut eo _))
  | .rules (.permanent (.phasedIn eo _))
  | .rules (.permanent (.transformed eo _))
  | .rules (.permanent (.turnedFaceUp eo _))
  | .rules (.permanent (.turnedFaceDown eo))
  | .rules (.permanent (.attached eo _ _))
  | .rules (.permanent (.unattached eo _))
  | .rules (.permanent (.designation eo _ _))
  | .rules (.permanent (.connived eo _))
  | .rules (.permanent (.explored eo _ _))
  | .rules (.permanent (.exiledWhileActivating eo _ _ _))
  | .rules (.permanent (.evolved eo _))
  | .rules (.permanent (.trained eo _))
  | .rules (.permanent (.protectorChanged eo _))
  | .rules (.combat (.becameAttacking eo _))
  | .rules (.combat (.remainedUnblocked eo))
  | .rules (.combat (.removedFromCombat eo))
  | .rules (.cast (.spellCast eo ..))
  | .rules (.cast (.abilityActivated _ eo ..))
  | .rules (.triggerQueue (.triggered eo ..))
  | .rules (.triggerQueue (.putOnStack _ eo ..))
  | .rules (.stackObject (.resolved eo ..))
  | .rules (.stackObject (.removedOnResolution eo))
  | .rules (.zone (.ceasedToExist eo)) =>
    if eo.id == some oid then some eo else none
  | .rules (.combat (.becameBlocked eo _ blkSnaps))
  | .rules (.combat (.addedBlockers eo _ _ _ blkSnaps)) =>
    if eo.id == some oid then some eo else blkSnaps.find? (·.id == some oid)
  | .rules (.zone (.moved before _ ..)) =>
    if before.id == some oid then some before else none
  | .rules (.permanent (.exploited expSnap sacSnap _)) =>
    if expSnap.id == some oid then some expSnap
    else if sacSnap.id == some oid then some sacSnap
    else none
  | .rules (.permanent (.mentored mentorSnap mentoredSnap _)) =>
    if mentorSnap.id == some oid then some mentorSnap
    else if mentoredSnap.id == some oid then some mentoredSnap
    else none
  | .rules (.combat (.attackersDeclared _ decls)) =>
    decls.findSome? (fun (eo, _) => if eo.id == some oid then some eo else none)
  | .rules (.combat (.blockersDeclared _ decls)) =>
    decls.findSome? (fun (eo, _) => if eo.id == some oid then some eo else none)
  | .rules (.damage (.dealt pkts)) =>
    (pkts.findSome? fun pkt =>
      match pkt.recipient with
      | .permanent eo | .battle eo => if eo.id == some oid then some eo else none
      | .player _ => none).orElse fun _ =>
      pkts.findSome? (fun pkt => if pkt.source.id == some oid then some pkt.source else none)
  | .rules (.damage (.prevented src rec _)) =>
    match rec with
    | .permanent eo | .battle eo =>
      if eo.id == some oid then some eo
      else if src.id == some oid then some src
      else none
    | .player _ =>
      if src.id == some oid then some src else none
  | _ => none

private def abilitySourceLiveBack (evs : Array GameEvent) (eo : EventObject)
    (oid : ObjectId) (b : Nat) (hb : b ≤ evs.size) : Option Bool :=
  match b with
  | 0 => none
  | b' + 1 =>
    match evs[b']'(by omega) |>.change with
    | .rules (.zone (.ceasedToExist x)) =>
      if x.id == some oid then some false else abilitySourceLiveBack evs eo oid b' (by omega)
    | .rules (.zone (.moved before after _ toZ ..)) =>
      if after.id == some oid then some (toZ == eo.zone)
      else if before.id == some oid then some false
      else abilitySourceLiveBack evs eo oid b' (by omega)
    | .rules (.zone (.created x _)) =>
      if x.id == some oid then some (x.zone == eo.zone)
      else abilitySourceLiveBack evs eo oid b' (by omega)
    | .engine (.materializeObject obj _ _) =>
      if obj.id == oid then some (obj.zone == eo.zone)
      else abilitySourceLiveBack evs eo oid b' (by omega)
    | .rules (.cast (.proposed obj ..)) =>
      if obj == oid then some (eo.zone == .stack)
      else abilitySourceLiveBack evs eo oid b' (by omega)
    | .rules (.triggerQueue (.putOnStack stObj src ..)) =>
      if stObj == oid && src.id != some oid then some (eo.zone == .stack)
      else abilitySourceLiveBack evs eo oid b' (by omega)
    | .rules (.cast (.abilityActivated ab src _ (.nonMana ..))) =>
      if ab == oid && src.id != some oid then some (eo.zone == .stack)
      else abilitySourceLiveBack evs eo oid b' (by omega)
    | .rules (.stackObject (.copied orig copy _)) =>
      if copy.id == some oid && copy.id != some orig then some (eo.zone == .stack)
      else abilitySourceLiveBack evs eo oid b' (by omega)
    | _ => abilitySourceLiveBack evs eo oid b' (by omega)

private def abilitySourceLiveFwd (evs : Array GameEvent) (eo : EventObject)
    (oid : ObjectId) (k : Nat) : Option Bool :=
  if hk : k < evs.size then
    match evs[k].change with
    | .rules (.zone (.ceasedToExist x)) =>
      if x.id == some oid then some (x.zone == eo.zone)
      else abilitySourceLiveFwd evs eo oid (k + 1)
    | .rules (.zone (.moved before after fromZ ..)) =>
      if before.id == some oid then some (fromZ == eo.zone)
      else if after.id == some oid then some false
      else abilitySourceLiveFwd evs eo oid (k + 1)
    | .rules (.zone (.created x _)) =>
      if x.id == some oid then some false
      else abilitySourceLiveFwd evs eo oid (k + 1)
    | .engine (.materializeObject obj _ isInitial) =>
      if obj.id == oid then some (!isInitial)
      else abilitySourceLiveFwd evs eo oid (k + 1)
    | _ => abilitySourceLiveFwd evs eo oid (k + 1)
  else none
termination_by evs.size - k

@[noinline] def abilitySourceLiveAt (g : Game) (evIdx : Nat) (eo : EventObject)
    (oid : ObjectId) : Bool :=
  if eo.id != some oid then false
  else
    match eo.zone with
    | .outside _ => false
    | _ =>
      if eo.zone == .battlefield && eo.name.isEmpty && eo.types.isEmpty &&
          eo.printed.isNone && !eo.faceDown then
        false
      else
        match abilitySourceLiveBack g.events eo oid (min evIdx g.events.size) (Nat.min_le_right _ _) with
        | some res => res
        | none =>
          match abilitySourceLiveFwd g.events eo oid (evIdx + 1) with
          | some res => res
          | none => (g.findObject? oid).any (fun cur => cur.zone == eo.zone)

def eventObjectIsLiveSubject (g : Game) (evIdx : Nat) (ch : GameChange)
    (oid : ObjectId) : Bool :=
  match ch with
  | .rules (.permanent (.designation eo .ringBearer false)) =>
    abilitySourceLiveAt g evIdx eo oid
  | .rules (.permanent _)
  | .rules (.combat _)
  | .rules (.cast (.spellCast ..)) => true
  | .rules (.stackObject (.resolved eo ..))
  | .rules (.stackObject (.removedOnResolution eo)) =>
    abilitySourceLiveAt g evIdx eo oid
  | .rules (.stackObject _) => true
  | .rules (.cast (.abilityActivated _ eo ..)) => abilitySourceLiveAt g evIdx eo oid
  | .rules (.damage (.dealt pkts)) =>
    pkts.any fun pkt =>
      match pkt.recipient with
      | .permanent eo | .battle eo => eo.id == some oid
      | .player _ => false
  | .rules (.damage (.prevented _ rec _)) =>
    match rec with
    | .permanent eo | .battle eo => eo.id == some oid
    | .player _ => false
  | _ => false

private def objectZoneBack (evs : Array GameEvent) (oid : ObjectId)
    (i : Nat) (hi : i ≤ evs.size) (seenPhased? : Option Bool) :
    Option (Option (Zone × Bool)) :=
  match i with
  | 0 =>
    match seenPhased? with
    | some ph => some (some (.battlefield, ph))
    | none => none
  | i' + 1 =>
    match (evs[i']'(by omega)).change with
    | .rules (.permanent (.phasedOut eo _)) =>
      let sp := if eo.id == some oid && seenPhased?.isNone then some true else seenPhased?
      objectZoneBack evs oid i' (by omega) sp
    | .rules (.permanent (.phasedIn eo _)) =>
      let sp := if eo.id == some oid && seenPhased?.isNone then some false else seenPhased?
      objectZoneBack evs oid i' (by omega) sp
    | .rules (.zone (.ceasedToExist eo)) =>
      if eo.id == some oid then some none
      else objectZoneBack evs oid i' (by omega) seenPhased?
    | .rules (.zone (.moved before after _ toZone ..)) =>
      if after.id == some oid then
        some (some (toZone, toZone == .battlefield && seenPhased?.getD after.phasedOut))
      else if before.id == some oid then some none
      else objectZoneBack evs oid i' (by omega) seenPhased?
    | .rules (.zone (.created eo _)) =>
      if eo.id == some oid then
        some (some (eo.zone, eo.zone == .battlefield && seenPhased?.getD eo.phasedOut))
      else objectZoneBack evs oid i' (by omega) seenPhased?
    | .engine (.materializeObject obj _ _) =>
      if obj.id == oid then
        some (some (obj.zone, obj.zone == .battlefield && seenPhased?.getD obj.status.phasedOut))
      else objectZoneBack evs oid i' (by omega) seenPhased?
    | _ => objectZoneBack evs oid i' (by omega) seenPhased?

private def objectZoneUnwind (g : Game) (oid : ObjectId) (bound i : Nat)
    (hi : i ≤ g.events.size) (cur? : Option (Zone × Bool)) : Option (Zone × Bool) :=
  if hgt : bound < i then
    let i' := i - 1
    let ch := (g.events[i']'(by omega)).change
    let cur' :=
      match ch with
      | .rules (.permanent (.phasedOut eo _)) =>
        if eo.id == some oid then some (.battlefield, false) else cur?
      | .rules (.permanent (.phasedIn eo _)) =>
        if eo.id == some oid then some (.battlefield, true) else cur?
      | .rules (.zone (.ceasedToExist eo)) =>
        if eo.id == some oid then some (eo.zone, eo.zone == .battlefield && eo.phasedOut) else cur?
      | .rules (.zone (.moved before after fromZone _ ..)) =>
        if before.id == some oid then some (fromZone, fromZone == .battlefield && before.phasedOut)
        else if after.id == some oid then none
        else cur?
      | .rules (.zone (.created eo _)) =>
        if eo.id == some oid then none else cur?
      | .engine (.materializeObject obj _ isInitial) =>
        if obj.id == oid && isInitial then none else cur?
      | _ =>
        if eventObjectIsLiveSubject g i' ch oid then
          match eventObjectPreSnapshotOf? ch oid with
          | some eo => some (eo.zone, eo.zone == .battlefield && eo.phasedOut)
          | none => cur?
        else cur?
    objectZoneUnwind g oid bound i' (by omega) cur'
  else cur?
termination_by i

@[noinline] def objectZoneAndPhasedOutAt? (g : Game) (oid : ObjectId) (evIdx : Nat) :
    Option (Zone × Bool) :=
  let bound := min evIdx g.events.size
  match objectZoneBack g.events oid bound (Nat.min_le_right _ _) none with
  | some res => res
  | none =>
    let cur? : Option (Zone × Bool) :=
      (g.findObject? oid).map fun obj => (obj.zone, obj.zone == .battlefield && obj.status.phasedOut)
    objectZoneUnwind g oid bound g.events.size (Nat.le_refl _) cur?

/-- Whether `o` was phased out on the battlefield immediately before event
`evIdx` in `g.events` (CR 611.2b–c / 702.26b,e). -/
def objectWasPhasedOutAt (g : Game) (o : GameObject) (evIdx : Nat) : Bool :=
  (g.objectZoneAndPhasedOutAt? o.id evIdx).any (fun (z, ph) => z == .battlefield && ph)

/-- CR 611.2b–c creation-time phasing lock check for a phased-in permanent `oid`:
non-`.objects` scopes from one-shot causes or timed resolving durations do not
affect an object that was phased out at `createdIdx`. -/
@[inline] def effectPhasingLockAllowsWith (g : Game) (oid : ObjectId)
    (sc : ObjectScope) (d : EffectDuration)
    (createdInfo? : Option (Nat × EventCause)) : Bool :=
  match sc with
  | .objects _ => true
  | _ =>
    match createdInfo? with
    | none => true
    | some (createdIdx, createdCause) =>
      let isLocked := d.isTimedResolvingDuration || isOneShotEffectCause createdCause
      !isLocked ||
        !(g.objectZoneAndPhasedOutAt? oid createdIdx).any (fun (z, ph) => z == .battlefield && ph)

private structure LiveL1Entry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  card : CardDef
deriving Inhabited

private structure LiveL2Entry where
  idx : Nat
  ts : Nat × Nat
  scope : ObjectScope
  ctrl : PlayerId
deriving Inhabited

@[noinline] private def evalLiveBaseCard (oid : ObjectId) (initCtrl : Option PlayerId)
    (printed : CardDef) (faceDown : Bool) (copyRaw : Array LiveL1Entry) : CardDef :=
  if faceDown then
    { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
  else if copyRaw.isEmpty then printed
  else
    let scopeMatchesL1 (cur : CardDef) (sc : ObjectScope) : Bool :=
      match sc with
      | .objects ids => ids.contains oid
      | .creaturesControlledBy p =>
        initCtrl == some p && cur.types.contains .creature
      | .creaturesWithout kw =>
        cur.types.contains .creature && kw.any (fun k => !cur.keywords.contains k)
      | .permanentsOfSubtype p s =>
        initCtrl == some p &&
          (cur.subtypes.contains s ||
            (cur.hasSimpleKeyword .changeling &&
              (cur.types.contains .creature || cur.types.contains .kindred) && !s.isNoncreature))
      | .chooseColorCommander _ => false
    let sorted :=
      if copyRaw.size < 2 then copyRaw
      else copyRaw.qsort fun a b =>
        if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
        else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
        else a.idx < b.idx
    Id.run do
      let mut rem := sorted
      let mut cur := printed
      for _ in [0:sorted.size] do
        let applicable := rem.filter (fun e => scopeMatchesL1 cur e.scope)
        if hne : 0 < applicable.size then
          let dependsOn (a b : LiveL1Entry) : Bool :=
            a.idx != b.idx &&
              scopeMatchesL1 cur a.scope != scopeMatchesL1 b.card a.scope
          let chosen :=
            (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
          cur := chosen.card
          rem := rem.filter (fun e => e.idx != chosen.idx)
        else break
      return cur

@[noinline] private def evalLiveLayer2Ctrl (oid : ObjectId) (initCtrl : Option PlayerId)
    (bc : CardDef) (raw : Array LiveL2Entry) : Option PlayerId :=
  let scopeMatchesL2 (cur : Option PlayerId) (sc : ObjectScope) : Bool :=
    match sc with
    | .objects ids => ids.contains oid
    | .creaturesControlledBy p =>
      cur == some p && bc.types.contains .creature
    | .creaturesWithout kw =>
      bc.types.contains .creature && kw.any (fun k => !bc.keywords.contains k)
    | .permanentsOfSubtype p s =>
      cur == some p &&
        (bc.subtypes.contains s ||
          (bc.hasSimpleKeyword .changeling &&
            (bc.types.contains .creature || bc.types.contains .kindred) && !s.isNoncreature))
    | .chooseColorCommander _ => false
  let sorted :=
    if raw.size < 2 then raw
    else raw.qsort fun a b =>
      if a.ts.1 != b.ts.1 then a.ts.1 < b.ts.1
      else if a.ts.2 != b.ts.2 then a.ts.2 < b.ts.2
      else a.idx < b.idx
  Id.run do
    let mut rem := sorted
    let mut cur := initCtrl
    for _ in [0:sorted.size] do
      let applicable := rem.filter (fun e => scopeMatchesL2 cur e.scope)
      if hne : 0 < applicable.size then
        let dependsOn (a b : LiveL2Entry) : Bool :=
          a.idx != b.idx &&
            scopeMatchesL2 cur a.scope != scopeMatchesL2 (some b.ctrl) a.scope
        let chosen :=
          (applicable.find? (fun a => !applicable.any (fun b => dependsOn a b))).getD (applicable[0]'hne)
        cur := some chosen.ctrl
        rem := rem.filter (fun e => e.idx != chosen.idx)
      else break
    return cur

mutual

private def evalLiveCopyCardFuel : Nat → Game → ObjectId → CardDef → Bool → Option PlayerId →
    Array ObjectId → CardDef
  | 0, _, _, printed, faceDown, _, _ =>
    if faceDown then { name := "", types := #[.creature], power := some (.fixed 2), toughness := some (.fixed 2) }
    else printed
  | fuel + 1, g, oid, printed, faceDown, initCtrl, visiting =>
    let copyRaw : Array LiveL1Entry :=
      if faceDown then #[]
      else Id.run do
        let mut raw : Array LiveL1Entry := #[]
        for pos in [0:g.activeEffects.size] do
          if hpos : pos < g.activeEffects.size then
            let (eid, eff) := g.activeEffects[pos]
            match eff with
            | .layered sc (.copy card) d' =>
              let scopeMayMatch := match sc with | .objects ids => ids.contains oid | _ => true
              if scopeMayMatch && durationActiveFuel fuel g d' visiting then
                let created? := g.effectCreatedInfo? eid
                if g.effectPhasingLockAllowsWith oid sc d' created? then
                  let ts := match created? with
                    | some (ci, _) => (1, ci)
                    | none => (0, 1000000 + pos)
                  raw := raw.push { idx := raw.size, ts := ts, scope := sc, card := card }
            | _ => pure ()
        return raw
    evalLiveBaseCard oid initCtrl printed faceDown copyRaw

private def evalLiveControllerFuel : Nat → Game → ObjectId → Array ObjectId → Option PlayerId
  | 0, g, oid, _ =>
    match g.findObject? oid with
    | none => none
    | some o =>
      if o.zone == .stack then
        o.controller.filter (fun p => !(g.players[p.idx]?).any (·.leftTheGame))
      else if !o.isOnBattlefield then none
      else
        let defP := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
        if (g.players[defP.idx]?).any (·.leftTheGame) then none else some defP
  | fuel + 1, g, oid, visiting =>
    if visiting.contains oid then none
    else
      match g.findObject? oid with
      | none => none
      | some o =>
        if o.zone == .stack then
          o.controller.filter (fun p => !(g.players[p.idx]?).any (·.leftTheGame))
        else if !o.isOnBattlefield then none
        else
          let visiting' := visiting.push oid
          let defP := (o.defaultController.orElse (fun _ => o.controller)).getD o.owner
          let initCtrl : Option PlayerId :=
            if (g.players[defP.idx]?).any (·.leftTheGame) then none else some defP
          let hasCopy : Bool :=
            g.activeEffects.any (fun (_, eff) => match eff with | .layered _ (.copy _) _ => true | _ => false)
          let (ctrlRaw, needBc) : Array LiveL2Entry × Bool := Id.run do
            let mut raw : Array LiveL2Entry := #[]
            let mut need := false
            for pos in [0:g.activeEffects.size] do
              if hpos : pos < g.activeEffects.size then
                let (eid, eff) := g.activeEffects[pos]
                match eff with
                | .layered sc (.control q) d' =>
                  let scopeMayMatch := match sc with | .objects ids => ids.contains oid | _ => true
                  if scopeMayMatch && durationActiveFuel fuel g d' visiting' then
                    let created? := g.effectCreatedInfo? eid
                    if g.effectPhasingLockAllowsWith oid sc d' created? then
                      let ts := match created? with
                        | some (ci, _) => (1, ci)
                        | none => (0, 1000000 + pos)
                      raw := raw.push { idx := raw.size, ts := ts, scope := sc, ctrl := q }
                      match sc with
                      | .objects _ => pure ()
                      | _ => need := true
                | _ => pure ()
            for att in g.objects do
              if att.isOnBattlefield && att.id != oid && att.attachedTo == some oid && !att.status.faceDown then
                let attBc : CardDef :=
                  if !hasCopy then att.printed
                  else
                    let attDefP := (att.defaultController.orElse (fun _ => att.controller)).getD att.owner
                    let attInitCtrl : Option PlayerId :=
                      if (g.players[attDefP.idx]?).any (·.leftTheGame) then none else some attDefP
                    evalLiveCopyCardFuel fuel g att.id att.printed false attInitCtrl visiting'
                for ab in attBc.staticAbilities do
                  match ab with
                  | .continuous none sc mod =>
                    if StaticAbility.isAttachedHostScope sc then
                      for m in mod.flatten do
                        match m with
                        | .gainControl ctrlExpr =>
                          let newCtrl? : Option PlayerId :=
                            match ctrlExpr with
                            | .monarch =>
                              (g.players.find? (fun pl => !pl.leftTheGame && pl.isMonarch)).map (·.id)
                            | .you =>
                              evalLiveControllerFuel fuel g att.id visiting'
                            | _ => none
                          if let some c := newCtrl? then
                            let attTs : Nat × Nat :=
                              match att.attachedEventIdx with
                              | some (hid, idx) =>
                                if hid == oid && idx < g.events.size then (1, idx)
                                else (0, 2 + att.timestamp)
                              | none => (0, 2 + att.timestamp)
                            raw := raw.push {
                              idx := raw.size
                              ts := attTs
                              scope := .objects #[oid]
                              ctrl := c
                            }
                        | _ => pure ()
                  | _ => pure ()
            return (raw, need)
          if ctrlRaw.isEmpty then initCtrl
          else
            let bc : CardDef :=
              if !needBc then { name := "" }
              else evalLiveCopyCardFuel fuel g oid o.printed o.status.faceDown initCtrl visiting'
            evalLiveLayer2Ctrl oid initCtrl bc ctrlRaw

private def durationActiveFuel : Nat → Game → EffectDuration → Array ObjectId → Bool
  | 0, g, d, _ => g.durationActiveCore d
  | fuel + 1, g, .whileControlledBy src ctrl, visiting =>
    if visiting.contains src then false
    else if (g.players[ctrl.idx]?).any (·.leftTheGame) then false
    else evalLiveControllerFuel fuel g src visiting == some ctrl
  | _, g, d, _ => g.durationActiveCore d

end

/-- Whether `d` is currently active in `g` (e.g. `.whileSourceOnBattlefield src`
requires `src` to be phased in on the battlefield per CR 611.2b / 702.26f,
whereas `.untilSourceLeaves src` stays active through phasing as long as `src`
has not left the battlefield per CR 611.2a / 702.26d). -/
def durationActive (g : Game) (d : EffectDuration) : Bool :=
  durationActiveFuel ((g.activeEffects.size + 6) * 2) g d #[]

/-- Whether an active continuous effect has exactly the payload `eff` (CR 611.2b / 702.26f). -/
def hasActiveEffect (g : Game) (eff : ContinuousEffectSpec) : Bool :=
  g.activeEffects.any (fun (_, e) => e == eff && g.durationActive e.duration)

def playersLinked (players : Array Player) (a b : PlayerId) : Bool :=
  if ha : a.idx < players.size then
    if hb : b.idx < players.size then
      a != b && (players[a.idx].teammate == some b || players[b.idx].teammate == some a)
    else false
  else false

def teamMembersExpand (players : Array Player) (u : PlayerId)
    (comp : Array PlayerId) : Array PlayerId :=
  players.foldl (fun acc pl =>
    if !acc.contains pl.id && playersLinked players u pl.id then acc.push pl.id else acc) comp

def teamMembersLoop (players : Array Player) (comp : Array PlayerId)
    (idx : Nat) : Nat → Array PlayerId
  | 0 => comp
  | fuel + 1 =>
    if hidx : idx < comp.size then
      teamMembersLoop players (teamMembersExpand players comp[idx] comp) (idx + 1) fuel
    else comp

/-- All seats on `p`'s team in seat order, including `p` (CR 102.3 / 810.2 / 810.11). -/
def teamMembers (g : Game) (p : PlayerId) : Array PlayerId :=
  let n := g.players.size
  if p.idx ≥ n then #[p]
  else if !g.players.any (·.teammate.isSome) then #[p]
  else
    let comp := teamMembersLoop g.players #[p] 0 (n + 1)
    g.players.filterMap (fun pl => if comp.contains pl.id then some pl.id else none)

/-- True when `a` and `b` are distinct Two-Headed Giant teammates (CR 102.3 / 810.2 / 810.11). -/
def areTeammates (g : Game) (a b : PlayerId) : Bool :=
  if a == b || !g.players.any (·.teammate.isSome) then false
  else (g.teamMembers a).contains b

/-- Total poison counters shared by `p`'s team (CR 810.10 / 810.10a,d). -/
def teamPoison (g : Game) (p : PlayerId) : Nat :=
  (g.teamMembers p).foldl (fun acc q =>
    if h : q.idx < g.players.size then acc + g.players[q.idx].poison else acc) 0

/-- Remove `id` from `zone`'s id list without recording an extra event. -/
def stripFromZoneList (g : Game) (id : ObjectId) (zone : Zone) : Game :=
  match zone with
  | .library p => g.modifyPlayer p (fun pl => { pl with library := pl.library.filter (· != id) })
  | .hand p => g.modifyPlayer p (fun pl => { pl with hand := pl.hand.filter (· != id) })
  | .graveyard p => g.modifyPlayer p (fun pl => { pl with graveyard := pl.graveyard.filter (· != id) })
  | .stack => { g with stack := g.stack.filter (·.objectId != id) }
  | .battlefield | .exile | .command | .ante | .outside _ => g

/-- Insert `id` into `dest`'s id list without recording an extra event. -/
def insertIntoZoneList (g : Game) (id : ObjectId) (dest : Zone)
    (libPos : Option LibraryPosition := none) : Game :=
  match dest with
  | .library p =>
    g.modifyPlayer p (fun pl =>
      let lib := pl.library.filter (· != id)
      let lib' :=
        match libPos with
        | some .bottom => #[id] ++ lib
        | some (.fromTop offset) =>
          let split := lib.size - Nat.min offset lib.size
          lib.extract 0 split ++ #[id] ++ lib.extract split lib.size
        | some .top | some .shuffledIn | none => lib.push id
      { pl with library := lib' })
  | .hand p =>
    g.modifyPlayer p (fun pl =>
      let h := pl.hand.filter (· != id)
      { pl with hand := h.push id })
  | .graveyard p =>
    g.modifyPlayer p (fun pl =>
      let gy := pl.graveyard.filter (· != id)
      { pl with graveyard := gy.push id })
  | .stack | .battlefield | .exile | .command | .ante | .outside _ => g

def adjustTokenCardDef (isTok : Bool) (p : CardDef) : CardDef :=
  if isTok && !p.isToken then
    { p with isToken := true, otherFace := p.otherFace.map ({ · with isToken := true }) }
  else p

/-- Active resolving source object id and controller, if a spell or ability is
currently resolving (CR 608 / 610.1 / 113.8). -/
def currentResolvingContext? (g : Game) : Option (Option ObjectId × Option PlayerId) :=
  match g.resolvingSpell with
  | some sid =>
    match g.findObject? sid with
    | some o => some (o.sourceId.orElse (fun _ => some o.id), o.controller)
    | none => some (some sid, g.resolvingContext.map Prod.snd)
  | none =>
    match g.resolvingAbility.bind g.findObject? with
    | some o => some (o.sourceId, o.controller)
    | none =>
      match g.resolvingContext with
      | some (src, ctrl) => some (src, some ctrl)
      | none =>
        g.topInterp?.bind fun st =>
          if st.ctx.oneShotEffectId.raw != 0 then some (st.ctx.sourceId, some st.ctx.controller)
          else none

/-- Populate a fresh `EffectId` (and fallback `source` / `controller` from the
current resolving context) on `.oneShotEffect` inside `cause` (CR 610). -/
def resolveOneShotCause (g : Game) : EventCause → EventCause × Option EffectId
  | .oneShotEffect (some actualId) src ctrl =>
    (.oneShotEffect (some actualId) src ctrl, some actualId)
  | .oneShotEffect none src ctrl =>
    let actualId : EffectId := ⟨g.nextEffectId⟩
    let (defSrc, defCtrl) :=
      match g.currentResolvingContext? with
      | some (s, c) => (s, c)
      | none => (none, none)
    let src' := src.orElse (fun _ => defSrc)
    let ctrl' := ctrl.orElse (fun _ => defCtrl)
    (.oneShotEffect (some actualId) src' ctrl', some actualId)
  | .replaced rep orig =>
    let (orig', bumpId?) := g.resolveOneShotCause orig
    (.replaced rep orig', bumpId?)
  | c => (c, none)

/-- Resolve an optional `EventCause` for a `Game` action helper:
1. An explicit `some c` wins.
2. Otherwise an active batch's cause (`g.currentBatch`) is reused so every
   sub-event in the batch shares one cause / `EffectId` (CR 608.2c / 610).
3. Otherwise if a spell or ability is actively resolving (`g.currentResolvingContext?`),
   return `.oneShotEffect none ...` (whose `EffectId` is minted when recorded).
4. Otherwise fall back to `defaultCause` without allocating an `EffectId`. -/
def resolveOptionalCause (g : Game) (cause : Option EventCause := none)
    (fallbackSrc : Option ObjectId := none)
    (fallbackCtrl : Option PlayerId := none)
    (defaultCause : EventCause := .gameRule .spellCast) : EventCause :=
  match cause with
  | some c => c
  | none =>
    match g.currentBatch with
    | some (_, some bc) => bc
    | _ =>
      match g.currentResolvingContext? with
      | some (s, c) =>
        .oneShotEffect none (fallbackSrc.orElse (fun _ => s)) (c.orElse (fun _ => fallbackCtrl))
      | none =>
        defaultCause

def over (g : Game) : Bool := g.result.isSome

def livingPlayers (g : Game) : Array Player :=
  g.players.filter (fun pl => !pl.lost && !pl.leftTheGame)

/-- True while `p` has neither lost nor left the game (CR 104 / 800.4). -/
def stillInGame (g : Game) (p : PlayerId) : Bool :=
  if h : g.HasPlayer p then
    let pl := g.playerOf p h
    !pl.lost && !pl.leftTheGame
  else false

theorem stillInGame_hasPlayer {g : Game} {p : PlayerId} (h : g.stillInGame p = true) :
    g.HasPlayer p := by
  unfold stillInGame at h
  split at h
  · assumption
  · cases h

theorem stillInGame_eq_of_hasPlayer (g : Game) (p : PlayerId) (hp : g.HasPlayer p) :
    g.stillInGame p = (!(g.playerOf p hp).lost && !(g.playerOf p hp).leftTheGame) := by
  unfold stillInGame
  simp [hp]

/-- True when living player `p` is the active player or a teammate of the active
player, i.e., it is `p`'s team's turn (CR 805.4a / 810.2). -/
def isOnActiveTeam (g : Game) (p : PlayerId) : Bool :=
  p.idx < g.players.size && g.stillInGame p &&
    (g.activePlayer == p || g.areTeammates g.activePlayer p)

/-- Legal only during the declare blockers step of the caster's (or shared team's) turn (CR 805.4a / 810.2). -/
def canCastForSneak (g : Game) (p : PlayerId) : Bool :=
  g.isOnActiveTeam p && g.step == .declareBlockers

/-- Format a list of player seats' names with English conjunctions
(`"A"`, `"A and B"`, `"A, B, and C"`). -/
def formatPlayerNames (g : Game) (pids : Array PlayerId)
    (h : ∀ p ∈ pids, g.HasPlayer p) : String :=
  let names := pids.attach.map (fun ⟨p, hp⟩ => (g.playerOf p (h p hp)).name)
  match hsz : names.size with
  | 0 => ""
  | 1 => names[0]'(by omega)
  | 2 => s!"{names[0]'(by omega)} and {names[1]'(by omega)}"
  | n + 3 =>
    let prefixNames := (names.extract 0 (n + 2)).toList
    s!"{String.intercalate ", " prefixNames}, and {names[n + 2]'(by omega)}"

/-- Format the win-the-game log message for one or more winning teammates
(CR 104.1 / 810.8a / 810.11). -/
def formatWinMessage (g : Game) (winners : Array PlayerId)
    (h : ∀ p ∈ winners, g.HasPlayer p) : String :=
  if winners.size ≤ 1 then
    s!"{g.formatPlayerNames winners h} wins the game"
  else
    s!"{g.formatPlayerNames winners h} win the game"

/-- Living opponents of `p` (CR 102.2 / 810). -/
def livingOpponents (g : Game) (p : PlayerId) : Array Player :=
  g.livingPlayers.filter (fun pl => pl.id != p && !g.areTeammates p pl.id)

def battlefield (g : Game) : Array GameObject :=
  (g.zoneObjects .battlefield).filter (!·.status.phasedOut)

/-- Zero-allocation equivalent of `g.battlefield.any pred`: checks whether any phased-in
battlefield permanent satisfies `pred` without materializing intermediate arrays. -/
@[inline] def anyBattlefield (g : Game) (pred : GameObject → Bool) : Bool :=
  let ix := g.stateIndex
  if ix.objCount == g.objects.size then
    ix.battlefieldIds.any fun id =>
      match g.findObject? id with
      | some o => o.zone.kind == .battlefield && !o.status.phasedOut && pred o
      | none => false
  else
    g.objects.any fun o => o.zone.kind == .battlefield && !o.status.phasedOut && pred o

@[simp] theorem anyBattlefield_eq_battlefield_any (g : Game) (pred : GameObject → Bool) :
    g.anyBattlefield pred = g.battlefield.any pred := by
  apply Bool.eq_iff_iff.mpr
  unfold anyBattlefield battlefield zoneObjects StateIndex.zoneIds?
  dsimp only
  split
  · rw [← Array.any_toList, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨id, hid, hcond⟩
      have hid' : id ∈ g.stateIndex.battlefieldIds := Array.mem_toList_iff.mp hid
      cases hf : g.findObject? id with
      | none => simp [hf] at hcond
      | some o =>
        simp only [hf, Bool.and_eq_true] at hcond
        refine ⟨o, Array.mem_toList_iff.mpr (Array.mem_filter.mpr ⟨?_, hcond.1.2⟩), hcond.2⟩
        exact Array.mem_filterMap.mpr ⟨id, hid', by simp [hf, hcond.1.1]⟩
    · rintro ⟨o, ho, hpred⟩
      rcases Array.mem_filter.mp (Array.mem_toList_iff.mp ho) with ⟨hzo, hpo⟩
      rcases Array.mem_filterMap.mp hzo with ⟨id, hid, hfm⟩
      cases hf : g.findObject? id with
      | none => simp [hf] at hfm
      | some o' =>
        simp only [hf] at hfm
        split at hfm
        · rename_i hzk
          simp only [Option.some.injEq] at hfm
          subst hfm
          exact ⟨id, Array.mem_toList_iff.mpr hid, by simp [hf, hzk, hpo, hpred]⟩
        · cases hfm
  · rw [← Array.any_toList, ← Array.any_toList, List.any_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨o, ho, hcond⟩
      simp only [Bool.and_eq_true] at hcond
      exact ⟨o, Array.mem_toList_iff.mpr
        (Array.mem_filter.mpr ⟨Array.mem_filter.mpr ⟨Array.mem_toList_iff.mp ho, hcond.1.1⟩, hcond.1.2⟩),
        hcond.2⟩
    · rintro ⟨o, ho, hpred⟩
      rcases Array.mem_filter.mp (Array.mem_toList_iff.mp ho) with ⟨hzo, hpo⟩
      rcases Array.mem_filter.mp hzo with ⟨hmem, hzk⟩
      exact ⟨o, Array.mem_toList_iff.mpr hmem, by simp [hzk, hpo, hpred]⟩

end Game
end Mtg.Engine
