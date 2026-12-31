import Mtg.Engine.Game.Event.Rules
import Mtg.Engine.Game.Event.InterpFrames

/-!
# Delimited Task Stack, Engine Changes & `GameEvent` Envelope (`Game.Event.Tasks`)

Acyclic `TaskFrame` / `WorkStep` / `ControlDriver` / `ContinuationFrame` types,
CR 734.1 `ReplayableEngineChange` / `CheckpointReplayEvent` projections,
`EngineChange`, `GameChange`, `GameEvent`, and core `GameEvent` accessors.
-/

namespace Mtg.Engine

/-- Mutations to the top frame of `Game.continuations`. Acyclic (independent of
`TaskFrame` / `WorkStep`), so `ReplayableEngineChange` uses it directly. -/
inductive ContinuationChange where
  | pendingDrawAfterScry (v : Option (PlayerId × Nat))
  | recentTokenIds (v : Array ObjectId)
  | pendingFreeCopies (v : Option (PlayerId × Array ObjectId × Nat × Nat))
      (spec? : Option ResolutionCastSpec := none)
  | pendingMayCastFromExile (v : Option (PlayerId × Array ObjectId × Nat))
      (spec? : Option ResolutionCastSpec := none)
  | postCastCleanup (v : Option PostCastCleanup)
  | surveilReturnMvAtMost (v : Option Nat)
  | conniveSource (v : Option ObjectId)
  | thirstDiscardsLeft (v : Nat)
  | thirstDiscardType (v : CardType)
  | pendingDiscardsLeft (v : Nat)
  | discardCountPerPlayer (v : Nat)
  | discardBatch (v : Option (BatchId × Nat))
  | stagedAttackTokenBatches (v : Array ProposedTokenBatch)
  | stashedCause (v : Option EventCause)
  | resolvingSpell (v : Option ObjectId)
  | resolvingAbility (v : Option ObjectId)
  | resolvingDivision (v : Array Nat)
  | resolvingSkippedSlots (v : Array Nat)
  | afterRandom (v : AfterRandom)
  | resolutionFinish (v : Option ResolutionFinish)
  | pendingResolvedEvent (v : Option (EventObject × PlayerId × EventCause))
  | stepEnv (v : Array (VarId × StepOutcome))
  | bindStepOutcome (v : VarId) (o : StepOutcome)
deriving Inhabited, BEq

/-- Non-scaffolding `EngineChange` subset that can survive CR 734.1
kept-stream filtering (never containing `TaskFrame` or `ContinuationFrame`,
keeping `TaskFrame`..`GameEvent` strictly acyclic). -/
inductive ReplayableEngineChange where
  | player (p : PlayerId) (c : PlayerChange)
  | addPlayer (pl : Player)
  | materializeObject (obj : GameObject) (libraryPosition : Option LibraryPosition := none)
      (isInitial : Bool := true)
  | object (id : ObjectId) (c : ObjectChange)
  | removeStackEntry (objectId : ObjectId)
  | pushStack (e : StackEntry)
  | popStack
  | stackEntry (objectId : ObjectId) (c : StackEntryChange)
  | continuation (c : ContinuationChange)
  | priority (v : PlayerId)
  | pendingBlockerAssignments (v : Array CreatureCombatAssignment)
  | startingPlayer (v : PlayerId)
  | nextEffectId (v : Nat)
  | pregameRandom (v : PregameRandom)
  | log (v : Array String)
  | logMsg (msg : String)
  | format (v : Format)
  | brawl (v : Bool)
  | consecutivePasses (v : Nat)
  | cleanupGivesPriority (v : Bool)
  | dropFirstExtraTurn
  | consumeSkippedCombatPhase
  | awaitingOpeningBegin (v : Bool)
  | mulliganToDeclare (v : Array PlayerId)
  | willMulligan (v : Array PlayerId)
  | pushWillMulligan (p : PlayerId)
  | mulliganToBottom (v : Array PlayerId)
  | blockersQueue (v : Array PlayerId)
  | queuePfeCheck (oid : ObjectId)
  | clearPfeCheck (oids : Array ObjectId)
  | logPlayFromExileExpired (oid : ObjectId) (name : String)
  | castingFromTop (v : Bool)
  | sbaChecked
  | retargetEffect (id : EffectId) (spec : ContinuousEffectSpec)
deriving Inhabited, BEq

/-- A non-scaffolding `GameEvent` kept for CR 734.1–734.2 checkpoint replay.
Defined independently of `TaskFrame` so `TaskFrame`..`GameEvent`
is strictly acyclic. -/
inductive CheckpointReplayEvent where
  | rules (turn : Nat) (e : RulesEvent) (cause : EventCause) (batch : Option BatchId := none)
  | engine (turn : Nat) (c : ReplayableEngineChange) (batch : Option BatchId := none)
deriving Inhabited, BEq

/-- Resumable state for a CR 734.1–734.2 kept-stream checkpoint replay paused
on `Pending.chooseReplacement` or `Pending.chooseLegend`. -/
structure CheckpointReplayState where
  cursor : Nat := 0
  fullKeptStream : Array (Bool × CheckpointReplayEvent) := #[]
  revMap : Array (ObjectId × ObjectId) := #[]
  liveObjMap : Array (ObjectId × ObjectId) := #[]
  effRevMap : Array (EffectId × EffectId) := #[]
  minPostCkptEffId : Nat := 0
  suppressInteractive : Bool := false
  keptOrigNextEffs : Array Nat := #[]
deriving Inhabited, BEq

/-- Explicit state machine for CR 500 / 502 / 514 turn, phase, and step transitions,
stepped uniformly by `TaskFrame.driver (.turnStep st)` on the trampoline so every
stage pauses uniformly on `g.sbaPaused` / `g.pending != .none`. -/
inductive TurnMachineState where
  /-- Begin a player's turn: run CR 500.4 turn-start expiry prefix, then `.beginTurnAfterStartExpiry`. -/
  | beginTurn
  /-- Finish deferred turn-start protection/life-lock expiry, then begin `.untap` followed by `.upkeep`. -/
  | beginTurnAfterStartExpiry
  /-- Begin step `step` (clear checkpoints/pending/passes, record `phaseBegan` if phase start). -/
  | beginStep (step : Step)
  /-- Continue into `step` after step/phase-end replacement pauses (handles combat cleanup / extra combat log). -/
  | beginStepCont (step : Step)
  /-- Record `stepBegan step`, then enter `.beginStepBody step`. -/
  | beginStepAfterPhaseBegan (step : Step)
  /-- Execute turn-based actions and priority/prompt entry for `step`. -/
  | beginStepBody (step : Step)
  /-- Untap permanents during untap step after CR 502.1 phase-in completes. -/
  | untapStepAfterPhaseIn
  /-- Record `stepEnded .untap` after untap step permanents finish untapping. -/
  | recordUntapStepEnded
  /-- Run `clearEOT` after cleanup discard-to-max-hand-size completes (CR 514.2). -/
  | cleanupAfterDiscard
  /-- Run cleanup SBA fixpoint after `clearEOT` completes (CR 514.3). -/
  | cleanupAfterClearEot
  /-- Complete cleanup after cleanup SBA fixpoint finishes: grant priority (CR 514.3a) or end cleanup/turn. -/
  | postSbaCleanup (sba : Bool)
  /-- Record `phaseEnded .ending` and start next turn once `stepEnded .cleanup` completes. -/
  | endTurnAfterCleanupStepEnded
  /-- Advance to the next living player's turn (`runBeginTurn := true` enters `.beginTurn` afterward). -/
  | startNextTurn (runBeginTurn : Bool := true)
  /-- Resume departed-player skipped-turn expiry and `turnBegan` across pauses (CR 800.4k / 800.4m). -/
  | continueStartNextTurn (nextP : PlayerId) (remainingDeparted : Array PlayerId)
      (runBeginTurn : Bool := false) (alreadyExpired : Array PlayerId := #[])
  /-- Advance from the current step after all living players pass with an empty stack (CR 500.2). -/
  | advanceStep
  /-- Record `phaseEnded` and enter the next step after `stepEnded` replacement pauses complete. -/
  | advanceAfterStepEnded
deriving Inhabited, BEq

/-- State for the idempotent CR 704.3 / 800.4a SBA + player-departure fixpoint
driver (`TaskFrame.sbaFixpoint`). -/
structure SbaFixpointState where
  /-- True if any SBA or player departure occurred in an earlier pass (CR 514.3a). -/
  didSba : Bool := false
  /-- Non-SBA pending decision saved across player departures until fixpoint completes. -/
  savedPending : Option Pending := none
  /-- Players who have departed during this fixpoint (for CR 800.4 redirection on restore). -/
  departed : Array PlayerId := #[]
  /-- Whether an aborted proposal rewind is deferred until open departure batches finish. -/
  rewindProposal : Bool := false
  /-- True when driving CR 514.3 cleanup SBAs (schedules `.postSbaCleanup didSba` at fixpoint). -/
  forCleanup : Bool := false
  /-- True when the caller (e.g. `.concedeTail`) owns restoring `savedPending` after fixpoint. -/
  deferRestore : Bool := false
deriving Inhabited, BEq

/-- State for the CR 104.3a / 800.4a / 810.8a concession tail driver (`ControlDriver.concedeTail`). -/
structure ConcedeTailState where
  remaining : Array PlayerId := #[]
  wasPregame : Bool := false
  midResolutionOrBatch : Bool := false
  wasIdlePriority : Bool := false
  savedPriority : Option PlayerId := none
  wasAssigningCombatDamage : Option Bool := none
  savedPending : Option Pending := none
  departed : Array PlayerId := #[]
  rewindProposal : Bool := false
  didSba : Bool := false
deriving Inhabited, BEq

/-- Proposal owner metadata stored on a delimited CR 734.1 `.proposalScope` frame. -/
inductive ProposalCompleteStep where
  /-- Casting a spell from priority (`grantPriority := true`) or during resolution (`grantPriority := false`). -/
  | spell (grantPriority : Bool := true)
  /-- Activating a non-mana ability (CR 602.2). -/
  | activatedAbility
  /-- Turning a face-down permanent face up (CR 116.2b / 702.37e). -/
  | turnFaceUp
  /-- Unlocking a locked Room door (CR 116.2m / 709.5). -/
  | unlockDoor (rightDoor : Bool)
  /-- Activating a mana ability (CR 605.3 / 734.1), optionally nested inside another prompt or proposal. -/
  | manaAbility (prevPending : Pending := .none)
  /-- Declaring blockers with a CR 509.1d–f blocking tax payment window (reverses cleanly to `.declareBlockers` on decline). -/
  | declareBlockers
deriving Inhabited, BEq

/-- Stage of the CR 117.3 / 603.3b / 704.3 `receivePriority` loop. -/
inductive PriorityStage where
  /-- Complete active resolutions, run SBAs, stack waiting triggers, then recheck SBAs before granting priority. -/
  | full
  /-- SBA fixpoint completed for this pass; stack waiting triggers or grant priority if idle. -/
  | afterSba
  /-- Placed one player's triggers in this CR 603.3b pass; continue stacking remaining players before rechecking SBAs. -/
  | stackingTriggers
deriving DecidableEq, Inhabited, BEq

/-- Explicit control-flow owner on `Game.tasks` (`TaskFrame.driver`).
Atomic `.work` frames never invent priority grants or mutate ambient priority;
control flow returns naturally to the enclosing `.driver` on `g.tasks`. -/
inductive ControlDriver where
  /-- CR 117.3 / 603.3b / 704.3: complete active resolutions, run SBAs & trigger stacking, then grant priority to `p`. -/
  | receivePriority (p : PlayerId) (stage : PriorityStage := .full)
  /-- CR 608.2n / 608.2p / 608.3: reopen deferred exile/free-copy casts and finish resolving stack object(s). -/
  | finishResolution
  /-- CR 500 / 502 / 514: advance the explicit turn/phase/step state machine. -/
  | turnStep (state : TurnMachineState)
  /-- CR 702.21a: complete ward resolution after `.payWard` is paid or declined. -/
  | afterWard
  /-- CR 104.3a / 800.4a / 810.8a: finish conceding player departure(s) and post-concession restoration/priority. -/
  | concedeTail (state : ConcedeTailState)
deriving Inhabited, BEq

/-- Optional post-mill hand-selection follow-up (CR 701.17c) carried across
CR 616.1 mill-count replacement pauses (`WorkStep.mill`) so the milled library
slice is captured only once `replaceMillCount` resolves to its final count. -/
structure MillFollowUp where
  types : Array CardType := #[]
  matchedPreIds : Array ObjectId := #[]
  max : Nat := 0
  mustOne : Bool := false
  allMatches : Bool := false
  maxPut : Option Nat := none
  /-- CR 729.1 inherent radiation trigger follow-up: after milling completes, count nonland cards
  milled, remove that many rad counters, and lose (or gain with Strong) that much life. -/
  isRadTrigger : Bool := false
  deriving BEq

/-- Accumulated CR 616.1a–f enters-the-battlefield replacement state carried across
pauses on interactive choices (CR 614.1c / 614.12 / 616.1) so already-applied entry
modifications remain intact even if a subsequent replacement cost removes their source
from the battlefield (e.g. Master Biomancer applied before Rescuer Sphinx bounces it). -/
structure EtbLoopState where
  cur : GameObject
  rawCounters : CounterBag := #[]
  rawWeaverBonus : Nat := 0
  devourCounts : Array (Nat × Nat) := #[]
  amplifyPicked : Array (Nat × Array ObjectId) := #[]
  curCause : Option EventCause := none
  tempCopy : Option (CardDef × CardDef) := none
  stayInOriginNoAuraHost : Bool := false
  stayInOriginInstantOrSorcery : Bool := false
  stayInOriginNotDfc : Bool := false
  riotHaste : Bool := false
  exileCopiedTarget : Option ObjectId := none
  removeAllCountersTargets : Array ObjectId := #[]
  removeAllCountersCount : Nat := 0
  exileCardsOnEnter : Array (ObjectId × Bool) := #[]
  exileCardsCount : Nat := 0
  discardCardsOnEnter : Array ObjectId := #[]
  discardKeywordPool : Array CounterKind := #[]
  discardKeywordCounters : Array CounterKind := #[]
  discardsExecuted : Bool := false
  buddyListSub? : Option CardSubtype := none
  entersKeywords : Array KeywordAbility := #[]
  entersSubtypes : Array CardSubtype := #[]
  entersTypes : Array CardType := #[]
  entersBasePt? : Option (Int × Int × KeywordAbility) := none
  entersBasePtOnly? : Option (Int × Int) := none
  playerCountersOnEnter : Array (PlayerId × CounterKind × Nat) := #[]
deriving Inhabited, BEq

/-- Atomic rules action, batch close, or loop/completion continuation stored
inside `TaskFrame.work` when an operation pauses on `Pending.chooseReplacement`
or `Pending.chooseLegend` (CR 616.1 / 704.5j). Keeps top-level control-flow
drivers out of `WorkStep` (completion steps that finish a cast, activation,
mana ability, or post-leave prompt delegate priority ownership to
`ensureControlOwner`). -/
inductive WorkStep where
  | dealDamageToPlayer (p : PlayerId) (n : Nat)
      (source : Option EventObject) (unpreventable : Bool)
      (cause : Option EventCause) (suppressLifelink : Bool := false)
      (reflectedFrom : Array (Option ObjectId × PlayerId) := #[])
  | dealDamageToPlayers (players : Array PlayerId) (n : Nat)
      (source : Option EventObject) (cause : Option EventCause)
      (startEventIdx : Option Nat := none) (suppressLifelink : Bool := false)
  | dealDamageFrom (sourceName : String) (source : Option EventObject) (targetId : ObjectId)
      (n : Nat) (deathtouch : Bool)
      (cause : Option EventCause) (suppressLifelink : Bool := false)
  | dealFightDamage (sourceId targetId : ObjectId) (cause : Option EventCause)
      (amount : Option Nat := none)
  | dealDamageToPermanent (targetId : ObjectId) (n : Nat)
      (source : Option EventObject)
      (cause : Option EventCause) (suppressLifelink : Bool := false)
  | markDamageOn (targetId : ObjectId) (n : Nat) (msg : String)
      (deathtouch : Bool) (source : Option EventObject) (combat : Bool)
      (unpreventable : Bool) (cause : Option EventCause)
      (skipReplace : Bool := false)
      (applied : Array ReplacementId := #[])
  | applyLifelinkSince (startIdx : Nat) (srcId? : Option ObjectId)
      (srcSnap? : Option EventObject) (cause : Option EventCause)
      (clampedLossEvIdx? : Option Nat := none)
  | dealAssignedCombatDamage (startIdx : Nat := 0)
  | gainLife (p : PlayerId) (n : Nat) (cause : Option EventCause)
  /-- CR 614.1a / 614.6: Create a replacement-bundled token (e.g. Kalitas, Traitor of Ghet) directly during the replacement without using the stack. -/
  | createReplacementToken (p : PlayerId) (spec : TokenSpec) (cause : EventCause)
  | mill (p : PlayerId) (n : Nat) (cause : Option EventCause)
      (followUp? : Option MillFollowUp := none)
  /-- CR 729.1 post-mill radiation step: count nonland cards among `preIds` that were milled,
  remove that many rad counters from `p`, and lose (or gain if `playerGainsLifeFromRadiation`) that much life. -/
  | finishRadMill (p : PlayerId) (preIds : Array ObjectId) (cause : Option EventCause)
  | putCounters (targetId : ObjectId) (kind : CounterKind) (n : Nat)
      (byPlayer : Option PlayerId := none) (cause : Option EventCause := none)
      (log? : Option PutCounterLog := none) (entersWith : Bool := false)
      (requireSaga : Bool := false)
  | move (id : ObjectId) (dest : Zone) (controller : Option PlayerId)
      (verb : Option ZoneVerb)
      (actor : Option PlayerId) (faceDown? : Option Bool) (tapped : Bool)
      (attacking : Bool) (attackingTarget : Option AttackTarget)
      (transformed : Bool) (returnedAsArtifact : Bool) (onlyFoodArtifact : Bool)
      (extraEntersWith : CounterBag) (libraryPosition : Option LibraryPosition)
      (fromStackTime : Nat) (applyHope : Bool)
      (preBattlefield : Option (Array GameObject) := none)
      (isCopy : Option Bool := none)
      (overridePrinted : Option CardDef := none)
      (adventurerCard : Option CardDef := none)
      (summoningSick : Bool := true)
      (attachedTo : Option ObjectId := none)
      (enterMods : Array EnterMod := #[])
      (cause : Option EventCause)
      (lkiController? : Option PlayerId := none)
      (skipUnattachIds : Array ObjectId := #[])
      (coEnteringIds : Array ObjectId := #[])
      (etbResume? : Option (EtbLoopState × Array ReplacementId) := none)
      (attachedToPlayer : Option PlayerId := none)
      (meldCards? : Option (CardDef × CardDef) := none)
      (meldLibOrder? : Option Bool := none)
  | moveSimultaneousToGraveyard (ids : Array ObjectId)
      (preBattlefield : Option (Array GameObject))
      (cause : Option EventCause)
  | destroyPermanent (targetId : ObjectId) (cause : Option EventCause)
      (preBattlefield : Option (Array GameObject) := none)
      (reason : Option String := none)
      (cantBeRegenerated : Bool := false)
  | createToken (controller : PlayerId) (card : CardDef) (tapped : Bool)
      (attacking : Bool) (attackingTarget : Option AttackTarget)
      (applyFoodBonus : Bool) (extraCounters : CounterBag)
      (recordRecent : Bool := false) (cause : Option EventCause)
      (count : Nat := 1) (attachToPlayer : Option PlayerId := none)
      (attachToHost : Option ObjectId := none) (isEmbalmed : Bool := false)
      (etbResume? : Option (EtbLoopState × Array ReplacementId) := none)
  | createTokenBatches (batches : Array ProposedTokenBatch)
      (attacking : Bool) (attackingTarget : Option AttackTarget)
      (extraCounters : CounterBag) (recordRecent : Bool)
      (cause : Option EventCause)
  | conjureCards (owner : PlayerId) (cards : Array CardDef) (destZone : Zone)
      (enteringController? : Option PlayerId := none)
      (tapped : Bool := false)
      (extraCounters : CounterBag := #[])
      (attachToHost? : Option ObjectId := none)
      (attachToPlayer? : Option PlayerId := none)
      (cause : Option EventCause := none)
      (etbResume? : Option (EtbLoopState × Array ReplacementId) := none)
  | createTreasureTokens (controller : PlayerId) (n : Nat) (tapped : Bool)
      (cause : Option EventCause)
  | createKindTokens (controller : PlayerId) (kind : TokenSpec) (n : Nat)
      (tapped : Bool) (attacking : Bool) (attackingTarget : Option AttackTarget)
      (resetRecent : Bool) (cause : Option EventCause)
      (copyEnv : StoredEvalEnv := {}) (attachToPlayer : Option PlayerId := none)
      (attachToHost : Option ObjectId := none) (isEmbalmed : Bool := false)
  | createAndMarkTokensAttacking (controller : PlayerId) (kind : TokenSpec)
      (n : Nat) (tapped holds : Bool) (sourceId : Option ObjectId)
      (cause : Option EventCause := none)
      (copyEnv : StoredEvalEnv := {})
      (extraCounters : CounterBag := #[])
      (attackTargetOptions : Array AttackTarget := #[])
  | commitEnteringAttackItems (chosen : Array (EnteringAttackItem × Option AttackTarget))
      (cause : Option EventCause) (resetRecent : Bool)
      (postEntries : Array (ObjectId × PlayerId × String × List EnterMod × EnteringAttackLog) := #[])
      (preBattlefield : Option (Array GameObject) := none)
  | finishEnteringAttackCards
      (postEntries : Array (ObjectId × PlayerId × String × List EnterMod × EnteringAttackLog))
      (cause : Option EventCause)
  | finishEnteringAttackCard (newId : Option ObjectId) (effectController : PlayerId)
      (cardName : String) (mods : List EnterMod)
      (logKind : EnteringAttackLog) (cause : Option EventCause)
  | afterLastPermanentEnters (fromId : Option ObjectId := none) (isPlayLand : Bool := false)
      (attachedToHost : Option ObjectId := none)
      (copyMods? : Option EnterMods := none)
  | addExtraCombatDamageStep
  | shuffleThen (player : PlayerId) (onDone : AfterRandom)
  | draw (p : PlayerId) (n : Nat) (cause : Option EventCause)
      (applied : Array ReplacementId := #[])
  | drawOne (p : PlayerId) (applied : Array ReplacementId) (drawStepFirst : Bool)
      (cause : Option EventCause)
  | drawSubDraws (p : PlayerId) (remaining : Nat) (applied : Array ReplacementId)
      (cause : Option EventCause)
  | runDrawReplacement (sourceId : ObjectId) (controller affectedPlayer : PlayerId)
      (repl : Instruction) (applied : Array ReplacementId := #[])
      (cause : Option EventCause := none)
  | popIsolatedContinuationFrame
  | connive (controller : PlayerId) (sourceId : Option ObjectId) (count : Nat := 1)
  | finishSbaSweep (moves : Array SbaGraveyardMove) (preBattlefield : Array GameObject)
      (stage : SbaSweepStage) (pwMoves : Array SbaGraveyardMove := #[])
      (sagaMoves : Array SbaGraveyardMove := #[])
      (tokensOutsideBf : Array ObjectId := #[])
      (copiesOutside : Array ObjectId := #[])
      (illegalAuras : Array ObjectId := #[])
      (illegalEquips : Array (ObjectId × ObjectId) := #[])
      (illegalCreatureAtts : Array (ObjectId × ObjectId) := #[])
      (illegalPlayerAtts : Array (ObjectId × PlayerId × StateBasedAction) := #[])
      (legendGroups : Array (PlayerId × String × Array ObjectId) := #[])
      (worldMoves : Array SbaGraveyardMove := #[])
  | untapPermanent (targetId : ObjectId) (duringUntapStep : Bool := false)
      (logUntap : Bool := true) (cause : Option EventCause := none)
  | untapStepPermanents (ids : Array ObjectId)
  | untapStepContinueObject (targetId : ObjectId) (applied : Array ReplacementId)
      (cause : EventCause) (restIds : Array ObjectId)
  | addLoreAfterDrawStep (sagaIds : Array ObjectId)
  | copyNontokenCreatures (controller : PlayerId) (snapshots : Array CardDef)
      (cause : Option EventCause)
  | finishManaAbilityMountainTrigger (player : PlayerId) (sourceId : ObjectId)
  | restorePending (p : Pending) (promptLog : Option String := none)
      (departed : Array PlayerId := #[]) (rewindProposal : Bool := false)
  | closeBatch (batchId : BatchId) (startIdx : Nat)
  | restorePausedBatch (batchId : BatchId) (startIdx : Nat) (wasDiscard : Bool)
      (cause : Option EventCause) (snapshot : OpenBatchSnapshot)
      (closeIfOrphaned : Bool := true) (queuedLinkedExile : Array ObjectId := #[])
  | completeActivation
  | finishBecomeActivated (caster : PlayerId) (sourceName : String)
      (sourceId : Option ObjectId) (activation : Option ActivatedAbility)
      (abilityId : Option ObjectId)
      (sourceSnapshot : Option EventObject) (sourceOriginal : Option GameObject)
  | finishBecomeCast (caster : PlayerId) (spellId : ObjectId) (grantPriority : Bool)
  | finishPostCast (caster : PlayerId) (grantPriority : Bool)
  | finishProposedSpellCosts (stage : ProposedSpellCostStage) (grantPriority : Bool)
  | finishTurnFaceUp (caster : PlayerId) (spellId : ObjectId)
  | finishUnlockDoor (caster : PlayerId) (spellId : ObjectId) (rightDoor : Bool)
  | endProposalAction (clearScope : Bool := false)
  | payCostPickItems (p : PlayerId) (abilityId sourceId : Option ObjectId) (pick : CostPick)
      (remainingIds : Array ObjectId)
      (counterKinds : Array CounterKind := #[])
  | finishActivationExtraCosts (p : PlayerId) (sourceId : ObjectId)
      (forObject : Option ObjectId) (sacrificeSource exileSource : Bool)
      (stage : ActivationExtraCostStage := .sacrificeAndExile)
      (sinceIdx : Nat := 0)
      (removeIndestructible : Bool := false)
      (removePlusOnes : Option Nat := none)
      (loyaltyDelta : Option Int := none)
      (putSelfCounter? : Option CounterKind := none)
      (tapSourceAfterUntap : Bool := false)
  | finishPostLoyaltyActivated (caster : PlayerId) (sourceName : String)
      (sourceId : Option ObjectId) (activation : Option ActivatedAbility)
      (abilityId : Option ObjectId)
      (sourceSnapshot : Option EventObject) (sourceOriginal : Option GameObject)
  | finishActivateManaAbilityPicks (p : PlayerId) (id : ObjectId) (oname : String)
      (mana : Array ManaType) (remainingPicks : Array CostPick)
      (remainingCostIds : Array ObjectId) (tap sacrificeSelf : Bool)
      (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
      (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
      (exileSelf : Bool := false) (powerUp : Bool := false) (exhaust : Bool := false)
      (riders : Array SpellRiderSpec := #[])
      (exileFromZone? : Option ZoneKind := none) (discardSelf : Bool := false)
      (exileSymIds : Array ObjectId := #[]) (extraEffect? : Option Effect := none)
      (removeIndestructible : Bool := false) (removePlusOnesCount : Nat := 0)
      (crewIds : Array ObjectId := #[]) (putSelfCounterOnSource? : Option CounterKind := none)
      (crewPower? : Option Nat := none)
      (keepUntilEot : Bool := false)
      (untap : Bool := false)
  | finishActivateManaAbilityPostSac (p : PlayerId) (id : ObjectId) (oname : String)
      (srcSnap : EventObject) (mana : Array ManaType) (tap : Bool)
      (activatedIdx : Option Nat) (restriction : Option ManaSpendRestriction)
      (damageYou : Nat) (isMountain : Bool) (prevPending : Pending)
      (powerUp : Bool := false) (exhaust : Bool := false)
      (riders : Array SpellRiderSpec := #[])
      (extraEffect? : Option Effect := none)
      (keepUntilEot : Bool := false)
      (untap : Bool := false)
  | runModalManaEffect (p : PlayerId) (sourceId : ObjectId) (effect : Effect)
  | finishBeginRecruit (p : PlayerId)
  | finishConniveDraws (controller : PlayerId)
      (extraDraws : Array (Nat × ReplacementId))
      (conniveDrawCause : Option EventCause) (stage : ConniveDrawStage := .draws)
      (count : Nat := 1)
  | amass (controller : PlayerId) (subtype : CardSubtype) (n : Nat)
      (attach : Option ObjectId := none) (cause : Option EventCause := none)
  | finishAmassOn (controller : PlayerId) (armyId : ObjectId) (subtype : CardSubtype)
      (n : Nat) (attach : Option ObjectId := none) (stage : AmassStage := .putCounters)
      (cause : Option EventCause := none)
  | finishFreshAmass (controller : PlayerId) (subtype : CardSubtype) (n : Nat)
      (attach : Option ObjectId) (cause : Option EventCause) (startEventIdx : Nat := 0)
  | finishPlaceSearched (p : PlayerId) (fromId : ObjectId) (name : String)
      (tapped : Bool) (cause : Option EventCause)
  | finishSearchAfterPlace (p : PlayerId) (fromId : Option ObjectId)
      (dest : SearchDest) (after : Option Instruction) (fromLibrary : Bool)
      (handRest : Array ObjectId := #[]) (cause : Option EventCause := none)
      (libraryOwner? : Option PlayerId := none)
  | continueEachMayPutPermanentFromHand (remaining : Array PlayerId) (cause : EventCause)
  | surveilMoveLoop (p : PlayerId) (remainingGy : Array ObjectId) (cause : Option EventCause)
  | finishSurveilPostMove (p : PlayerId) (card : GameObject) (fromId : ObjectId)
      (remainingGy : Array ObjectId) (cause : Option EventCause)
  | finishLibraryLook
  | requestOrderInto (ids : Array ObjectId) (dest : Zone) (log : String)
      (cause : Option EventCause)
  | finishProliferateEachKind (controller : PlayerId) (targetId : ObjectId)
      (remainingKinds : Array CounterKind) (hasPlusOne : Bool)
      (effCause : EventCause)
  | finishProliferateTarget (p : PlayerId) (targetId : ObjectId)
      (remainingKinds : Array CounterKind) (hasPlusOne : Bool)
      (remainingTargets : Array Target) (permIds : Array ObjectId)
      (playerIds : Array PlayerId) (chosenEmpty : Bool)
      (remainingRounds : Nat) (cause : Option EventCause)
  /-- Resume placing remaining counter kinds on player `targetPlayer` during proliferate
  after a CR 616.1 player-counter replacement choice (e.g. Melira + Vorinclex). -/
  | finishProliferatePlayerKinds (p : PlayerId) (targetPlayer : PlayerId)
      (remainingKinds : Array CounterKind)
      (remainingTargets : Array Target) (permIds : Array ObjectId)
      (playerIds : Array PlayerId) (chosenEmpty : Bool)
      (remainingRounds : Nat) (cause : Option EventCause)
      (singleTargetMode : Bool := false)
  /-- Give players counters from `entries` (`(targetPlayer, kind, count, byPlayer?)`) with full
  CR 614.1a / 616.1 replacement ordering after pausing for `Pending.chooseReplacement` (e.g.
  Bloatfly Swarm `removeCounterCounts`, Mariposa Military Base `playerCountersOnEnter`, and
  combined infect+toxic combat hits). -/
  | finishGivePlayerCounters
      (entries : Array (PlayerId × CounterKind × Nat × Option PlayerId))
      (cause : EventCause)
  /-- Resume remaining counter additions/removals inside a CR 701.56a time travel batch
  after a CR 616.1e counter-placement replacement prompt. -/
  | finishTimeTravelLoop (p : PlayerId) (remainingAdd : Array ObjectId)
      (remainingRemove : Array ObjectId) (addedIds : Array ObjectId)
      (removedIds : Array ObjectId) (chosenEmpty : Bool) (cause : Option EventCause)
  /-- Resume remaining time travel rounds for `p` after the current round's batch closes
  (CR 701.56a). -/
  | continueTimeTravel (p : PlayerId) (remaining : Nat) (cause : Option EventCause)
  | finishChooseDiscardCard (p : PlayerId) (card : GameObject)
      (remaining : Array PlayerId)
  | finishRecruitDiscard (p : PlayerId) (isLand : Bool)
  | finishBeginOnBattlefield (fromId : ObjectId) (remainingIds : Array ObjectId)
      (exileOwner? : Option PlayerId := none)
  | loseLifeAfterDraw (p : PlayerId) (life : Nat) (cause : Option EventCause)
  | continueSpellModes (controller : PlayerId) (modeEffects : Array Effect)
      (remainingTargets : Array Target)
      (castFromGraveyard kicked giftPromised : Bool) (chosenX : Option Nat := none)
      (sourceId : Option ObjectId := none)
      (skippedOptionalSlots : Array Nat := #[])
      (lastKnownPower : Option Int := none)
      (lastKnownToughness : Option Int := none)
  | empowerJace (controller : PlayerId) (n : Nat) (stage : EmpowerJaceStage := .initial)
      (targetId : Option ObjectId := none) (cause : Option EventCause := none)
  | destroyPermanentsLoop (remainingIds : Array ObjectId)
      (logMsgAfter : Option String := none)
      (preBattlefield : Option (Array GameObject) := none)
      (cause : Option EventCause := none)
      (cantBeRegenerated : Bool := false)
  | sacrificePermanentsLoop (remaining : Array (PlayerId × ObjectId))
      (preBattlefield : Option (Array GameObject) := none)
      (cause : Option EventCause := none)
      (createBeastFor : Option PlayerId := none)
      (passiveLog : Bool := false)
  | enterBattlefieldBatch (controller : PlayerId) (remainingIds : Array ObjectId)
      (entered : Array (ObjectId × String) := #[])
      (useCardOwner : Bool := false) (haste : Bool := false)
      (tapped : Bool := false) (onlyFoodArtifact : Bool := false)
      (entryLog : PutBattlefieldEntryLog := .none)
      (extraEntersWith : CounterBag := #[])
      (cause : Option EventCause := none)
      (preBattlefield : Option (Array GameObject) := none)
      (pauseOnAnyPending : Bool := false)
  | moveBatch (ids : Array ObjectId) (kind : MoveBatchKind)
      (cause : Option EventCause := none)
      (pendingLog : Option (ObjectId × PlayerId × String) := none)
  | putShadowCounter (targetId : ObjectId)
  | finishShadowCounter (targetId : ObjectId) (before : Nat)
  | finishEvolve (targetId : ObjectId) (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause)
  | finishTrain (targetId : ObjectId) (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause)
  | finishMentor (mentorId? : Option ObjectId) (mentorSnap? : Option EventObject)
      (targetId : ObjectId) (fallbackCtrl : PlayerId) (cause : EventCause)
  | finishMonstrosity (targetId : ObjectId) (remainingIds : Array ObjectId) (n : Nat)
      (monstrosityX? : Option Nat) (controller : PlayerId) (cause : EventCause)
  | finishLinkedExileMove (remainingIds : Array ObjectId)
      (preBattlefield : Option (Array GameObject) := none)
      (pendingLog : Option (ObjectId × Zone) := none)
      (enteredFromIds : Array ObjectId := #[])
      (cause : Option EventCause := none)
  | untapPermanentsLoop (remainingIds : Array ObjectId)
      (cause : Option EventCause := none)
      (logged : Bool := false) (sourceId : Option ObjectId := none)
  | millCardsLoop (p : PlayerId) (remainingIds : Array ObjectId)
      (emptyTail : Bool := false) (cause : Option EventCause := none)
      (logCard : Option String := none) (freshCount : Option Nat := none)
  | flickerLoop (remainingIds : Array ObjectId)
      (exiledPreIds : Array ObjectId := #[])
      (enteredFromIds : Array ObjectId := #[])
      (logText : String := "is exiled, then returned to the battlefield")
      (stage : FlickerStage := .exileBatch) (tapped : Bool := false) (onlyLandTapped : Bool := false)
      (clearExileFields : Bool := false) (cause : Option EventCause := none)
      (preBattlefield : Option (Array GameObject) := none)
  | finishMillChooseForHand (p : PlayerId) (preIds : Array ObjectId)
      (types : Array CardType) (matchedPreIds : Array ObjectId)
      (max : Nat) (mustOne : Bool) (allMatches : Bool := false)
      (maxPut : Option Nat := none) (cause : Option EventCause := none)
  | finishPostStep (step : PostStep)
  | setLife (p : PlayerId) (life : Int) (msg : String) (cause : Option EventCause)
  | logMessage (msg : String)
  | counterStackSpell (spellId : ObjectId) (exilePermanent grantFreeCast : Bool)
      (ctrl : Option PlayerId) (cause : Option EventCause)
      (postMove : Bool := false) (name : String := "")
      (toHandInstead : Bool := false) (exileInstead : Bool := false)
  | returnStackSpell (spellId : ObjectId) (owner : PlayerId) (name : String)
      (postMove : Bool := false)
  | endControlExileLoop (remaining : Array (ObjectId × String × Option PlayerId))
      (cause : Option EventCause := none)
      (pendingLog : Option (ObjectId × String) := none)
      (extraSkipIds : Array ObjectId := #[])
  | runPostCastCleanup (cleanup : PostCastCleanup)
  | continueCheckpointReplay (state : CheckpointReplayState)
  | phaseOutPermanentsLoop (remainingIds : Array ObjectId)
      (cause : Option EventCause := none)
      (preSnaps : Array (ObjectId × EventObject) := #[])
      (preCtrls : Option (Array PreControlEntry) := none)
      (reconcile : Bool := true)
      (preStateSnap : Option OpenBatchSnapshot := none)
  | phaseInControlled (p : PlayerId) (includeTeammates : Bool := false)
  | phaseInControlledLoop (remainingIds : Array ObjectId)
      (cause : Option EventCause := none)
      (preCtrls : Option (Array PreControlEntry) := none)
      (reconcile : Bool := true)
      (allowDirectSingle : Bool := false)
      (preStateSnap : Option OpenBatchSnapshot := none)
  | untapStepPhasing (p : PlayerId) (includeTeammates : Bool := false)
  | untapStepPhasingLoop (phaseOutIds phaseInIds : Array ObjectId)
      (cause : Option EventCause := none)
      (preSnaps : Array (ObjectId × EventObject) := #[])
      (preCtrls : Option (Array PreControlEntry) := none)
      (reconcile : Bool := true)
      (preStateSnap : Option OpenBatchSnapshot := none)
  | returnExiledOnOpponentMonarchLoop (remaining : Array (EffectId × ObjectId))
      (cause : Option EventCause := none)
      (pendingReturn : Option (ObjectId × String) := none)
  /-- CR 614.1c / 701.9c (Indominus Rex, Alpha): finish resolving chosen as-enters discards
  (including across Library of Leng / Madness replacement pauses) before finalizing
  entering counters and resuming `resumeStep`. -/
  | finishAsEntersDiscards (discP : PlayerId)
      (pendingCard : Option (ObjectId × Nat × PlayerId × String))
      (remainingCards : Array ObjectId)
      (keywordPool : Array CounterKind)
      (gainedKeywords : Array CounterKind)
      (cause : EventCause)
      (resumeStep : WorkStep)
  /-- CR 702.65a–b / CR 701.12a: Complete the outgoing half of an Aura swap after an incoming
  CR 616.1 ETB replacement pause finishes, returning `srcId` to `ctrl`'s hand and delivering
  `{ succeeded := true }` only if `handCardId` actually entered the battlefield. -/
  | finishAuraSwap (ctrl : PlayerId) (srcId handCardId : ObjectId)
      (srcName handName : String) (cause : EventCause)
  /-- CR 702.65a: Complete logging and interpreter `StepOutcome` delivery after a paused
  outgoing Aura swap leave-battlefield replacement finishes. -/
  | finishAuraSwapOutgoing (ctrl : PlayerId) (srcName handName : String)
  /-- CR 727.1 (`Karn Liberated`): Begin opening shuffles, opening hands, and mulligans for a restarted game. -/
  | beginRestartedGame
  /-- CR 727.1 (`Karn Liberated`): Finish putting remaining cards kept in exile onto the battlefield
  simultaneously after the restarted game's pregame procedure and before Turn 1 begins. -/
  | continuePostRestartEnter (entries : Array (ObjectId × PlayerId))
      (entered : Array (ObjectId × PlayerId) := #[])
      (preBattlefield : Option (Array GameObject) := none)
deriving Inhabited, BEq

/-- Replace the saved `etbResume?` state on a paused entering `WorkStep`. -/
def WorkStep.withEtbResume (etbResume? : Option (EtbLoopState × Array ReplacementId)) : WorkStep → WorkStep
  | .move id dest ctrl verb actor fd tapped atk atkTgt tr retArt onlyFood extra libPos fst hop preBf isC ov adv ss att em c lki sk co _ atp mc =>
    .move id dest ctrl verb actor fd tapped atk atkTgt tr retArt onlyFood extra libPos fst hop preBf isC ov adv ss att em c lki sk co etbResume? atp mc
  | .createToken ctrl card tapped atk atkTgt afb extra rec c cnt atp ath emb _ =>
    .createToken ctrl card tapped atk atkTgt afb extra rec c cnt atp ath emb etbResume?
  | .conjureCards owner cards dz ec tapped extra ath atp c _ =>
    .conjureCards owner cards dz ec tapped extra ath atp c etbResume?
  | other => other

/-- Extract the saved `etbResume?` state from a paused entering `WorkStep`. -/
def WorkStep.etbResume? : WorkStep → Option (EtbLoopState × Array ReplacementId)
  | .move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r _ _ => r
  | .createToken _ _ _ _ _ _ _ _ _ _ _ _ _ r => r
  | .conjureCards _ _ _ _ _ _ _ _ _ r => r
  | _ => none

/-- One frame on the unified LIFO `Game.tasks` stack stepped by
`Trampoline.runUntilIdleOrPrompt`. Strictly separates atomic work, suspended
`Instruction` interpreter execution, delimited CR 734.1 proposal scopes,
idempotent SBA/leave fixpoints, and explicit control-flow drivers. -/
inductive TaskFrame where
  /-- Atomic rules action, batch close, or loop; never grants priority. -/
  | work (step : WorkStep)
  /-- Suspended unified `Instruction` interpreter state. -/
  | interp (state : InterpState)
  /-- Delimited CR 734.1 unwind boundary keyed by pre-proposal `eventsSize`
  (paired with `Game.proposalCheckpoints` without embedding `CoreGameState`
  in `Game.events`). -/
  | proposalScope (eventsSize : Nat) (caster : PlayerId) (onComplete : ProposalCompleteStep)
  /-- Idempotent CR 704.3 / 800.4a SBA + player-departure fixpoint driver. -/
  | sbaFixpoint (state : SbaFixpointState)
  /-- Explicit top-level control-flow owner (priority, resolution, turns, ward, concede). -/
  | driver (owner : ControlDriver)
deriving Inhabited, BEq

/-- One frame of mid-resolution continuation state (CR 608.2). Grouping the
active resolution registers plus `resolvingContext`, `resolvingSpell`,
`resolvingAbility`, `resolvingDivision`, `afterRandom`, `resolutionFinish`,
and `stepEnv` into a frame on `Game.continuations` prevents nested resolution
choices (reflexive triggers, cast-during-resolution) from clobbering outer frames. -/
structure ContinuationFrame where
  /-- Draw these cards after the current scry finishes (e.g. Hithlain Knots). -/
  pendingDrawAfterScry : Option (PlayerId × Nat) := none
  /-- Tokens created by the most recent `createKindTokens` call, so a following
  step can haste them or exclude them from a counter/pump effect. -/
  recentTokenIds : Array ObjectId := #[]
  /-- Copies a player may still cast without paying their mana costs as an
  ability resolves, with the mana value left (Uldaros Theorix). -/
  pendingFreeCopies : Option (PlayerId × Array ObjectId × Nat × Nat) := none
  /-- Full `ResolutionCastSpec` preserved alongside `pendingFreeCopies` so multi-copy
  reopening honors `allowedFaces`, payment modifiers, and replacement/haste flags
  (CR 608.2g / 707.12). -/
  pendingFreeCopiesSpec : Option ResolutionCastSpec := none
  /-- Spells exiled by a resolving ability that may still be cast without
  paying their mana costs, and how many casts remain (Doom Reigns Supreme). -/
  pendingMayCastFromExile : Option (PlayerId × Array ObjectId × Nat) := none
  /-- Full `ResolutionCastSpec` preserved alongside `pendingMayCastFromExile` so multi-cast
  reopening honors free/paid mode, `landsAllowed`, `filter`, `maxManaValue?`, payment
  modifiers, and `ceaseCopiesOnFinish` (CR 608.2g / 707.12). -/
  pendingMayCastSpec : Option ResolutionCastSpec := none
  /-- Deferred post-cast cleanup (Cascade / Gríma / Cosmic Cube library bottoming
  or CR 704.5e copy cease-to-exist) run when the proposed cast completes or reverses. -/
  postCastCleanup : Option PostCastCleanup := none
  /-- After the pending surveil, a card with mana value at most this put into the graveyard goes to hand. -/
  surveilReturnMvAtMost : Option Nat := none
  /-- Source of the current connive action, if any (MSH / CR 701.50). -/
  conniveSource : Option ObjectId := none
  /-- Remaining discards for Thirst for Knowledge (MSH 344). -/
  thirstDiscardsLeft : Nat := 0
  /-- Discarding a card of this type finishes `thirstDiscardsLeft` early. -/
  thirstDiscardType : CardType := .artifact
  /-- Remaining discards for a required multi-card discard. -/
  pendingDiscardsLeft : Nat := 0
  /-- Per-player discard count for a multi-player `beginDiscardCards` instruction. -/
  discardCountPerPlayer : Nat := 0
  /-- Shared `(batchId, startEventIdx)` kept open across non-Thirst multi-card /
  multi-player `beginDiscardCards` prompts (CR 603.2c / 701.9b). -/
  discardBatch : Option (BatchId × Nat) := none
  /-- Pre-replaced single-token `ProposedTokenBatch`es staged across entering-attacking
  target choices (`createAndMarkTokensAttacking` -> `commitEnteringAttackItems`). -/
  stagedAttackTokenBatches : Array ProposedTokenBatch := #[]
  /-- Active resolving source object id and controller across pending resolution
  choices and delayed triggered abilities (CR 608 / 610.1). -/
  resolvingContext : Option (Option ObjectId × PlayerId) := none
  /-- Active one-shot `EventCause` carried across a multi-step resolution choice
  before the chosen cards move (CR 608.2c). -/
  stashedCause : Option EventCause := none
  /-- The spell whose effect is currently resolving (CR 608.2). -/
  resolvingSpell : Option ObjectId := none
  /-- The activated or triggered ability currently resolving (CR 608.2). -/
  resolvingAbility : Option ObjectId := none
  /-- Modes announced when the resolving stack ability was put onto the stack (CR 603.3c / 700.2). -/
  resolvingModes : Option (Array Nat) := none
  /-- Damage assigned to each target of the resolving divided-damage ability (CR 601.2d). -/
  resolvingDivision : Array Nat := #[]
  /-- Optional target-slot indices skipped when announcing the resolving spell or ability (CR 601.2c / 608.2b). -/
  resolvingSkippedSlots : Array Nat := #[]
  /-- Resolution-scoped continuation after a `--norandom` result is applied. -/
  afterRandom : AfterRandom := .none
  /-- Deferred CR 608.2n / 608.2p / 608.3 completion step for the resolving stack object. -/
  resolutionFinish : Option ResolutionFinish := none
  /-- Deferred `StackObjectEvent.resolved` payload waiting on an ETB replacement
  or as-enters choice opened during `resolutionFinish`. -/
  pendingResolvedEvent : Option (EventObject × PlayerId × EventCause) := none
  /-- Lexical `stepEnv` bindings from bound `Instruction.bind` steps and interactive choices (CR 608.2c / 614.6). -/
  stepEnv : Array (VarId × StepOutcome) := #[]
  /-- LKI snapshots captured when a trigger fired (e.g. losing player's battlefield permanents). -/
  triggerLkiObjects : Array (ObjectId × EventObject) := #[]
  /-- True for a dedicated lexical-scope frame pushed around a nested draw replacement
  (`WorkStep.runDrawReplacement`), preventing its `stepEnv` and scratch fields from clobbering
  an enclosing resolving spell or ability's `ContinuationFrame`. -/
  isolatedStepEnv : Bool := false
deriving Inhabited, BEq

/-- Identifies a spell cast, ability activation, or special action whose
CR 601.2 / 602.2 / 116.2 proposal was reversed under CR 734.1. -/
inductive ReversedProposalKey where
  | spell (cardId : ObjectId) (asAdventure : Bool := false) (asOmen : Bool := false)
  | activatedAbility (sourceId : ObjectId) (abilityIdx : Option Nat := none)
  | turnFaceUp (sourceId : ObjectId)
  | unlockDoor (sourceId : ObjectId) (rightDoor : Bool)
deriving DecidableEq, Inhabited, BEq

/-- Internal engine state mutations that are not rules-level occurrences. -/
inductive EngineChange where
  /-- Update a player's pregame/format state. -/
  | player (p : PlayerId) (c : PlayerChange)
  | addPlayer (pl : Player)
  /-- Materialize a non-token `GameObject` directly into `g.objects` and its zone
  (pregame deck/sideboard cards, CR 114 command-zone emblems/effect objects,
  CR 602.2a proposed stack abilities, and test fixtures). `isInitial` is `true`
  when `obj.id` did not previously exist in `g.objects` and `false` for in-place
  updates. -/
  | materializeObject (obj : GameObject) (libraryPosition : Option LibraryPosition := none)
      (isInitial : Bool := true)
  /-- Update an object's non-rules engine metadata. -/
  | object (id : ObjectId) (c : ObjectChange)
  /-- Update the stack. -/
  | removeStackEntry (objectId : ObjectId)
  | pushStack (e : StackEntry)
  | popStack
  | stackEntry (objectId : ObjectId) (c : StackEntryChange)
  /-- Update or delimit the proposed spell or ability (CR 601.2 / 602.2 / 734.1). -/
  | proposedSpell (v : Option ProposedSpell)
  | proposal (c : ProposalChange)
  | proposalChanges (cs : Array ProposalChange)
  | pushProposalScope (caster : PlayerId) (onComplete : ProposalCompleteStep)
  | clearProposalScope
  | beginProposalAction (kind : ProposalActionKind)
  | endProposalAction
  /-- Update the unified LIFO `Game.tasks` stack. -/
  | pushTask (frame : TaskFrame)
  | popTask
  | insertTask (idx : Nat) (frame : TaskFrame)
  | setTasks (frames : Array TaskFrame)
  /-- Journal or clear an open rules-event batch paused on a player choice (CR 616.1).
  Production pauses store only `startIdx?` (reconstructed on replay without
  embedding board snapshots in `Game.events`); `snapshot?` is `some` only for
  explicit custom snapshots. -/
  | pauseBatch (batchId : BatchId) (cause : Option EventCause)
      (startIdx? : Option Nat := none) (snapshot? : Option OpenBatchSnapshot := none)
  | setPausedBatchCause (cause : Option EventCause)
  | clearPausedBatch
  /-- Update the continuation frame stack. -/
  | pushContinuationFrame (frame : ContinuationFrame)
  | popContinuationFrame
  | continuation (c : ContinuationChange)
  /-- Update game fields. -/
  | priority (v : PlayerId)
  | pendingBlockerAssignments (v : Array CreatureCombatAssignment)
  | startingPlayer (v : PlayerId)
  | pending (v : Pending)
  | nextEffectId (v : Nat)
  | pregameRandom (v : PregameRandom)
  | log (v : Array String)
  | logMsg (msg : String)
  | format (v : Format)
  | brawl (v : Bool)
  | consecutivePasses (v : Nat)
  | cleanupGivesPriority (v : Bool)
  | dropFirstExtraTurn
  | consumeSkippedCombatPhase
  | awaitingOpeningBegin (v : Bool)
  | mulliganToDeclare (v : Array PlayerId)
  | willMulligan (v : Array PlayerId)
  | pushWillMulligan (p : PlayerId)
  | mulliganToBottom (v : Array PlayerId)
  | blockersQueue (v : Array PlayerId)
  | waitingTriggers (v : Array WaitingTrigger)
  | enqueueWaitingTriggers (wts : Array WaitingTrigger)
  | queueLinkedExile (ids : Array ObjectId)
  | clearQueuedLinkedExile
  | queuePfeCheck (oid : ObjectId)
  | clearPfeCheck (oids : Array ObjectId)
  | logPlayFromExileExpired (oid : ObjectId) (name : String)
  | replacementOrder (ids : Array ReplacementId)
  | castingFromTop (v : Bool)
  | sbaChecked
  /-- Marker recorded immediately after a CR 734.1 proposal reversal so
  callers (such as `Agent.choose`) can avoid retrying the same reversed
  cast/activation in the same priority window without altering `CoreGameState`. -/
  | proposalReversed (caster : PlayerId) (key : ReversedProposalKey)
  /-- Retarget an active continuous effect in place (preserving its `EffectId` and CR 613.7b creation timestamp, e.g. CR 400.7a stack-to-battlefield transfer). -/
  | retargetEffect (id : EffectId) (spec : ContinuousEffectSpec)
  /-- CR 727.1 (`Karn Liberated`): Restart the game with `startingPlayer`, leaving `keepExiled`
  in exile to enter the battlefield after the pregame procedure under their paired controllers. -/
  | restartGame (startingPlayer : PlayerId) (keepExiled : Array (ObjectId × PlayerId))
  /-- Clear `CoreGameState.postRestartEnter` once post-restart battlefield entry begins. -/
  | clearPostRestartEnter
deriving Inhabited, BEq

/-- One change to the game, without the turn number. -/
inductive GameChange where
  | rules (e : RulesEvent)
  | engine (c : EngineChange)
deriving Inhabited, BEq

/-- A game state change on a given turn (CR 500). `Game.events` records each
one that happens. Every `RulesEvent` carries an explicit `EventCause`;
internal `EngineChange` mutations are cause-free. -/
inductive GameEvent where
  | rules (turn : Nat) (e : RulesEvent) (cause : EventCause) (batch : Option BatchId := none)
  | engine (turn : Nat) (c : EngineChange) (batch : Option BatchId := none)
deriving Inhabited, BEq

def EngineChange.toReplayable? : EngineChange → Option ReplayableEngineChange
  | .player p c => some (.player p c)
  | .addPlayer pl => some (.addPlayer pl)
  | .materializeObject obj libPos isInitial => some (.materializeObject obj libPos isInitial)
  | .object id c => some (.object id c)
  | .removeStackEntry oid => some (.removeStackEntry oid)
  | .pushStack e => some (.pushStack e)
  | .popStack => some .popStack
  | .stackEntry oid c => some (.stackEntry oid c)
  | .continuation c => some (.continuation c)
  | .priority v => some (.priority v)
  | .pendingBlockerAssignments v => some (.pendingBlockerAssignments v)
  | .startingPlayer v => some (.startingPlayer v)
  | .nextEffectId v => some (.nextEffectId v)
  | .pregameRandom v => some (.pregameRandom v)
  | .log v => some (.log v)
  | .logMsg msg => some (.logMsg msg)
  | .format v => some (.format v)
  | .brawl v => some (.brawl v)
  | .consecutivePasses v => some (.consecutivePasses v)
  | .cleanupGivesPriority v => some (.cleanupGivesPriority v)
  | .dropFirstExtraTurn => some .dropFirstExtraTurn
  | .consumeSkippedCombatPhase => some .consumeSkippedCombatPhase
  | .awaitingOpeningBegin v => some (.awaitingOpeningBegin v)
  | .mulliganToDeclare v => some (.mulliganToDeclare v)
  | .willMulligan v => some (.willMulligan v)
  | .pushWillMulligan p => some (.pushWillMulligan p)
  | .mulliganToBottom v => some (.mulliganToBottom v)
  | .blockersQueue v => some (.blockersQueue v)
  | .queuePfeCheck oid => some (.queuePfeCheck oid)
  | .clearPfeCheck oids => some (.clearPfeCheck oids)
  | .logPlayFromExileExpired oid name => some (.logPlayFromExileExpired oid name)
  | .castingFromTop v => some (.castingFromTop v)
  | .sbaChecked => some .sbaChecked
  | .retargetEffect id spec => some (.retargetEffect id spec)
  | .proposedSpell _ | .proposal _ | .proposalChanges _
  | .pushProposalScope .. | .clearProposalScope
  | .beginProposalAction _ | .endProposalAction
  | .pushTask _ | .popTask | .insertTask .. | .setTasks _
  | .pauseBatch .. | .setPausedBatchCause _ | .clearPausedBatch
  | .pushContinuationFrame _ | .popContinuationFrame
  | .pending _ | .waitingTriggers _ | .enqueueWaitingTriggers _
  | .queueLinkedExile _ | .clearQueuedLinkedExile | .replacementOrder _
  | .proposalReversed .. | .restartGame .. | .clearPostRestartEnter => none

def ReplayableEngineChange.toEngineChange : ReplayableEngineChange → EngineChange
  | .player p c => .player p c
  | .addPlayer pl => .addPlayer pl
  | .materializeObject obj libPos isInitial => .materializeObject obj libPos isInitial
  | .object id c => .object id c
  | .removeStackEntry oid => .removeStackEntry oid
  | .pushStack e => .pushStack e
  | .popStack => .popStack
  | .stackEntry oid c => .stackEntry oid c
  | .continuation c => .continuation c
  | .priority v => .priority v
  | .pendingBlockerAssignments v => .pendingBlockerAssignments v
  | .startingPlayer v => .startingPlayer v
  | .nextEffectId v => .nextEffectId v
  | .pregameRandom v => .pregameRandom v
  | .log v => .log v
  | .logMsg msg => .logMsg msg
  | .format v => .format v
  | .brawl v => .brawl v
  | .consecutivePasses v => .consecutivePasses v
  | .cleanupGivesPriority v => .cleanupGivesPriority v
  | .dropFirstExtraTurn => .dropFirstExtraTurn
  | .consumeSkippedCombatPhase => .consumeSkippedCombatPhase
  | .awaitingOpeningBegin v => .awaitingOpeningBegin v
  | .mulliganToDeclare v => .mulliganToDeclare v
  | .willMulligan v => .willMulligan v
  | .pushWillMulligan p => .pushWillMulligan p
  | .mulliganToBottom v => .mulliganToBottom v
  | .blockersQueue v => .blockersQueue v
  | .queuePfeCheck oid => .queuePfeCheck oid
  | .clearPfeCheck oids => .clearPfeCheck oids
  | .logPlayFromExileExpired oid name => .logPlayFromExileExpired oid name
  | .castingFromTop v => .castingFromTop v
  | .sbaChecked => .sbaChecked
  | .retargetEffect id spec => .retargetEffect id spec

/-- Filter and project a `GameEvent` into a CR 734.1 `CheckpointReplayEvent`,
dropping proposal/trigger/batch/continuation scaffolding (`none`). -/
def GameEvent.toCheckpointReplayEvent? : GameEvent → Option CheckpointReplayEvent
  | .rules _ (.triggerQueue (.triggered ..)) _ _
  | .rules _ (.delayedTrigger (.consumed ..)) _ _ => none
  | .rules t r cause batch => some (.rules t r cause batch)
  | .engine t c batch => c.toReplayable?.map (fun rc => .engine t rc batch)

/-- Re-embed a CR 734.1 `CheckpointReplayEvent` as a `GameEvent`. -/
def CheckpointReplayEvent.toGameEvent : CheckpointReplayEvent → GameEvent
  | .rules t r cause batch => .rules t r cause batch
  | .engine t c batch => .engine t c.toEngineChange batch

/-- Whether `f` is any top-level control-flow driver frame. -/
@[inline] def TaskFrame.isDriver : TaskFrame → Bool
  | .driver _ => true
  | _ => false

/-- Whether `f` owns post-work control flow (priority grant, turn progression,
ward completion, or concession tail). Deliberately excludes `.driver .finishResolution`,
so a bare `resolveTop` test fixture without an enclosing priority driver does not
invent a priority grant unless a prompt is answered through a player decision. -/
@[inline] def TaskFrame.isControlOwner : TaskFrame → Bool
  | .driver (.receivePriority ..)
  | .driver (.turnStep _)
  | .driver .afterWard
  | .driver (.concedeTail _) => true
  | _ => false

/-- Whether `f` is a delimited CR 734.1 proposal scope boundary. -/
@[inline] def TaskFrame.isProposalScope : TaskFrame → Bool
  | .proposalScope .. => true
  | _ => false

/-- Pre-proposal `eventsSize` checkpoint key if `f` is a `.proposalScope`. -/
@[inline] def TaskFrame.proposalScopeEventsSize? : TaskFrame → Option Nat
  | .proposalScope evSz _ _ => some evSz
  | _ => none

/-- Whether `f` is an interactive-suppressed CR 734.1 checkpoint replay frame. -/
@[inline] def TaskFrame.hasSuppressedCheckpointReplay : TaskFrame → Bool
  | .work (.continueCheckpointReplay st) => st.suppressInteractive
  | _ => false

/-- Record that `p` left the game on any `.restorePending`, `.sbaFixpoint`, or
`.concedeTail` frame so prompt restoration re-runs `redirectPendingAfterLeave`
once pauses complete (CR 616.1 / 800.4). -/
def TaskFrame.appendDeparted (p : PlayerId) : TaskFrame → TaskFrame
  | .work (.restorePending pend promptLog dep rw) =>
    .work (.restorePending pend promptLog (if dep.contains p then dep else dep.push p) rw)
  | .sbaFixpoint st =>
    .sbaFixpoint { st with departed := if st.departed.contains p then st.departed else st.departed.push p }
  | .driver (.concedeTail st) =>
    .driver (.concedeTail { st with
      departed := if st.departed.contains p then st.departed else st.departed.push p })
  | other => other

def TaskFrame.appendDepartedMany (dep : Array PlayerId) (f : TaskFrame) : TaskFrame :=
  dep.foldl (fun acc p => acc.appendDeparted p) f

namespace EngineChange
@[inline] def pendingDrawAfterScry (v : Option (PlayerId × Nat)) : EngineChange := .continuation (.pendingDrawAfterScry v)
@[inline] def recentTokenIds (v : Array ObjectId) : EngineChange := .continuation (.recentTokenIds v)
@[inline] def pendingFreeCopies (v : Option (PlayerId × Array ObjectId × Nat × Nat))
    (spec? : Option ResolutionCastSpec := none) : EngineChange :=
  .continuation (.pendingFreeCopies v spec?)
@[inline] def pendingMayCastFromExile (v : Option (PlayerId × Array ObjectId × Nat))
    (spec? : Option ResolutionCastSpec := none) : EngineChange :=
  .continuation (.pendingMayCastFromExile v spec?)
@[inline] def postCastCleanup (v : Option PostCastCleanup) : EngineChange := .continuation (.postCastCleanup v)
@[inline] def surveilReturnMvAtMost (v : Option Nat) : EngineChange := .continuation (.surveilReturnMvAtMost v)
@[inline] def conniveSource (v : Option ObjectId) : EngineChange := .continuation (.conniveSource v)
@[inline] def thirstDiscardsLeft (v : Nat) : EngineChange := .continuation (.thirstDiscardsLeft v)
@[inline] def thirstDiscardType (v : CardType) : EngineChange := .continuation (.thirstDiscardType v)
@[inline] def pendingDiscardsLeft (v : Nat) : EngineChange := .continuation (.pendingDiscardsLeft v)
@[inline] def discardCountPerPlayer (v : Nat) : EngineChange := .continuation (.discardCountPerPlayer v)
@[inline] def discardBatch (v : Option (BatchId × Nat)) : EngineChange := .continuation (.discardBatch v)
@[inline] def stagedAttackTokenBatches (v : Array ProposedTokenBatch) : EngineChange := .continuation (.stagedAttackTokenBatches v)
@[inline] def stashedCause (v : Option EventCause) : EngineChange := .continuation (.stashedCause v)
@[inline] def resolvingSpell (v : Option ObjectId) : EngineChange := .continuation (.resolvingSpell v)
@[inline] def resolvingAbility (v : Option ObjectId) : EngineChange := .continuation (.resolvingAbility v)
@[inline] def resolvingDivision (v : Array Nat) : EngineChange := .continuation (.resolvingDivision v)
@[inline] def resolvingSkippedSlots (v : Array Nat) : EngineChange := .continuation (.resolvingSkippedSlots v)
@[inline] def afterRandom (v : AfterRandom) : EngineChange := .continuation (.afterRandom v)
@[inline] def resolutionFinish (v : Option ResolutionFinish) : EngineChange := .continuation (.resolutionFinish v)
@[inline] def pendingResolvedEvent (v : Option (EventObject × PlayerId × EventCause)) : EngineChange := .continuation (.pendingResolvedEvent v)
@[inline] def stepEnv (v : Array (VarId × StepOutcome)) : EngineChange := .continuation (.stepEnv v)
@[inline] def bindStepOutcome (v : VarId) (o : StepOutcome) : EngineChange := .continuation (.bindStepOutcome v o)
end EngineChange

namespace GameEvent

/-- Turn number on which `e` occurred. -/
@[inline] def turn : GameEvent → Nat
  | .rules t .. | .engine t .. => t

/-- Batch identifier of `e` (`none` for unstamped engine changes or unbatched/proposed events). -/
@[inline] def batch : GameEvent → Option BatchId
  | .rules _ _ _ b | .engine _ _ b => b

/-- Return `e` stamped with `b`. -/
@[inline] def withBatch (e : GameEvent) (b : BatchId) : GameEvent :=
  match e with
  | .rules t r c _ => .rules t r c (some b)
  | .engine t c _ => .engine t c (some b)

/-- Tagged rules/engine payload of `e`. -/
@[inline] def change : GameEvent → GameChange
  | .rules _ r .. => .rules r
  | .engine _ c .. => .engine c

/-- `some cause` for a `RulesEvent`, or `none` for a cause-free `EngineChange`. -/
@[inline] def cause? : GameEvent → Option EventCause
  | .rules _ _ c _ => some c
  | .engine .. => none

end GameEvent

end Mtg.Engine
