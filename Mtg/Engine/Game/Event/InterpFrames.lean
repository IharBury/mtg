import Mtg.Engine.Game.Player
import Mtg.Engine.Game.Event.Specs

/-!
# Runtime Interpreter, Batch & Stage Frames (`Game.Event.InterpFrames`)

Resumable `Instruction` interpreter state (`InterpCtx`, `InterpObjectsAction`,
`InterpCont`, `InterpState`), batch staging types (`ProposedTokenBatch`,
`SbaGraveyardMove`, `MoveBatchKind`, `PostStep`, `OpenBatchSnapshot`), and
resumable sub-stage enums, compiling in parallel with `Event.Rules`.
-/

namespace Mtg.Engine

/-- One batch of identical tokens in a proposed token-creation event, tracked
through the CR 616.1 replacement loop. -/
structure ProposedTokenBatch where
  controller : PlayerId
  printed : CardDef
  count : Nat := 1
  tapped : Bool := false
  attacking : Bool := false
  attackingTarget : Option AttackTarget := none
  extraCounters : CounterBag := #[]
  attachToHost : Option ObjectId := none
  attachToPlayer : Option PlayerId := none
  cause : Option EventCause := none
  isBonus : Bool := false
  isEmbalmed : Bool := false
deriving Inhabited, BEq

/-- One pending graveyard move determined during a single CR 704.3 state-based
action check (`checkSBACounted`). -/
structure SbaGraveyardMove where
  objectId : ObjectId
  reason : String
  verb : Option ZoneVerb := none
  actor : Option PlayerId := none
  sba : StateBasedAction
deriving Inhabited, BEq

/-- How `Game.logPutCounterDelta` formats the post-replacement log for `kind`
counters put on a permanent. -/
inductive PutCounterLog where
  /-- `"A(n) <kind> counter is put on <name>"` / `"<k> <kind> counters are put on <name>"`. -/
  | isPutOn
  /-- `"<name> gets a(n) <kind> counter"` / `"<name> gets <k> <kind> counters"`. -/
  | gets
  /-- `"<name> gets a(n) <kind> counter (<total>)"` / `"<name> gets <k> <kind> counters (<total>)"`. -/
  | getsWithTotal
  /-- `"<name> gets <k> <kind> counter(s)"`. -/
  | getsCount
  /-- `"<k> <kind> counter(s) are put on <name>"`. -/
  | countArePutOn
  /-- `"<player> puts a(n) <kind> counter on <name>"` / `"<player> puts <k> <kind> counters on <name>"`. -/
  | playerPutsOn (player : PlayerId)
  /-- `"<name> enters with a(n) <kind> counter"` / `"<name> enters with <k> <kind> counters"`. -/
  | entersWith
deriving DecidableEq, Inhabited, BEq

/-- Post-entry log mode for `Entering.enterBattlefieldBatch` once arrival on
`.battlefield` completes. -/
inductive PutBattlefieldEntryLog where
  | none
  | enters
  | entersTapped
  /-- `"<player> puts <name> onto the battlefield[ tapped]"` (`placeSearchedBatch`). -/
  | playerPuts (p : PlayerId)
deriving DecidableEq, Inhabited, BEq

/-- Mode of a generic pause-safe multi-object zone-move batch (`WorkStep.moveBatch`). -/
inductive MoveBatchKind where
  /-- Move each card into its owner's graveyard silently (`moveCardsToGraveyardLoop`). -/
  | toOwnerGraveyard
  /-- Move each card into its owner's graveyard and log arrival (`placeSearchedGraveyardLoop`). -/
  | searchedToOwnerGraveyard
  /-- Exile each card silently (`exileCardsLoop`). -/
  | exile
  /-- Exile each card from `p`'s graveyard as a cost with `actor := some p` (`exileZemoBoastCards`). -/
  | exileFromGraveyard (p : PlayerId)
  /-- Exile each card, link to `source`'s CR 607.2a `leaveTriggerExile`, and log (`exileSearchedLinkedLoop`). -/
  | exileLinked (p : PlayerId) (source : Option ObjectId)
  /-- Return each battlefield permanent to its owner's hand and log arrival (`returnPermanentsToHandLoop`). -/
  | returnPermanentToOwnerHand
  /-- Reveal each card, move to `p`'s hand, and log arrival (`placeSearchedHandLoop`). -/
  | searchedToHand (p : PlayerId)
  /-- Move each public/hand card to its owner's hand and log (`chooseCardsToHandLoop`). -/
  | chosenToOwnerHand (p : PlayerId)
  /-- Move up to `maxLeft` (optionally public-only) cards into `p`'s hand and log (`movePublicCardsToHandLoop`). -/
  | publicToHand (p : PlayerId) (maxLeft : Nat) (playerPutsStyle : Bool) (requirePublicZone : Bool := true)
  /-- Discard `(player, cardId)` pairs inside an open batch (`discardHandIdsLoop` / `discardMultiHandIdsLoop`). -/
  | discard (pairs : Array (PlayerId × ObjectId)) (logEach : Bool)
  /-- Move each card into `p`'s library silently (`moveCardsToLibraryLoop`). -/
  | toLibrary (p : PlayerId)
deriving Inhabited, BEq

/-- Stage of `Interpreter.DamageLife.endCombatPhaseContinue` across
`Pending.chooseReplacement` / `sbaPaused` / `.sbaFixpoint` pauses (CR 725.2b–d). -/
inductive EndCombatPhaseStage where
  | exileStack
  | afterSba
  | afterCombatExpiry
  | afterPhaseBegin (nextStep : Step)
deriving DecidableEq, Inhabited, BEq

/-- Deferred post-step continuation (`Continuations.runPostStep`) resumed after a CR 616.1
`Pending.chooseReplacement` pause finishes. -/
inductive PostStep where
  | enteredBattlefieldPutRestBottomRandom (p : PlayerId) (cardId : ObjectId)
      (rest : Array ObjectId) (cause : Option EventCause)
  | enteredBattlefieldSilent (cardId : ObjectId) (isLand : Bool := false)
      (log? : Option String := none)
  | returnedBattlefieldEndStep (cardId : ObjectId) (isLand : Bool)
  | returnedToBattlefield (cardId : ObjectId) (isLand : Bool)
  | shuffleLibrary (p : PlayerId)
  | shuffleThenGainLife (p : PlayerId) (life : Nat)
  | discardCleanupIds (p : PlayerId) (remainingIds : Array ObjectId)
      (justDiscarded : Option (ObjectId × PlayerId) := none)
  | beginDiscardCardsStep (players : Array PlayerId)
  | continueAfterDiscardStep (remaining : Array PlayerId) (samePlayer : Bool := false)
      (count : Nat := 1)
  | closeDiscardBatchStep
  | finishSurveilHandMove (p : PlayerId) (fromId : ObjectId) (cardName : String)
      (remainingGy : Array ObjectId) (cause : Option EventCause)
  | logPutsIntoHand (revealer : PlayerId) (fromId : ObjectId) (cardName : String)
  | logInfluenceThenScryTwo (sourceId : ObjectId) (beforeInfluence : Nat)
  | logCreatedTokensSummary (controller : PlayerId) (startEventIdx : Nat)
  | putRestOnBottomRandom (p : PlayerId) (rest : Array ObjectId) (cause : Option EventCause)
  | continueOpeningBegin (remainingIds : Array ObjectId)
      (exileOwner? : Option PlayerId := none)
  | resumeChooseModeAfterLeave (p : PlayerId)
  | resumeChooseTargetsAfterLeave (p : PlayerId)
  | resumeTriggerModesAfterLeave (p : PlayerId) (objectId : ObjectId)
      (minTotal maxTotal : Nat) (chosen : Array Nat)
  | resumeProposalCostAfterLeave (p : PlayerId) (savedP : Pending)
  | resumeAdditionalSacrificeAfterLeave (p : PlayerId)
  | resumeAssistPlayerAfterLeave (p : PlayerId)
  | resumeAssistPayAfterLeave (p : PlayerId)
  | reverseProposalAfterLeave (p : PlayerId) (extraLog? : Option String := none)
  | runAfterRandom (after : AfterRandom)
  | finishEndCombatPhase (remainingStackIds : Array ObjectId) (actor : PlayerId)
      (cause : EventCause) (stage : EndCombatPhaseStage)
  | grantAdventureExilePermission (controller : PlayerId) (cardId : ObjectId)
      (cause : Option EventCause)
  | finishExileUntilSourceLeaves (sourceId : Option ObjectId) (fromId : ObjectId)
  | finishExileUntilNextEndStep (controller : PlayerId) (fromId : ObjectId) (cause : EventCause)
      (tapped : Bool := false) (underController : Option PlayerId := none)
      (tappedIfPred? : Option ObjectPred := none)
      (enterCounters : Array (CounterKind × Nat) := #[])
      (ifEnteredUnderYourControl? : Option (ObjectId × CounterKind × Nat) := none)
      (enterTransformed : Bool := false)
      (enterCountersIf : Array (ObjectPred × CounterKind × ValueExpr) := #[])
  | finishExileUntilNextEndStepUnlessPays (controller : PlayerId) (fromId : ObjectId) (cost : CostSpec)
      (cause : EventCause) (tapped : Bool := false) (underController : Option PlayerId := none)
  | logGiftTreasureGiven (recipient : PlayerId)
  | resolveCascadeLoop (p : PlayerId) (maxMv : Nat) (cause : EventCause)
      (exiled : Array ObjectId := #[]) (pendingFromId : Option ObjectId := none)
  /-- Averna, the Chaos Bloom: resume cascade after putting an optional exiled land onto the
  battlefield tapped (potentially across a CR 616.1 ETB replacement pause). -/
  | finishAvernaCascadeLand (p : PlayerId) (maxMv : Nat) (cause : EventCause)
      (castCard? : Option ObjectId) (others : Array ObjectId)
  | exileUntilInstantOrSorceryLoop (victim controller : PlayerId)
      (cause : Option EventCause) (others : Array ObjectId := #[])
      (pendingFromId : Option ObjectId := none)
  | logExiledIfInExile (fromId : ObjectId) (msg : String)
  | finishWarpExile (fromId : ObjectId) (owner : PlayerId) (name : String) (cause : EventCause)
  | recordCostSacrificedPower (abilityId : Option ObjectId) (fromId : ObjectId) (pw : Int)
  | logReturnedToHand (fromId : ObjectId) (to : PlayerId) (cardName : String)
  | finishBounceCost (p : PlayerId) (spellId : ObjectId) (choice : AdditionalCostChoice)
      (label : String) (cause : Option EventCause)
  | finishMoveToOwnerGraveyardLog (fromId : ObjectId) (fromZone : Zone) (owner : PlayerId)
      (cardName reason : String) (verb : Option ZoneVerb)
  | logPutOnOwnerLibrary (fromId : ObjectId) (owner : PlayerId) (cardName : String)
      (top : Bool) (msgOverride : Option String := none)
  | finishZemoBoastExileLogs (p : PlayerId) (sourceId : ObjectId) (preIds : Array ObjectId)
  | markNonManaCostPaid
  | moveIdsInOrderLoop (ids : Array ObjectId) (dest : Zone) (log : String)
      (cause : Option EventCause) (placedCount : Nat := 0)
      (prevMoved : Option (ObjectId × Zone) := none)
      (extraPlaced : Array (PlayerId × Nat) := #[])
  | millOpponentsOnly (opponents : Array PlayerId) (n : Nat) (cause : Option EventCause)
  | gainLifePlayer (p : PlayerId) (amount : Nat) (cause : Option EventCause := none)
  | drawCardsPlayer (p : PlayerId) (amount : Nat) (cause : Option EventCause := none)
  | exileOpponentLibrariesLoop (remainingOpps : Array PlayerId)
      (curOpp : Option PlayerId := none) (curIds : Array ObjectId := #[])
      (movedAnyForCur : Bool := false) (pendingId : Option ObjectId := none)
      (keepCount : Nat := 1) (faceDown : Bool := false)
  /-- Log `msg` only if `cardId` arrived in `owner`'s graveyard (CR 614.6); also
  used for the CR 303.4g stack-Aura graveyard log. -/
  | logDiscardIfInGraveyard (cardId : ObjectId) (owner : PlayerId) (msg : String)
  /-- Log `msg` only if some counter kind on `targetId` increased over `before`
  (CR 122.1 / 614.6). -/
  | logIfCountersIncreased (targetId : ObjectId) (before : CounterBag) (msg : String)
  | afterTriggerTargetsChosen
  | finishAbilityResolution (snap : EventObject) (controller : PlayerId)
      (sourceId : Option ObjectId) (sagaChapter : Option Nat)
      (ab? : Option TriggeredAbility) (alreadyResolved : Bool)
  | applyRiddlesToHandLoop (p : PlayerId) (remainingHand : Array ObjectId)
      (toGy : Array ObjectId)
  | finishInspectLibraryRest (p : PlayerId) (restSpec : RestPlacement)
      (rest : Array ObjectId) (cause : EventCause)
  | fightCreatures (srcId destId : ObjectId) (cause : Option EventCause := none)
  | turnPermanentsFaceUp (actor : PlayerId) (remainingIds : Array ObjectId) (cause : EventCause)
  | transformPermanents (actor : PlayerId) (remainingIds : Array ObjectId) (cause : EventCause)
  | finishEndTurn (remainingStackIds : Array ObjectId) (actor : PlayerId)
      (cause : EventCause) (stage : EndCombatPhaseStage)
  /-- Resume prompting `remaining` players for `.drawUpTo` after an earlier player's
  `g.draw` paused on CR 616.1 draw replacement or CR 702.94a Miracle reveal. -/
  | continueDrawUpTo (maxCards : Nat) (remaining : Array PlayerId)
      (cause : EventCause) (prompt : String)
  /-- Resume CR 601.2b proposal announcement after an optional Offering choice became empty
  due to a player departure (CR 702.48a / 800.4a). -/
  | advanceProposalAfterOffering
deriving Inhabited, BEq

/-- Stage of `StateBasedActions.finishSbaSweep` across `Pending.chooseReplacement` pauses. -/
inductive SbaSweepStage where
  | counterAnnihilation (startIdx : Nat)
  | counterLimit (startIdx : Nat)
  | dyingCreatures
  | planeswalkersAndLegend
  | worldRule
  | tokensOutside
  | copiesOutside
  | finalChapterSagas
  | illegalAttachments
deriving DecidableEq, Inhabited, BEq

/-- Stage of `ActivationCosts.finishActivationExtraCosts` across `Pending.chooseReplacement` pauses. -/
inductive ActivationExtraCostStage where
  | removeCounters
  | stunAndSacrifice
  | sacrificeAndExile
  | exileOnly
deriving DecidableEq, Inhabited, BEq

/-- Stage of `SacrificeDiscard.finishConniveDraws` across `Pending.chooseReplacement` pauses. -/
inductive ConniveDrawStage where
  | draws
  | discardOnly
deriving DecidableEq, Inhabited, BEq

/-- Stage of `Pumps.finishAmassOn` across `Pending.chooseReplacement` pauses. -/
inductive AmassStage where
  | putCounters
  | postCounters
deriving DecidableEq, Inhabited, BEq

/-- Stage of `Tokens.empowerJaceStep` across `Pending.chooseReplacement` pauses. -/
inductive EmpowerJaceStage where
  | initial
  | afterTokenCreate
  | afterPutCounters (prevLoyalty : Nat)
deriving DecidableEq, Inhabited, BEq

/-- Stage of `ResolutionHelpers.resumeFlickerLoop` across `Pending.chooseReplacement` pauses. -/
inductive FlickerStage where
  | beforeExileBatch
  | exileBatch
  | startReturnBatch
  | returnBatch
  | postReturn
deriving DecidableEq, Inhabited, BEq

/-- Sequential cost-payment stage of `Decisions.finishProposedSpellCosts`
across `Pending.chooseReplacement` pauses (CR 601.2h). -/
inductive ProposedSpellCostStage where
  | teamwork
  | behold
  | sneak
  | finalize
  /-- CR 601.2h phase 2: costs that move objects from the library to a public zone (e.g. mill),
  paid only after every non-library cost (mana, life, opponent life gain, behold, poison counters,
  discard-hand, and object picks) has been paid. -/
  | libraryMoves
deriving DecidableEq, Inhabited, BEq

/-- Deferred library-bottoming or CR 704.5e copy cleanup run once a mid-resolution
proposed spell finishes casting (`becomeCast`) or is reversed (`reverseProposedSpell?`). -/
inductive PostCastCleanup where
  | cascadeBottom (caster : PlayerId) (cardId : ObjectId) (others : Array ObjectId)
  | grimaBottom (victim : PlayerId) (cardId : ObjectId) (others : Array ObjectId)
  | copyCeaseToExist (copyId : ObjectId)
  | lookedBottom (caster : PlayerId) (cardId : ObjectId) (allLooked : Array ObjectId)
deriving Inhabited, BEq

/-- Action boundary marker within a proposal slice so `reverseToProposalCheckpoint?`
can reverse or retain discrete mana abilities and cost actions as whole CR 734.1
actions. -/
inductive ProposalActionKind where
  | manaAbility (source : Option ObjectId := none)
  | costAction
deriving DecidableEq, Inhabited, BEq

/-- Final CR 608.2n / 608.2p / 608.3 step run when a resolving stack object's
`ContinuationFrame` completes all `Pending` and `resolveRandom` pauses. -/
inductive ResolutionFinish where
  | ability (objId : ObjectId) (snap : EventObject) (controller : PlayerId)
      (sourceId : Option ObjectId := none) (sagaChapter : Option Nat := none)
  | spell (entry : StackEntry) (snap : EventObject) (fromGy : Bool)
deriving Inhabited, BEq

/-- Structured mutation to a `StackEntry` identified by `objectId`. -/
inductive StackEntryChange where
  | skipOptionalSlot (slot : Nat)
  | targetsAnnounced (done : Bool)
  | lastKnownPT (power toughness : Option Int)
  | clearChosenModes
deriving Inhabited, BEq

/-- Execution context for the unified Phase-8 `Instruction` interpreter (CR 608.2). -/
structure InterpCtx where
  controller : PlayerId := ⟨0⟩
  sourceId : Option ObjectId := none
  sourceSnapshot : Option EventObject := none
  targets : Array Target := #[]
  targetSlots : Array (Array Target) := #[]
  targetSpec : TargetSpec := .none
  triggerSubjectId : Option ObjectId := none
  triggerSubjectIds : Array ObjectId := #[]
  triggerSubjectSnapshot : Option EventObject := none
  triggerPlayers : Array (TriggerPlayerRole × PlayerId) := #[]
  triggerVotes : Array (PlayerId × VoteChoice) := #[]
  chosenX : Nat := 0
  castFromGraveyard : Bool := false
  kicked : Bool := false
  giftPromised : Bool := false
  lastKnownPower : Option Int := none
  lastKnownToughness : Option Int := none
  skippedOptionalSlots : Array Nat := #[]
  /-- Active one-shot effect ID for CR 614.6 event-slice outcome summarization. -/
  oneShotEffectId : EffectId := ⟨0⟩
  /-- Permanent that granted this activated or triggered ability (`ObjectExpr.grantor`). -/
  grantorId? : Option ObjectId := none
  /-- Objects paid for an optional resolution-time cost (e.g. Myr Battlesphere tapping X Myr). -/
  costPaidObjects : Array ObjectId := #[]
  /-- Specific attachment object ID carried from a `becomesAttached` trigger (`ObjectExpr.triggerAttachment`). -/
  triggerAttachmentId? : Option ObjectId := none
  /-- CR 614.5: Draw replacements already applied to the draw event being replaced by a
  `WorkStep.runDrawReplacement` instruction (e.g. Chains of Mephistopheles). Carried into
  follow-up draws executed directly by the replacement instruction and not inherited by
  later independent draws. -/
  drawReplApplied : Array ReplacementId := #[]
  /-- Replaced cause chain carried into follow-up draws inside `WorkStep.runDrawReplacement`. -/
  drawReplCause? : Option EventCause := none
deriving Inhabited, BEq

/-- Per-target item for immediate-flicker two-batch moves (`DelayedReturnSpec.immediately`,
`returnThenExileAtEndStep`, `returnIfThenExileAtEndStep`). -/
structure ImmediateFlickerItem where
  origId : ObjectId
  dstP : PlayerId
  cardName : String
  tapped : Bool
  returnable : Bool
  /-- CR 712.11a: return transformed (back face up); non-DFCs stay in exile. -/
  enterTransformed : Bool := false
deriving Inhabited, BEq

/-- Continuation action for a random object selected by `RandomRequest.chooseObject`. -/
inductive RandomObjectAction where
  | discard (p : PlayerId)
  | putBattlefieldRestBottom (controller : PlayerId) (revealed : Array ObjectId)
deriving Inhabited, BEq

/-- Continuation action for a random index selected by `RandomRequest.chooseIndex`. -/
inductive RandomIndexAction where
  | flipCoin (player : PlayerId) (onWin onLose : Instruction) (cause : EventCause)
      (remaining : Nat := 0) (headsAcc : Nat := 0) (uncalled : Bool := false)
  | flipCoinForEach (player : PlayerId) (keepHeads : Bool) (current : ObjectId)
      (rest : Array ObjectId) (matchedAcc : Array ObjectId) (cause : EventCause)
  | rollDie (player : PlayerId) (sides : Nat) (cause : EventCause)
      (remaining : Nat := 0) (oddAcc : Nat := 0) (evenAcc : Nat := 0) (sixAcc : Nat := 0)
  | attachAuraToRandomPlayer (attId : ObjectId) (legalPlayers : Array PlayerId)
      (restAtts : Array ObjectId) (whoExpr : PlayerExpr) (cause : EventCause)
  | chooseRandomPlayer (chooser : PlayerId) (candidates : Array PlayerId)
  | chooseRandomKeyword (chooser : PlayerId) (targetId : ObjectId) (options : Array KeywordAbility)
deriving Inhabited, BEq

/-- Action run by `InterpCont.onObjectsChoice` once `ResolutionChoice.chooseObjects` delivers its selection. -/
inductive InterpObjectsAction where
  /-- Move chosen looked-at/revealed cards to `dest` (`mods`) and place each owner's unchosen cards according to `rest`. -/
  | putLookedAndRest (chooser : PlayerId) (ownersLooked : Array (PlayerId × Array ObjectId))
      (dest : DestZoneSpec) (mods : MoveMods) (rest : RestPlacement) (cause : EventCause)
      (revealTaken : Bool := false)
      (secondTake? : Option (ObjectPred × ExprCountRange × DestZoneSpec × MoveMods) := none)
      (splitDest? : Option (ObjectPred × DestZoneSpec × MoveMods) := none)
      (attachEquipmentTo? : Option ObjectExpr := none)
      (splitDestOptional : Bool := false)
      (requireAtLeastOne : Bool := false)
      (pendingFirstPicks : Array ObjectId := #[])
  /-- After `splitter` separates `looked` into two piles, prompt `pileChooser` to choose a pile
  (or prompt controller to pick an opponent from `pileChooserOptions` first in multiplayer). -/
  | splitPilesChoose (splitter pileChooser : PlayerId) (looked : Array ObjectId)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
      (pileChooserOptions : Array PlayerId := #[])
      (faceDownAndFaceUp : Bool := false)
  /-- Reveal the chosen cards by `p` (optionally continuing across `remainingPids`),
  logging and delivering combined `StepOutcome` to any enclosing `.bindClose`. -/
  | revealObjects (p : PlayerId) (cause : EventCause)
      (remainingPids : Array PlayerId := #[])
      (whoExpr : PlayerExpr := .you)
      (objsExpr : ObjectExpr := .inZones .yourHand .anyObject)
      (count? : Option ExprCountRange := none)
      (accumObjs : Array ObjectId := #[])
      (accumPlayers : Array PlayerId := #[])
  /-- Exile one chosen nonland card from `victim`'s hand linked to `sourceId` (until source leaves). -/
  | exileRevealedHand (p victim : PlayerId) (sourceId : Option ObjectId) (cause : EventCause)
  /-- Reveal two chosen differently-named cards from outside the game, then let a matching chooser pick one. -/
  | extrapolateReveal (p : PlayerId) (chooserExpr : PlayerExpr := .opponents)
  /-- Remove a counter from one chosen creature (prompting for counter kind if multiple), then draw. -/
  | removeAnyCounterAndDraw (p : PlayerId) (cause : EventCause)
  /-- Move the chosen objects to `dest` under `verb` / `mods` (optionally unlinking moved exile cards).
  When `invertPool? = some pool`, moves the objects in `pool` NOT selected (`invertSelection`). -/
  | moveObjects (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
      (linkedExileSrcIds : Array ObjectId := #[]) (cause : EventCause)
      (discardChooser? : Option PlayerId := none)
      (invertPool? : Option (Array ObjectId) := none)
  /-- Sacrifice the chosen permanents in one simultaneous batch. -/
  | sacrificeObjects (chooser : PlayerId) (cause : EventCause)
  /-- Tap (`tapped := true`) or untap (`tapped := false`) the chosen battlefield permanents. -/
  | setTappedObjects (tapped : Bool) (cause : EventCause) (actor? : Option PlayerId := none)
  /-- Assimilate the chosen objects (CR 701.72a–b), optionally linking them to the source. -/
  | assimilateObjects (linkToSource : Bool) (cause : EventCause)
  /-- Interactively behold a chosen `quality` permanent or card in hand (CR 701.62a),
  running `onYes` if beheld or `onNo` if declined/illegal. -/
  | beholdQuality (chooser : PlayerId) (quality : CardSubtype) (onYes onNo : Instruction)
      (cause : EventCause)
  /-- Myr Battlesphere: tap any number of chosen untapped permanents, bind `costPaidObjects`,
  and run `onYes` if at least one was tapped (or `onNo` otherwise). -/
  | tapAnyNumberForOptional (chooser : PlayerId) (onYes onNo : Instruction) (cause : EventCause)
  /-- Apply counter modification `mode` to the chosen permanents. -/
  | modifyCountersObjects (mode : CounterModifyMode) (cause : EventCause)
  /-- Attach `attId` to the chosen host permanent (e.g. Living Weapon with doubled Germs, Ruling 1781). -/
  | attachObjectToChosen (attId : ObjectId)
  /-- Goldwardens' Gambit (Ruling 15484): collect at most one distinct Equipment choice per host
  token without mutating the board, then attach all chosen `(eqId, hostId)` pairs simultaneously. -/
  | attachOnePerHost (chooser : PlayerId) (curHostId : ObjectId)
      (remHosts : Array ObjectId) (remEqs : Array ObjectId)
      (chosenPairs : Array (ObjectId × ObjectId)) (cause : EventCause)
  /-- CR 701.42 / Gatherer ruling 5630: Meld `srcId` with the single chosen partner permanent into `res`. -/
  | meldWithChosen (srcId : ObjectId) (res : NamedMeldCard) (cause : EventCause)
      (tapped : Bool := false) (attacking : Bool := false)
  /-- Iterate `body` over each chosen object bound to `v` (e.g. Sylvan Library). -/
  | forEachChosenObjects (v : VarId) (body : Instruction)
  /-- Execute one sequential pick step (e.g. Expressive Iteration, Memories Returning) and advance to the next pick. -/
  | sequentialPickStep (chooser owner : PlayerId) (remaining : Array ObjectId)
      (picks : Array (DestZoneSpec × MoveMods)) (rest : RestPlacement) (cause : EventCause)
      (byChosenOpponent : Array Bool := #[]) (chosenOpp? : Option PlayerId := none)
  /-- Create copy(ies) of the single chosen linked exiled card (Panoptic Mirror). -/
  | copyChosenLinkedCard (copies : Nat) (mayRetarget : Bool)
      (copier? : Option PlayerId) (cause : EventCause)
      (nonlegendary : Bool := false) (enterMods? : Option EnterMods := none)
  /-- Tragic Arrogance: choose one permanent of each `CardType` for `victim` to keep,
  then have `victim` sacrifice all other `allCands` in one simultaneous batch. -/
  | onePerTypeKeep (chooser victim : PlayerId) (allCands : Array ObjectId)
      (remainingTypes : Array CardType) (kept : Array ObjectId) (cause : EventCause)
  /-- Michelangelo, Improviser: choose up to one card of each `CardType` from `allCands`,
  then move all chosen cards simultaneously to `dest` in one batch. -/
  | onePerTypeMove (chooser : PlayerId) (allCands : Array ObjectId)
      (remainingTypes : Array CardType) (picked : Array ObjectId)
      (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause)
  /-- Queen Kayla bin-Kroog: choose up to one matching card of each mana value in `remainingMvs`
  from `allCands`, then move all chosen cards simultaneously to `dest` in one batch. -/
  | onePerManaValueMove (chooser : PlayerId) (allCands : Array ObjectId)
      (remainingMvs : Array Nat) (picked : Array ObjectId) (filter? : Option ObjectPred)
      (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause)
  /-- Dreams of Steel and Oil (Ruling 16166): after choosing a hand card from `victim`,
  choose a matching card from `victim`'s graveyard and exile both simultaneously. -/
  | dreamsHandThenGyExile (victim : PlayerId) (gyPred : ObjectPred) (cause : EventCause)
  /-- Dreams of Steel and Oil: exile `handChosen` and the chosen graveyard card simultaneously. -/
  | dreamsGyExile (handChosen : Array ObjectId) (cause : EventCause)
  /-- Plargg and Nassari: opponent chose 1 exiled card to exclude; offer casting from the rest. -/
  | excludeOneThenCast (controller : PlayerId) (allExiled : Array ObjectId)
      (castPerm : GrantPlayPermSpec) (cause : EventCause)
  /-- Deliver non-targeted chosen objects directly as `StepOutcome.objects` (Spry and Mighty, End-Blaze Epiphany, Zenos). -/
  | deliverChosenObjects (linkToSource : Option ObjectId := none)
  /-- CR 702.110a Exploit: sacrifice the chosen creature (if any) and emit `PermanentEvent.exploited`. -/
  | exploitSacrifice (exploiterId : ObjectId) (exploiterSnap : EventObject)
      (controller : PlayerId) (cause : EventCause)
  /-- CR 702.95a Soulbond: pair `aId` with the chosen unpaired creature you control (if any). -/
  | soulbondPairChosen (aId : ObjectId) (cause : EventCause)
  /-- Liliana of the Veil −6: `splitter` selected Pile 1 from `allPerms`; prompt `victim` to pick a pile to sacrifice. -/
  | lilianaSeparatePiles (splitter victim : PlayerId) (allPerms : Array ObjectId) (cause : EventCause)
  /-- CR 701.62 Manifest Dread: chosen card from top two is manifested; the other goes to `player`'s graveyard. -/
  | manifestDreadPick (player : PlayerId) (cTop cSecond : ObjectId)
      (restQueue : Array PlayerId) (manifestedIds : Array ObjectId) (cause : EventCause)
  /-- Trial of Agony: opponent chooses one of `(c0, c1)` to be dealt `dmg`; the other can't block this turn. -/
  | trialOfAgonyPick (c0 c1 : ObjectId) (dmg : Nat) (cause : EventCause)
  /-- Zimone, Mystery Unraveler: turn the chosen face-down permanent(s) face up. -/
  | turnFaceUpChosen (cause : EventCause)
  /-- Assimilation Aegis: when multiple creature cards are exiled with the source, choose one for
  `targetId` to become a copy of for `dur`. -/
  | becomeCopyOfChosen (targetId : ObjectId) (dur : EffectDuration)
      (mods : Array CopyModification) (cause : EventCause)
  /-- Expose the Culprit: exile chosen face-up creatures with disguise in a face-down pile,
  shuffle that pile, then cloak them. -/
  | exileAndCloakPileChosen (enterTapped : Bool) (cause : EventCause)
  /-- CR 701.59: exile chosen graveyard cards to collect evidence `minMv` and emit `GameEvent.collectedEvidence`. -/
  | collectEvidenceChosen (actor : PlayerId) (minMv : Nat) (cause : EventCause)
  /-- Unstable Glyphbridge: for each player in `remainingPlayers`, choose 1 creature matching `filter?` to keep,
  then destroy all unchosen creatures in `allPoolIds` simultaneously. -/
  | onePerPlayerKeepDestroyRest (chooser : PlayerId) (remainingPlayers : Array PlayerId)
      (allPoolIds : Array ObjectId) (kept : Array ObjectId) (filter? : Option ObjectPred) (cause : EventCause)
      (isSacrifice : Bool := false)
  /-- Breach the Multiverse: for each player in `remainingPlayers`, choose 1 matching card from that player's
  slice of `allPoolIds`, then move all chosen cards simultaneously to `dest`. -/
  | onePerPlayerChooseAndMove (chooser : PlayerId) (remainingPlayers : Array PlayerId)
      (allPoolIds : Array ObjectId) (picked : Array ObjectId) (dest : DestZoneSpec) (verb : ZoneVerb)
      (mods : MoveMods) (cause : EventCause)
  /-- CR 702.65a–b (Aura swap): controller optionally picked an Aura card in hand to exchange with `srcId`. -/
  | auraSwapPick (srcId : ObjectId) (cause : EventCause)
  /-- CR 702.65a / 303.4f (Aura swap on unattached permanent): controller chose a permanent host for `handCardId`. -/
  | auraSwapAttachObj (srcId handCardId : ObjectId) (cause : EventCause)
deriving Inhabited, BEq

/-- APNAP simultaneous multi-player choice mode for `InterpCont.collectPlayersChoice` (CR 101.4). -/
inductive MultiPlayerCollectMode where
  /-- Each player may put any number of creature cards from hand onto the battlefield simultaneously. -/
  | worldsPutCreatures (exiledVar : VarId)
  /-- Each player may put up to `maxPerPlayer` matching cards from hand onto the battlefield simultaneously (e.g. Show and Tell). -/
  | putFromHand (pred : ObjectPred) (maxPerPlayer : Nat := 1) (optional : Bool := true)
  /-- Each player chooses `count` permanents matching `pred` to sacrifice simultaneously in one batch. -/
  | sacrificeCreatures (pred : ObjectPred) (allowEmptyMsg : Bool := true)
      (createBeastFor? : Option PlayerId := none) (temptFor? : Option PlayerId := none)
      (passiveLog : Bool := false) (count : Nat := 1)
  /-- Each player chooses `lo` to `hi` matching cards from hand (optionally
  filtered by `objs?`, `filter?`, and/or `extremeMetric?`) to discard simultaneously in one batch. -/
  | discardCards (lo : Nat) (hi : Nat := lo)
      (afterBatch? : Option (Nat × ObjectPred × Instruction × Option VarId) := none)
      (objs? : Option ObjectExpr := none)
      (filter? : Option ObjectPred := none)
      (extremeMetric? : Option (Bool × ObjectMetric) := none)
  /-- Each player may choose to discard their hand and draw `drawCount` cards simultaneously. -/
  | mayWheel (drawCount : Nat)
  /-- Each player may choose to shuffle their hand and graveyard into their library and draw `drawCount` cards (Turtles in Time). -/
  | mayWheelShuffleGy (drawCount : Nat)
  /-- Each player simultaneously chooses half the cards in their hand (rounded down/up) to discard (Pox Plague). -/
  | discardHalfHand (roundUp : Bool := false)
  /-- Each player simultaneously chooses half the permanents they control matching `pred` to sacrifice (Pox Plague). -/
  | sacrificeHalfPermanents (pred : ObjectPred := .anyObject) (roundUp : Bool := false)
  /-- Each searching player searches their library once for up to their assigned card count
  in APNAP order, puts all chosen cards onto the battlefield simultaneously, then shuffles
  once per searching player (CR 701.23h / 701.23i, e.g. Winds of Abandon). -/
  | searchLibraryPerPlayer (counts : Array (PlayerId × Nat)) (filter : ObjectPred)
      (tapped : Bool := true) (shuffle : Bool := true)
  /-- Each player simultaneously chooses a permanent matching `pred` with extreme `metric`
  (e.g. Dispersal: highest mana value nonland permanent) and returns all chosen permanents in one batch. -/
  | returnExtremePerm (pred : ObjectPred) (isMax : Bool) (metric : ObjectMetric)
deriving Inhabited, BEq

/-- Post-batch continuation for `InterpCont.afterMultiPlayerBatch`. -/
inductive MultiPlayerAfterBatch where
  /-- Log simultaneous battlefield entries and refresh `exiledVar` to cards still in exile. -/
  | worldsAfterPut (exiledVar : VarId) (validChosen : Array (ObjectId × PlayerId × String))
  /-- Run `follow` for each opponent who discarded fewer than `minMatch` cards matching `matchPred`. -/
  | afterCollectDiscard (opps : Array PlayerId) (startEventIdx : Nat)
      (minMatch : Nat) (matchPred : ObjectPred) (follow : Instruction)
      (loopVar? : Option VarId := none)
  /-- Draw `drawCount` cards for each remaining wheel player. -/
  | wheelDraws (drawCount : Nat) (remainingPlayers : Array PlayerId)
  /-- Shuffle each accepting player's library, then have `allDrawing` players draw `drawCount` cards (Turtles in Time). -/
  | shuffleThenWheelDraws (drawCount : Nat) (remainingShuffle allDrawing : Array PlayerId)
  /-- Tempt `controller` with the Ring after simultaneous combat-damager sacrifices. -/
  | temptRing (controller : PlayerId)
  /-- Shuffle each searching player's library once after simultaneous battlefield entry (CR 701.23h / 701.23i). -/
  | shufflePlayers (players : Array PlayerId)
deriving Inhabited, BEq

/-- Additional interpreter continuation sub-frames (keeping `InterpCont` compact). -/
inductive InterpContExt where
  /-- CR 701.62 Manifest Dread loop across `queue`, accumulating manifested object IDs. -/
  | manifestDreadStep (queue : Array PlayerId) (manifestedIds : Array ObjectId) (cause : EventCause)
  /-- Pause-safe CR 701.62 step: after manifesting `manifestedFromId`, move `otherId?` into `player`'s graveyard. -/
  | manifestDreadAfterManifest (player : PlayerId) (manifestedFromId : ObjectId)
      (otherId? : Option ObjectId) (restQueue : Array PlayerId)
      (manifestedIds : Array ObjectId) (cause : EventCause)
  /-- Pause-safe CR 701.62 step: emit `GameEvent.manifestedDread` and continue `restQueue`. -/
  | manifestDreadFinish (player : PlayerId) (manifestedFromId : ObjectId)
      (otherId? : Option ObjectId) (restQueue : Array PlayerId)
      (manifestedIds : Array ObjectId) (cause : EventCause)
  /-- Osseous Sticktwister: iterate `opps` in APNAP order asking each to sacrifice a matching permanent,
  discard a matching card, or decline; deliver `StepOutcome.players := didntAct`. -/
  | eachMayDiscardOrSacrificeStep (cardPred permPred : ObjectPred) (opps : Array PlayerId)
      (idx : Nat) (didntAct : Array PlayerId) (cause : EventCause)
      (sacCands : Array ObjectId := #[]) (discCands : Array ObjectId := #[])
      (chosen? : Option (Array ObjectId) := none)
  /-- Room door lock/unlock choice: `options` are `(roomId, rightDoor, toUnlock)`. -/
  | changeRoomDoorChoice (options : Array (ObjectId × Bool × Bool)) (cause : EventCause)
      (chosenIdx? : Option Nat := none)
  /-- Hauntwoods Shrieker: after revealing a face-down creature card, optionally turn it face up. -/
  | revealAndMayTurnFaceUp (objId : ObjectId) (cause : EventCause) (answer? : Option Bool := none)
  /-- Deathmist Raptor: controller chooses whether the card enters face down (`accept`) or face up (`decline`). -/
  | mayEnterFaceDown (objId : ObjectId) (dstP : PlayerId) (fromGyOrExile : Bool)
      (mods : MoveMods) (cause : EventCause) (answer? : Option Bool := none)
  /-- Pause-safe draw loop for Tempt with Bunnies (`drawCards > 0` on `temptingOfferTokens`). -/
  | temptingOfferDrawLoop (remaining : Array (PlayerId × Nat)) (cause : EventCause)
  /-- Pause-safe simultaneous opponent token-creation batch for `temptingOfferTokens`
  when `drawCards > 0` (BLC ruling 9503). -/
  | temptingOfferOppTokensBatch (pids : Array PlayerId) (count : Nat) (spec : TokenSpec)
      (mods : EnterMods) (extraCounters : CounterBag) (copyEnv : StoredEvalEnv)
      (cause : EventCause)
  /-- Tempt with Discovery (BLC rulings 9503 / 9667):
  - `phase == 0`: ask each opponent in `opps` in turn order whether to search, recording
    acceptances in `accepted` before any opponent searches.
  - `phase == 1`: each living opponent in `accepted` searches their library (picking up to
    1 matching card into `pickedCards`), then all `pickedCards` enter simultaneously in one batch.
  - `phase == 2`: controller performs `ctrlRemaining` bonus searches, then all `searchers` shuffle. -/
  | temptingOfferSearchStep (filter : ObjectPred) (dest : DestZoneSpec) (mods : MoveMods)
      (opps : Array PlayerId) (idx : Nat) (accepted : Array PlayerId)
      (searchers : Array PlayerId) (phase : Nat) (cause : EventCause)
      (answer? : Option Bool := none)
      (pickedCards : Array (PlayerId × ObjectId) := #[])
      (chosenIds? : Option (Array ObjectId) := none)
      (ctrlRemaining : Nat := 0)
  /-- Remaining `(owner, cardId)` pairs in Tempt with Discovery's simultaneous opponent
  land-entry batch after an ETB replacement pause (BLC ruling 9503). -/
  | temptingOfferSearchMoveBatch (remaining : Array (PlayerId × ObjectId))
      (oppDest : DestZoneSpec) (mods : MoveMods) (cause : EventCause)
  /-- Kwain, Itinerant Meddler: phase 0 asks `players[idx]` whether to draw `drawCount` cards;
  phase 1 records whether `players[idx]` actually drew (`drawsBefore < drawsAfter`) and advances;
  once all players finish, each player in `drawers` gains `lifePerDrawer` life. -/
  | eachPlayerMayDrawStep (drawCount : Nat) (lifePerDrawer : Nat)
      (players : Array PlayerId) (idx : Nat) (drawers : Array PlayerId)
      (phase : Nat) (drawsBefore : Nat) (cause : EventCause)
      (answer? : Option Bool := none)
  /-- Selective Obliteration (M3C): ask each living player in APNAP order to choose a color,
  then simultaneously exile every battlefield permanent that is neither colorless nor
  strictly monocolored of its controller's chosen color. -/
  | selectiveObliterationStep (order : Array PlayerId) (idx : Nat)
      (chosen : Array (PlayerId × Color)) (cause : EventCause)
      (delivered? : Option Color := none)
  /-- Benthic Anomaly (M3C): for each living opponent controlling a creature, controller chooses one;
  if one or more creatures were chosen, controller chooses one of them to copy with total P/T and
  colorless Eldrazi creature overrides (CR 707.9b/d). -/
  | benthicAnomalyStep (opps : Array PlayerId) (idx : Nat)
      (picked : Array ObjectId) (pickingTemplate : Bool) (cause : EventCause)
      (chosen? : Option (Array ObjectId) := none)
  /-- Tempt with Mayhem (M3C): starting with the next opponent in APNAP order, each opponent may copy
  target instant/sorcery spell (and choose new targets); then controller copies it `1 + accepted` times. -/
  | temptingOfferCopySpellStep (spellId : ObjectId) (opps : Array PlayerId) (idx : Nat)
      (accepted : Nat) (cause : EventCause) (answer? : Option Bool := none)
  /-- Wheel of Potential (MH3): ask each living player in APNAP order whether they choose to exile
  their hand and draw `drawCount` cards; then all opting players exile their hands and draw `drawCount`. -/
  | eachMayExileHandAndDrawStep (order : Array PlayerId) (idx : Nat) (optIn : Array PlayerId)
      (drawCount : Nat) (cause : EventCause) (answer? : Option Bool := none)
  /-- Eladamri, Korvecdal (MH3): `who` chooses whether to reveal a card from hand (`accept`) or
  the top card of their library (`decline`); if it matches `pred`, put it onto the battlefield. -/
  | revealHandOrTopStep (who : PlayerId) (pred : ObjectPred) (cause : EventCause)
      (fromHand? : Option Bool := none) (chosenHandIds? : Option (Array ObjectId) := none)
  /-- CR 701.48a Learn loop across `queue` (each entry is one player learning once).
  Phases:
  - `0`: check active graveyard `replaceLearnReturnSelf` replacements (e.g. *Retriever Phoenix*);
    prompt if any exist, otherwise advance to phase `2`.
  - `1`: apply chosen graveyard replacement (returning card to battlefield and replacing this learn
    event per CR 614.1a / 614.6) or, on decline, advance to phase `2`.
  - `2`: optional discard prompt (`"You may discard a card."`); skips to phase `5` if hand is empty.
  - `3`: execute chosen discard via `discardFromHand` (pause-safe across discard replacements)
    and transition to phase `4`; on decline, advance to phase `5`.
  - `4`: post-discard check (`GameEvent.discards > discardsBefore`): if a card was discarded
    (CR 701.9c, including replacement redirects), draw 1 card and advance to `idx + 1`; otherwise
    advance to phase `5`.
  - `5`: optional outside-the-game Lesson prompt (`"If you didn't discard a card, you may reveal
    a Lesson card you own from outside the game and put it into your hand."`), honoring CR 724.5b
    (`canLearnOutsideLesson`) and CR 400.11b (`materializeSideboard`).
  - `6`: reveal chosen Lesson card (CR 701.20a) and put it into hand, then advance to `idx + 1`. -/
  | learnStep (queue : Array PlayerId) (idx : Nat) (phase : Nat) (discardsBefore : Nat)
      (didLearn : Bool) (cause : EventCause) (chosenIds? : Option (Array ObjectId) := none)
  /-- Expert-Level Safe (PIP): controller chooses `lo..hi`, then `opponent` chooses `lo..hi`;
  reveal both and deliver `succeeded := (c1 == c2)`. -/
  | secretNumberMatchStep (opponent : PlayerId) (lo hi : Nat)
      (ctrlChoice? : Option Nat := none) (oppChoice? : Option Nat := none)
      (cause : EventCause)
  /-- Cait, Cage Brawler (PIP): controller and `opponent` each draw a card, then discard a card;
  deliver `succeeded := ctrlDiscarded && (oppMv?.all (ctrlMv ≥ ·))`. -/
  | drawThenDiscardCompareStep (controller opponent : PlayerId) (phase : Nat)
      (ctrlMv? : Option (Option Int) := none) (cause : EventCause)
      (chosen? : Option (Array ObjectId) := none)
  /-- Harold and Bob, First Numens (PIP): choose a legal host for `cardId` entering as an Aura
  with `mods.enterAsEnchant?`, then enter attached with `mods` and install `enchantRestrictionOverride?`. -/
  | enterAsEnchantStep (cardId : ObjectId) (dstP : PlayerId) (fromGyOrExile : Bool)
      (mods : MoveMods) (cause : EventCause) (chosen? : Option (Array ObjectId) := none)
  /-- Break Out: controller chooses whether to put matching revealed creature card(s) onto the
  battlefield (`some true`) with `sMods`, or into hand (`some false`) with `mods`. -/
  | optionalSplitDestChoice (splitIds mainIds : Array ObjectId)
      (sDest : DestZoneSpec) (sMods : MoveMods)
      (dest : DestZoneSpec) (mods : MoveMods) (cause : EventCause)
      (answer? : Option Bool := none)
  /-- Green Sun's Twilight (Ruling 15338): when X ≥ 5, controller chooses once whether to put
  both chosen cards onto the battlefield (`some true`) or into their hand (`some false`). -/
  | inspectAltDestChoice (chooser : PlayerId)
      (ownersLooked : Array (PlayerId × Array ObjectId)) (allHits : Array ObjectId)
      (filter : ObjectPred) (cnt : ExprCountRange)
      (dest : DestZoneSpec) (mods : MoveMods)
      (altDest : DestZoneSpec) (altMods : MoveMods)
      (secondTake : ObjectPred × ExprCountRange × DestZoneSpec × MoveMods)
      (rest : RestPlacement) (cause : EventCause) (revealTaken : Bool)
      (answer? : Option Bool := none)
      (requireAtLeastOne : Bool := false)
  /-- Intrude on the Mind (multiplayer, Ruling 11648): after controller splits cards into two piles,
  controller chooses which opponent chooses a pile. -/
  | chooseSplitPileChooser (pile1 pile2 : Array ObjectId)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
      (chosenOpp? : Option PlayerId := none) (faceDownPile2 : Bool := false)
  /-- Hostile Negotiations (Ruling 16172): after exiling two face-down piles, controller picks
  which pile to turn face up (`accept` = `pileA`, `decline` = `pileB`), then an opponent picks
  between the face-up pile and the face-down pile. -/
  | hostileNegotiationsTurnUp (pileA pileB : Array ObjectId) (chooserExpr : PlayerExpr)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
      (answer? : Option Bool := none)
  /-- Over the Top: move remaining revealed non-matching cards to `restDest` after simultaneous
  battlefield entry completes. -/
  | overTheTopRest (restPairs : Array (PlayerId × ObjectId)) (restDest : DestZoneSpec)
      (cause : EventCause)
  /-- Incinerator of the Guilty (Ruling 11656): optional `collect evidence X` (`X = 0..maxMv`,
  including `X = 0` which still emits `GameEvent.collectedEvidence`), then pick graveyard cards
  if `X > 0`, bind `ctx.chosenX`, and run `onYes` / `onNo`. -/
  | collectEvidenceXStep (payer : PlayerId) (onYes onNo : Instruction) (cause : EventCause)
      (chosenX? : Option (Option Nat) := none) (chosenIds? : Option (Array ObjectId) := none)
  /-- Twists and Turns (CR 614.1a / 701.44): perform remaining `scryRemaining` scry-1 replacements,
  then execute the replaced single explore for `explorerId` (or `explorerLki?`). -/
  | afterExploreScry (explorerId : ObjectId) (explorerLki? : Option EventObject)
      (scryRemaining : Nat) (cause : EventCause)
  /-- Contested Game Ball (2HG ruling 12669): after controller chooses which attacking teammate gains
  control of `objects`, install the Layer 2 control effect for `dur`. -/
  | gainControlChosenPlayer (objects : Array ObjectId) (dur : EffectDuration) (cause : EventCause)
      (chosen? : Option PlayerId := none)
  /-- CR 702.65a / 303.4f (Aura swap on unattached permanent): controller chose a player host for `handCardId`. -/
  | auraSwapAttachPlayer (srcId handCardId : ObjectId) (cause : EventCause)
      (chosen? : Option PlayerId := none)
  /-- CR 702.65a / 303.4f (Aura swap on unattached permanent): controller chose among permanent and player hosts. -/
  | auraSwapAttachAny (srcId handCardId : ObjectId) (objHosts : Array ObjectId) (plHosts : Array PlayerId)
      (cause : EventCause) (chosenIdx? : Option Nat := none)
  /-- Harsh Mercy: in APNAP order each player chooses a creature type, collecting all chosen types
  into `StepOutcome.chosenSubtypes`. -/
  | eachPlayerChoosesCreatureTypeStep (order : Array PlayerId) (idx : Nat)
      (chosen : Array CardSubtype) (cause : EventCause) (delivered? : Option CardSubtype := none)
  /-- Minds Aglow (Join forces): starting with controller in turn order, each player chooses an amount
  of generic mana to pay (0..available); sum X is delivered in `StepOutcome.chosenNumber`. -/
  | joinForcesPayManaStep (order : Array PlayerId) (idx : Nat) (totalPaid : Nat)
      (cause : EventCause) (chosenX? : Option (Option Nat) := none)
  /-- Guff Rewrites History (phase 1): each player in `order` exiles cards from top of library until
  a nonland card is exiled, then puts the rest on bottom in random order. -/
  | eachExileUntilNonlandLoop (order : Array PlayerId) (idx : Nat)
      (hits : Array (PlayerId × ObjectId)) (missed : Array ObjectId)
      (cause : EventCause) (pendingTop? : Option ObjectId := none)
  /-- Guff Rewrites History (phase 2): each player in `remaining` may cast their exiled nonland card
  without paying its mana cost. -/
  | eachExileUntilNonlandCastStep (remaining : Array (PlayerId × ObjectId)) (cause : EventCause)
  /-- Resolution choice of two distinct players: after choosing `first`, pick a distinct second player. -/
  | chooseSecondPlayerStep (first : PlayerId) (remaining : Array PlayerId) (cause : EventCause)
      (delivered? : Option PlayerId := none)
  /-- CR 121.6c (Jace, Mirror Mage ruling 14051): finalize `"draw a card and reveal it"` after a
  paused draw completes, revealing and binding drawn cards iff no replacement effect modified the draw. -/
  | afterDrawReveal (pids : Array PlayerId) (startIdx : Nat) (effCause : EventCause)
  /-- Multi-player / general `InspectSource.millCards` loop (e.g. Gyruda, Doom of Depths,
  MUL ruling 14792): mill remaining players in APNAP order, then apply `spec.action` to cards
  milled since `startEventIdx` that remain in public zones (graveyard or replacement exile). -/
  | afterMillInspect (remainingPlayers : Array PlayerId) (count : Nat)
      (startEventIdx : Nat) (spec : InspectLibrarySpec) (cause : EventCause)
  /-- Sin Prodder: ask each living opponent in turn order (starting with the one after you)
  whether to put `cardId` into `owner`'s graveyard; if accepted, put `cardId` into `owner`'s
  graveyard and immediately deal damage equal to its mana value to that opponent from
  `srcId?`/`srcSnap?` and stop (`pendingDamage?` keeps the damage step pause-safe across
  CR 616.1 graveyard replacements); if all decline, put `cardId` into `owner`'s hand. -/
  | sinProdderStep (srcId? : Option ObjectId) (srcSnap? : Option EventObject)
      (owner : PlayerId) (cardId : ObjectId) (opps : Array PlayerId) (idx : Nat)
      (cause : EventCause) (pendingDamage? : Option (PlayerId × Nat) := none)
      (answer? : Option Bool := none)
deriving Inhabited, BEq

/-- One suspended continuation frame inside the unified `Instruction` interpreter. -/
inductive InterpCont where
  /-- Resume after a `RandomRequest.chooseObject` completes with `chosenId?`
  (`none` when all candidate objects vanished before resolving). -/
  | afterRandomObject (action : RandomObjectAction) (chosenId? : Option ObjectId := none)
  /-- Remaining instructions in a `.seq` block starting at cursor `pc`. -/
  | seqRest (rest : Array Instruction) (pc : Nat := 0) (bumpEffectId : Bool := false)
  /-- Pause-safe CR 701.57a discover exile loop across CR 616.1 replacement pauses. -/
  | afterDiscoverLoop (p : PlayerId) (maxMv : Nat) (missed : Array ObjectId)
      (cause : EventCause) (pendingFromId? : Option ObjectId := none)
  /-- Post-cast fallback for CR 701.57a discover: put `hitId` into hand if still in exile,
  then put `missed` on the bottom of `p`'s library in a random order. -/
  | afterDiscoverCast (p : PlayerId) (hitId : ObjectId) (missed : Array ObjectId)
      (cause : EventCause) (maxMv : Nat := 0)
  /-- Close a `.bind v step body` scope once `step` completes: summarize events
  since `startEventIdx` filtered by `stepEffectId`, bind `v`, then run `body`. -/
  | bindClose (v : VarId) (startEventIdx : Nat) (stepEffectId : EffectId)
      (body : Instruction) (extraOverride? : Option StepOutcome := none)
  /-- Branch on whether the preceding step succeeded (via `summarizeStepOutcome` since
  `startEventIdx` filtered by `stepEffectId`) without introducing a synthetic `VarId` in `stepEnv`.
  When `bindVar?` is supplied and the step succeeded, binds the summarized `StepOutcome` to it. -/
  | ifStepSucceeded (startEventIdx : Nat) (stepEffectId : EffectId)
      (onTrue onFalse : Instruction) (bindVar? : Option VarId := none)
  /-- Prune moved IDs no longer in exile from `linkedExile` / `leaveTriggerExile` on `srcIds`
  after a `.linkedExile` move finishes (including across CR 616.1 replacement pauses). -/
  | unlinkExileAfterMove (srcIds : Array ObjectId) (movedIds : Array ObjectId)
  /-- Remaining players in `.forEach (.eachPlayer ..)` (APNAP order), bound to `v`. -/
  | forEachPlayerRest (v : VarId) (players : Array PlayerId) (body : Instruction)
  /-- Remaining objects in `.forEach (.eachObject ..)`, bound to `v`. -/
  | forEachObjectRest (v : VarId) (objects : Array ObjectId) (body : Instruction)
  /-- Remaining iterations in `.forEach (.repeatTimes ..)`. -/
  | repeatRest (remaining : Nat) (body : Instruction)
  /-- Run `onYes` or `onNo` after a `chooseBool` choice delivers `answer?` (`times` for repeatable payments).
  When `thenIfSucceeded?` is `some follow`, accepting wraps `onYes` with `.ifStepSucceeded` to run `follow`
  only if `onYes` actually succeeded. -/
  | onBoolChoice (onYes onNo : Instruction) (answer? : Option Bool := none) (times : Nat := 1)
      (thenIfSucceeded? : Option Instruction := none)
  /-- Run `branches[chosenIdx]` after a `chooseOption (.mode (.interp ..))` delivers `chosenIdx?`,
  optionally recording `GameEvent.triggerModeChosen` on `(srcId, lifetime)`. -/
  | chooseBranch (branches : Array Instruction) (isLibrary : Bool := false)
      (chosenIdx? : Option Nat := none) (recordUnused? : Option (ObjectId × Bool) := none)
  /-- Run `ifUnpaid` unless `payer` paid in `chooseBool` (incl. CR 800.4f departure). -/
  | unlessPays (payer : PlayerId) (ifUnpaid : Instruction) (paid? : Option Bool := none)
  /-- Whirlwind Denial: iterate `(controller, stackObjectId)` pairs in APNAP order asking each
  opponent whether to pay `cost` for each spell/ability they control, then counter all unpaid
  spells and abilities simultaneously in one batch (CR 101.4 / 701.6). -/
  | whirlwindDenialStep (cost : CostSpec) (remaining : Array (PlayerId × ObjectId))
      (unpaid : Array ObjectId) (current? : Option (PlayerId × ObjectId) := none)
      (paid? : Option Bool := none)
  /-- After an optional cost prompt resolves with `accepted?`, bind `cost.bindVar?` (if any) from
  events since `startEventIdx` and run `onYes` (optionally re-offering up to `maxExtra` more times) or `onNo`. -/
  | afterOptionalCost (who : PlayerExpr) (cost : CostSpec) (onYes onNo : Instruction)
      (startEventIdx : Nat) (maxExtra : Nat := 0) (accepted? : Option Bool := none) (paidTimes : Nat := 1)
  /-- Re-offer an `.optional` instruction up to `remaining` additional times after `onYes` finishes. -/
  | repeatOptional (who : PlayerExpr) (cost? : Option CostSpec) (onYes : Instruction)
      (remaining : Nat)
  /-- Handle object selection delivered by `ResolutionChoice.chooseObjects (.resumeInterp)`. -/
  | onObjectsChoice (action : InterpObjectsAction) (chosen? : Option (Array ObjectId) := none)
  /-- After controller picks an opponent to separate revealed cards into piles in multiplayer
  `.splitIntoPiles`, prompt that opponent via `ResolutionChoice.chooseObjects`. -/
  | afterChoosePileSplitter (pileChooser : PlayerId) (looked : Array ObjectId)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
      (chosenSplitter? : Option PlayerId := none)
  /-- After revealer picks an opponent in multiplayer `.outsideTheGame` (Extrapolate the Impossible),
  prompt that opponent to choose one of the two revealed cards. -/
  | afterChooseExtrapolateOpponent (revealer : PlayerId) (cardA cardB : ObjectId)
      (chosenOpponent? : Option PlayerId := none)
  /-- After `pileChooser` picks Pile 1 (`some true`) or Pile 2 (`some false`) via `chooseBool`,
  move the chosen pile to `chosenDest` and the other pile to `otherDest`. -/
  | afterSplitPilePick (pile1 pile2 : Array ObjectId)
      (chosenDest otherDest : DestZoneSpec) (cause : EventCause)
      (choosePile1? : Option Bool := none) (chooser? : Option PlayerId := none)
  /-- Run a second `takeMatching` pick over remaining looked-at cards (e.g. Wakanda Forever!),
  then place remaining cards according to `rest`. -/
  | afterInspectSecondTake (chooser : PlayerId) (ownersRem : Array (PlayerId × Array ObjectId))
      (filter : ObjectPred) (cnt : ExprCountRange) (dest : DestZoneSpec) (mods : MoveMods)
      (rest : RestPlacement) (cause : EventCause) (revealTaken : Bool := false)
      (requireAtLeastOne : Bool := false)
      (pendingFirstPicks : Array ObjectId := #[])
  /-- Unified APNAP simultaneous multi-player choice collector (CR 101.4 / 701.9b / 701.21). -/
  | collectPlayersChoice (mode : MultiPlayerCollectMode) (currentPlayer? : Option PlayerId)
      (rest : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
      (deliveredObjects? : Option (Array ObjectId) := none)
      (deliveredBool? : Option Bool := none)
  /-- Post-batch follow-up after `collectPlayersChoice` executes its simultaneous batch. -/
  | afterMultiPlayerBatch (kind : MultiPlayerAfterBatch)
  /-- Post-damage check recording `optionalOnceActed` if damage was actually dealt since `startIdx`. -/
  | afterSheHulkDamage (p : PlayerId) (startIdx : Nat) (sourceId : Option ObjectId := none)
  /-- Post-entry follow-up for a single permanent moved onto the battlefield.
  When `skipFinish` is true (used by daybound Nick Fury), `afterPermanentEnters`
  has already been handled by the caller so only `maybePromptTransformEntered` runs. -/
  | afterPutToBattlefield (fromId : ObjectId) (fromGyOrExile : Bool)
      (mods : MoveMods) (cause : EventCause) (skipFinish : Bool := false)
  /-- Post-exile follow-up for exile-and-return-immediately flicker effects. -/
  | afterExileReturnBriefly (dstP : PlayerId) (fromId : ObjectId) (cardName : String)
      (returnable : Bool) (cause : EventCause)
      (tapped : Bool := true) (mods : MoveMods := {})
  /-- Post-return follow-up for returning a permanent tapped and exiling it at end step. -/
  | afterReturnTappedEndStepExile (dstP : PlayerId) (fromId : ObjectId)
      (cardName : String) (cause : EventCause)
      (tapped : Bool := true) (mods : MoveMods := {})
  /-- Log `msg` if any counter kind on `targetId` increased over `before` (CR 122.1 / 614.6). -/
  | logIfCountersIncreased (targetId : ObjectId) (before : CounterBag) (msg : String)
  /-- Post-move log after Explore puts a revealed land into hand (CR 701.44a). -/
  | exploreAfterLandMove (controller : PlayerId) (cardId : ObjectId)
      (destOwner : PlayerId) (cardName : String)
  /-- Offer the Explore optional graveyard move after putting a +1/+1 counter (CR 701.44a). -/
  | exploreOfferGraveyard (controller : PlayerId) (cardId : ObjectId)
      (cause? : Option EventCause := none)
  /-- Remaining explores: `current? = some (oid, remRepeats)` finishes the
  current creature's remaining Topography-Tracker repeats before prompting the
  next controller in APNAP order to choose among `remainingPool` (CR 701.44 /
  CR 614.5 / LCC ruling 12416). -/
  | afterExploreLoop (current? : Option (ObjectId × Nat))
      (remainingPool : Array ObjectId) (cause : EventCause) (baseTimes : Nat := 1)
  /-- Remaining players in a multi-player interactive `.addMana` loop. -/
  | afterAddManaLoop (remainingPids : Array PlayerId) (out : ManaOutput)
      (mp : ManaProductionSpec) (cause : EventCause)
  /-- Remaining creatures in a multi-creature CR 701.50 Connive loop. -/
  | afterConniveLoop (remaining : Array (PlayerId × ObjectId)) (count : Nat := 1)
  /-- Remaining players in a multi-player CR 701.47 Amass loop. -/
  | afterAmassLoop (remainingPids : Array PlayerId) (subtype : CardSubtype) (n : Nat)
      (cause : EventCause)
  /-- Remaining players (and accumulated blighted creature IDs) in a pause-safe APNAP
  CR 701.68 Blight loop, ensuring later players still blight and `stepObjects` receives
  the blighted creatures after any counter-placement replacement or SBA pause. -/
  | afterBlightLoop (remainingPids : Array PlayerId) (n : Nat) (cause : EventCause)
      (blightedIds : Array ObjectId := #[])
  /-- Remaining players in a multi-player APNAP CR 701.22 Scry loop. -/
  | afterScryLoop (remainingPids : Array PlayerId) (n : Nat)
  /-- Remaining players in a multi-player APNAP CR 701.25 Surveil loop. -/
  | afterSurveilLoop (remainingPids : Array PlayerId) (n : Nat)
  /-- Remaining players in a multi-player APNAP CR 701.29 Fateseal loop. -/
  | afterFatesealLoop (remainingPids : Array PlayerId) (n : Nat)
  /-- Remaining players in a multi-player APNAP CR 701.34 Proliferate loop. -/
  | afterProliferateLoop (remainingPids : Array PlayerId) (times : Nat)
  /-- Remaining players in a multi-player APNAP CR 701.56a Time Travel loop. -/
  | afterTimeTravelLoop (remainingPids : Array PlayerId) (times : Nat)
  /-- Remaining players in a multi-player APNAP CR 701.57a Discover loop. -/
  | afterDiscoverPlayersLoop (remainingPids : Array PlayerId) (maxMv : Nat) (cause : EventCause)
  /-- Remaining players in a multi-player APNAP CR 705 coin-flip loop. -/
  | afterFlipCoinLoop (remainingPids : Array PlayerId) (onWin onLose : Instruction)
      (cause : EventCause) (count : Nat := 1) (uncalled : Bool := false)
  /-- Pause-safe loop for `InspectSource.exileUntilTotalMv` (e.g. Improvisation Capstone). -/
  | afterExileUntilTotalMv (player : PlayerId) (minTotalMv totalMv : Nat)
      (exiled : Array ObjectId) (action : InspectAction)
      (chooser? : Option PlayerId) (cause : EventCause)
      (pendingTop? : Option ObjectId := none)
  /-- Remaining players in a multi-player APNAP CR 706 die-roll loop. -/
  | afterRollDieLoop (remainingPids : Array PlayerId) (sides : Nat) (cause : EventCause)
      (count : Nat := 1)
  /-- Remaining spells in a pause-safe multi-spell `.counterStack` (`ifMatchingToBattlefield? = some pred`) loop. -/
  | afterCounterStackMatchingLoop (remainingIds : Array ObjectId)
      (exileInstead ifPermCastFree : Bool) (pred : ObjectPred) (cause : EventCause)
      (exilePermanentOnly : Bool := false)
  /-- Remaining players in a multi-player APNAP pause-safe `.conjure` loop. -/
  | afterConjureLoop (remainingPids : Array PlayerId) (cards : Array CardDef)
      (dest : DestZoneSpec) (tapped : Bool) (extraCounters : CounterBag)
      (attachHost? : Option ObjectId) (attachPl? : Option PlayerId)
      (shuffleAfter : Bool) (cause : EventCause)
  /-- Remaining players in a multi-player APNAP pause-safe CR 701.36a `.populate` loop. -/
  | afterPopulateLoop (remainingPids : Array PlayerId) (cause : EventCause)
  /-- Put non-matching revealed/looked-at cards into `restPlacement?` (or bottom/shuffle when `none`,
  and optionally apply Dack hits). -/
  | afterRevealUntil (p : PlayerId) (rest : Array ObjectId) (shuffle : Bool)
      (dackTargets : Array ObjectId) (cause : EventCause)
      (restPlacement? : Option RestPlacement := none)
  /-- Continue moving remaining cards from a distinct-name library search. -/
  | afterDistinctSearchMove (p : PlayerId) (remainingIds : Array ObjectId) (cause : EventCause)
  /-- Post-entry token modifiers (haste, sacrifice/exile at end step, counters, attach) for
  tokens created since `startEventIdx`. -/
  | afterTokensEnter (startEventIdx : Nat) (p : PlayerId) (mods : EnterMods) (cause : EventCause)
  /-- Remaining players in `execCreate` `.tokens` loop (preserving single interpreter stack
  across CR 616.1 replacement and entering-attack/copy-choice pauses). -/
  | afterCreateTokensLoop (remainingPids : Array PlayerId) (n : Nat) (spec : TokenSpec)
      (mods : EnterMods) (extraCounters : CounterBag) (copyEnv : StoredEvalEnv)
      (cause : EventCause)
  /-- Remaining objects in a multi-object zone move loop. -/
  | afterMoveLoop (remainingIds : Array ObjectId) (dest : DestZoneSpec)
      (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause)
      (discardChooser? : Option PlayerId := none)
      (suppressShuffle : Bool := false)
  /-- Remaining targets in a unified damage batch loop with optional slot
  re-legality checks, opponent-permanent filter, excess-damage tracking, and
  aggregated lifelink. -/
  | afterDamageBatch (remaining : Array (Option Nat × Target × Nat)) (srcName : String)
      (srcSnap? : Option EventObject) (startEventIdx : Nat) (cause : EventCause)
      (oppOnlyCtrl? : Option PlayerId := none)
      (logIllegalSlot : Bool := false)
      (trackExcess : Bool := false) (accumExcess : Nat := 0)
      (pendingExcess? : Option (ObjectId × Nat × Nat) := none)
  /-- Remaining targets in a multi-object `execCounterOp` loop with CR 800.4c pause handling. -/
  | afterCounterOpLoop (remainingIds : Array ObjectId) (mode : CounterModifyMode)
      (cause : EventCause) (distributeShares? : Option (Array Nat) := none)
  /-- Remaining targets in `execMoveZone` `copyAndCast` exile loop with CR 616.1 pause handling. -/
  | afterCopyAndCastExileLoop (remainingIds : Array ObjectId) (exiledIds : Array ObjectId)
      (gp : GrantPlayPermSpec) (cause : EventCause)
      (pendingFrom? : Option (ObjectId × String) := none)
  /-- Put remaining moved/doubled counters onto `targetId` after a `.moveAll`/`.moveOne`/`.double`
  removal or placement paused on CR 800.4c / 616.1 (CR 122.5). -/
  | afterMoveCountersPut (targetId : ObjectId) (remainingCounters : Array (CounterKind × Nat))
      (cause : EventCause)
  /-- Put remaining copied counters onto `targetId` after `.copyFromLki` paused on `sbaPaused`,
  then emit `logMsg` if any counter increased over `dstBefore`. -/
  | afterCopyCountersFromBag (targetId : ObjectId) (remainingCounters : Array (CounterKind × Nat))
      (dstBefore : CounterBag) (logMsg : String) (cause : EventCause)
  /-- Put remaining missing keyword counters from `otherId` onto `targetId` starting at
  `startSpecIdx` after `.copyMissingKeywords` paused on `sbaPaused`. -/
  | afterCopyMissingKeywords (targetId otherId : ObjectId) (startSpecIdx : Nat) (cause : EventCause)
  /-- Create and offer copies from `origIds` that arrived in exile after the
  exile batch has closed (CR 608.2c / 616.1 / 707.12). -/
  | afterCopyAndCastCopies (origIds : Array ObjectId) (gp : GrantPlayPermSpec) (cause : EventCause)
  /-- Return `fromId` from exile to the battlefield under `dstP`'s control after
  the exile step of an immediate return or return-then-exile-at-end-step paused
  on CR 616.1 replacement. -/
  | afterExileImmediateReturn (dstP : PlayerId) (fromId : ObjectId) (tapped : Bool)
      (mods : MoveMods) (exileAtEndStep : Bool) (cause : EventCause)
  /-- Finish enter mods, optional end-step exile delayed trigger, and ETB triggers
  after `putOntoBattlefield` in an immediate return paused on CR 616.1 replacement. -/
  | afterReturnImmediate (fromId : ObjectId) (mods : MoveMods) (exileAtEndStep : Bool)
      (cause : EventCause)
  /-- Generalized two-batch immediate-flicker exile stage (Batch 1). -/
  | afterImmediateFlickerExileLoop (remaining : Array ImmediateFlickerItem)
      (allItems : Array ImmediateFlickerItem) (mods : MoveMods)
      (exileAtEndStep briefLog : Bool) (cause : EventCause)
  /-- Start Batch 2 (return from exile) after Batch 1 of an immediate flicker closed. -/
  | afterImmediateFlickerStartReturn (allItems : Array ImmediateFlickerItem) (mods : MoveMods)
      (exileAtEndStep briefLog : Bool) (cause : EventCause)
  /-- Generalized two-batch immediate-flicker return stage (Batch 2). -/
  | afterImmediateFlickerReturnLoop (remaining : Array (ImmediateFlickerItem × ObjectId))
      (allReturned : Array (ImmediateFlickerItem × ObjectId)) (mods : MoveMods)
      (exileAtEndStep briefLog : Bool) (cause : EventCause)
      (preBattlefield : Option (Array GameObject) := none)
  /-- Post-return stage (Stage 3) after Batch 2 of an immediate flicker closed. -/
  | afterImmediateFlickerPostReturn (returned : Array (ImmediateFlickerItem × ObjectId))
      (mods : MoveMods) (exileAtEndStep briefLog : Bool) (cause : EventCause)
  /-- Resume `execInspectLibrary` `.revealUntil` (`exileWhileRevealing := true`)
  across CR 616.1 replacement pauses and multi-player APNAP iteration, tracking
  both matching hits and non-matching exiled cards before executing `action` and `rest`. -/
  | afterRevealUntilExileLoop (p : PlayerId) (remainingPids : Array PlayerId)
      (matchPred : ObjectPred) (limit : Nat)
      (hits missed : Array ObjectId)
      (done : Array (PlayerId × Array ObjectId × Array ObjectId))
      (action : InspectAction) (rest : RestPlacement) (chooser? : Option PlayerId)
      (cause : EventCause) (pendingTop? : Option ObjectId := none)
  /-- Deliver post-replacement battlefield-entry `StepOutcome` to an enclosing
  `.bindClose` once `.revealUntil` battlefield placement finishes resuming. -/
  | afterInspectBattlefieldMove (startEventIdx : Nat)
  /-- Finish post-exile metadata (`linkToSource`, `grantPlayPerm?`, exile log)
  after `moveOneObject` (`.exile`) pauses on CR 616.1 replacement. -/
  | afterExileMove (fromId : ObjectId) (cardName : String) (mods : MoveMods) (cause : EventCause)
  /-- Offer resolution-time casting/playing (`gp.castNow == true`) for `origIds`
  that arrived in exile after an exile move batch closes (CR 608.2g / 616.1). -/
  | afterExileCastNow (origIds : Array ObjectId) (gp : GrantPlayPermSpec) (cause : EventCause)
  /-- Complete `ownerChoosesTopBottom` library placement for `objectId` once the
  owner chooses top (`some 0`) or bottom (`some 1`). -/
  | afterLibraryTopBottom (objectId : ObjectId) (whose : DestOwnerSpec) (topPos : LibraryPosSpec)
      (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause) (chosenIdx? : Option Nat := none)
  /-- Complete optional `mayTransformOnEnter` after a `chooseBool` decision without
  clobbering `ctx.triggerSubjectId`. -/
  | afterMayTransform (objectId : ObjectId) (cause : EventCause) (answer? : Option Bool := none)
  /-- Pause-safe multi-object assimilation loop (CR 701.72a–b / 616.1). -/
  | afterAssimilateLoop (remainingIds : Array ObjectId) (linkToSource : Bool)
      (cause : EventCause) (pendingFrom? : Option (ObjectId × Bool) := none)
  /-- Resume after a `RandomRequest.chooseIndex` completes with `chosenIdx?`. -/
  | afterRandomIndex (action : RandomIndexAction) (chosenIdx? : Option Nat := none)
  /-- Evaluate `cond` after `step` bound `v`; if true (and `maxIter > 0`), repeat `step`
  (asking the controller whether to repeat when `optional` is true, e.g. Ad Nauseam). -/
  | repeatWhileCheck (v : VarId) (cond : Condition) (step : Instruction)
      (maxIter : Nat := 100) (optional : Bool := false)
  /-- CR 701.38 / Council's dilemma turn-order voting state (e.g. Expropriate, Fateful Tempest,
  Seize the Spotlight, Elrond of the White Council when `secret := true`, and *Truth or
  Consequences* when `deliverCounts := true`). Each entry in `remainingVoters` is
  `(voter, isOptionalExtra)` (CR 701.38c–d). -/
  | councilsDilemmaVote (v : VarId) (optA optB : String) (onA onB : Instruction)
      (currentVoter? : Option PlayerId) (remainingVoters : Array (PlayerId × Bool))
      (votesA votesB : Array PlayerId) (deliveredChoice? : Option Nat := none)
      (batched : Bool := false) (isVote : Bool := true) (majorityChoice : Bool := false)
      (secret : Bool := false) (currentOptional : Bool := false) (deliverCounts : Bool := false)
  /-- CR 701.38 / Will of the council permanent voting state (`Council's Judgment`, `Vault 11: Voter's Dilemma`).
  Each entry in `remainingVoters` is `(voter, isOptionalExtra)` (CR 701.38c–d). -/
  | willOfTheCouncilVote (candidates : Array ObjectId) (currentVoter? : Option PlayerId)
      (remainingVoters : Array (PlayerId × Bool)) (votes : Array (PlayerId × ObjectId))
      (cause : EventCause) (deliveredChoice? : Option ObjectId := none)
      (secret : Bool := false) (upToOne : Bool := false) (destroyInstead : Bool := false)
      (deliveredDeclined : Bool := false) (currentOptional : Bool := false)
      (dest? : Option DestZoneSpec := none)
  /-- CR 119.4 pay-any-amount-of-life choice continuation (e.g. Necrodominance). -/
  | payAnyLifeStep (payer : PlayerId) (onYes onNo : Instruction) (cause : EventCause)
      (chosenAmount? : Option Nat := none)
  /-- CR 107.14 / 118.3 pay-variable-player-counters choice continuation
  (e.g. Pia Nalaar, Rampaging Aetherhood, Territorial Aetherkite). -/
  | payPlayerCountersStep (payer : PlayerId) (kind : CounterKind) (minAmt : Nat)
      (onYes onNo : Instruction) (cause : EventCause) (chosenAmount? : Option Nat := none)
  /-- CR 107.3a / 608.2d optional pay `{X}` mana cost continuation (e.g. Tester of the Tangential). -/
  | payManaXStep (payer : PlayerId) (mc : ManaCost) (onYes onNo : Instruction) (cause : EventCause)
      (chosenX? : Option (Option Nat) := none)
  /-- Dance with Calamity: iterative "as many times as you choose, you may exile the top card of your library". -/
  | afterExileAsManyAsYouChoose (player : PlayerId) (exiled : Array ObjectId) (cause : EventCause)
      (pendingTop? : Option ObjectId := none) (deliveredBool? : Option Bool := none)
  /-- Abstract Performance: opponent chooses pile 0 (face-down) or pile 1 (face-up). -/
  | afterFaceDownFaceUpPileChoice (controller : PlayerId) (faceDownPile faceUpPile : Array ObjectId)
      (chosenDest : DestZoneSpec) (otherCastPerm : GrantPlayPermSpec) (otherRestDest : DestZoneSpec)
      (cause : EventCause) (chosenPile? : Option Nat := none)
  /-- Abstract Performance: after optional free cast from the unchosen pile, move remaining cards to `otherRestDest`. -/
  | afterAbstractPerformanceCast (otherPile : Array ObjectId) (otherRestDest : DestZoneSpec)
      (cause : EventCause)
  /-- Armored Skyhunter: after Equipment(s) enter via `takeMatching`, optionally attach to a matching creature. -/
  | afterInspectAttachEquipment (controller : PlayerId) (movedFromIds : Array ObjectId)
      (attachExpr : ObjectExpr) (cause : EventCause)
  /-- Plague of Vermin: starting with `order[0]`, each player may pay any amount of life;
  repeat in turn order until no one pays life in a full pass, then create that many
  `spec` tokens for each player simultaneously (CR 119.4 / 111). -/
  | repeatPayLifeTokensRound (spec : TokenSpec) (order : Array PlayerId) (idx : Nat)
      (paidThisRound : Bool) (totals : Array (PlayerId × Nat)) (cause : EventCause)
      (chosenAmount? : Option Nat := none)
  /-- Remaining players for Plague of Vermin simultaneous token creation after a CR 616.1 pause. -/
  | afterRepeatPayLifeTokens (spec : TokenSpec) (remaining : Array (PlayerId × Nat))
      (cause : EventCause)
  /-- Tempt with Vengeance / Tempt with Bunnies (TDC 6588–6589, BLC 9503/9667): ask each
  opponent in turn order whether to draw `drawCards` cards and create `count` tokens; then all
  accepting opponents draw & create simultaneously, and controller draws & creates for each
  accepting opponent. -/
  | temptingOfferTokensStep (count : Nat) (spec : TokenSpec) (mods : EnterMods)
      (extraCounters : CounterBag) (copyEnv : StoredEvalEnv)
      (opps : Array PlayerId) (idx : Nat) (accepted : Array PlayerId)
      (cause : EventCause) (answer? : Option Bool := none)
      (drawCards : Nat := 0)
  /-- Resume CR 702.24a cumulative upkeep after putting an age counter on `permId` (pause-safe
  across CR 616.1 counter replacements). -/
  | afterCumulativeUpkeepAgeCounter (permId : ObjectId) (unitCost : CostSpec) (cause : EventCause)
  /-- Resume `PlayerOp.discardHandThenDrawDelta` (Dark Deal) after simultaneous discard batch finishes. -/
  | afterDiscardHandBatch (pids : Array PlayerId) (delta : Int) (startEventIdx : Nat) (cause : EventCause)
  /-- Remaining APNAP draws for `PlayerOp.discardHandThenDrawDelta` (Dark Deal) after a pause. -/
  | afterDiscardHandDrawLoop (remaining : Array (PlayerId × Nat)) (cause : EventCause)
  /-- Memories Returning: after controller chooses an opponent for alternating sequential picks. -/
  | afterChooseSeqPickOpponent (chooser owner : PlayerId) (remaining : Array ObjectId)
      (picks : Array (DestZoneSpec × MoveMods)) (byChosenOpponent : Array Bool)
      (rest : RestPlacement) (cause : EventCause) (chosenOpp? : Option PlayerId := none)
  /-- CR 702.95a Soulbond: pair `aId` and `bId` if controller accepts and both are still legal. -/
  | afterSoulbondPair (aId bId : ObjectId) (cause : EventCause) (answer? : Option Bool := none)
  /-- Liliana of the Veil −6: sacrifice all permanents in `victim`'s chosen pile (0 = pile1, 1 = pile2). -/
  | afterLilianaChoosePile (victim : PlayerId) (pile1 pile2 : Array ObjectId) (cause : EventCause)
      (chosenPile? : Option Nat := none)
  /-- Vexing Devil: ask each opponent in `opps` in turn order whether to take `amount` damage from `src`;
  deliver `succeeded := anyAccepted` so `"If a player does, sacrifice this creature"` fires even if prevented. -/
  | vexingDevilStep (srcId? : Option ObjectId) (srcSnap? : Option EventObject) (amount : Nat)
      (opps : Array PlayerId) (idx : Nat) (anyAccepted : Bool) (cause : EventCause)
      (answer? : Option Bool := none)
  /-- Desecration Demon: ask each opponent in `opps` in turn order whether to sacrifice a permanent
  matching `pred` they control; deliver `succeeded := anySacrificed` after all opponents decide. -/
  | desecrationDemonStep (pred : ObjectPred) (opps : Array PlayerId) (idx : Nat)
      (anySacrificed : Bool) (cause : EventCause) (chosen? : Option (Array ObjectId) := none)
  /-- Killing Wave: in APNAP order, ask each creature's controller whether to pay `xLife` life (accumulating
  total paid per player against their current life total); then pay life and sacrifice all unpaid creatures simultaneously. -/
  | killingWaveStep (xLife : Nat) (entries : Array (PlayerId × ObjectId)) (idx : Nat)
      (paidByPlayer : Array (PlayerId × Nat)) (toSac : Array (PlayerId × ObjectId))
      (cause : EventCause) (answer? : Option Bool := none)
  /-- CR 702.35a Madness: if cast was declined or uncastable, put `cardId` from exile into `owner`'s graveyard. -/
  | afterMadnessCastDecline (cardId : ObjectId) (owner : PlayerId) (cause : EventCause)
  /-- CR 310.12a / 704.5x–y Siege Battle: set `battleId`'s protector to the chosen opponent. -/
  | afterSiegeProtectorChoice (battleId : ObjectId) (cause : EventCause)
      (chosen? : Option PlayerId := none)
  /-- Lim-Dûl's Vault loop continuation: after putting the looked-at cards on the bottom in chosen order,
  look at the new top `lookCount` cards and prompt again. -/
  | limDulsVaultLoop (player : PlayerId) (lookCount : Nat) (lifeCost : Nat) (cause : EventCause)
  /-- Lim-Dûl's Vault finish continuation: after shuffling the rest of the library, put `topIds`
  back on top of `player`'s library in any order. -/
  | limDulsVaultTop (player : PlayerId) (topIds : Array ObjectId) (cause : EventCause)
  /-- Extended interpreter continuation sub-frame (`InterpContExt`). -/
  | ext (sub : InterpContExt)
deriving Inhabited, BEq

/-- Complete resumable state of the unified `Instruction` interpreter. -/
structure InterpState where
  ctx : InterpCtx := {}
  queue : Array Instruction := #[]
  pc : Nat := 0
  stack : Array InterpCont := #[]
deriving Inhabited, BEq

/-- True when all instructions in `st.queue` starting at cursor `st.pc` have been consumed. -/
@[inline] def InterpState.isQueueEmpty (st : InterpState) : Bool :=
  st.pc ≥ st.queue.size

/-- Pre-batch game state snapshot shared across `CoreGameState` (`Game` /
`ProposalCheckpoint`), `EngineChange.pauseBatch`, and
`WorkStep.restorePausedBatch` for CR 603.10 look-back triggers.
`startIdx?` records the `Game.events` index where the snapshot was captured so
`EngineChange.pauseBatch` can reference that index without embedding board
arrays in `Game.events`. -/
structure OpenBatchSnapshot where
  objects : Array GameObject := #[]
  players : Array Player := #[]
  effects : Array (EffectId × ContinuousEffectSpec) := #[]
  pending : Pending := .none
  stack : Array StackEntry := #[]
  startIdx? : Option Nat := none
deriving Inhabited, BEq

end Mtg.Engine
