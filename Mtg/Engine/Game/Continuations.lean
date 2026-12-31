import Mtg.Engine.Game.Combat
import Mtg.Engine.Game.ManaAbilities
import Mtg.Engine.Game.Mulligans
import Mtg.Engine.Game.SpellResolution
import Mtg.Engine.Game.StateBasedActions

/-!
# Atomic WorkStep & PostStep Dispatch

Single-step executors (`stepPostStep`, `stepWorkStep`) for `TaskFrame.work`
frames popped by `Trampoline.runUntilIdleOrPrompt` (CR 616.1 / 704.5j / 800.4a).
-/

namespace Mtg.Engine
namespace Game

@[noinline] private def stepPostStepEntryAndDiscard (g : Game) (drain : TrampolineDrain)
    (step : PostStep) : Game :=
  match step with
  | .enteredBattlefieldPutRestBottomRandom p cardId rest cause =>
    let g :=
      match g.followMovedToZone? cardId (· == .battlefield) with
      | some entered => (g.logMsg s!"{g.name entered} enters the battlefield").afterPermanentEnters entered
      | none => g
    if rest.isEmpty then g
    else
      g.requestOrderInto rest (.library p)
        s!"{g.playerName p} puts the rest on the bottom of their library in a random order"
        (cause := cause)
  | .enteredBattlefieldSilent cardId isLand log? =>
    match g.followMovedToZone? cardId (· == .battlefield) with
    | some entered =>
      let g := match log? with | some msg => g.logMsg msg | none => g
      if isLand then g.afterLandEnters entered else g.afterPermanentEnters entered
    | none => g
  | .returnedBattlefieldEndStep cardId isLand
  | .returnedToBattlefield cardId isLand =>
    match g.followMovedToZone? cardId (· == .battlefield) with
    | some entered =>
      let g :=
        match step with
        | .returnedBattlefieldEndStep .. =>
          match entered.attachedTo.bind g.findObject? with
          | some host =>
            g.logMsg s!"{g.name entered} returns to the battlefield attached to {g.name host} (beginning of end step)"
          | none =>
            g.logMsg s!"{g.name entered} returns to the battlefield (beginning of end step)"
        | .returnedToBattlefield .. =>
          match entered.attachedTo.bind g.findObject? with
          | some host =>
            g.logMsg s!"{g.name entered} returns to the battlefield attached to {g.name host}"
          | none =>
            g.logMsg s!"{g.name entered} returns to the battlefield"
        | _ => g
      if isLand then g.afterLandEnters entered else g.afterPermanentEnters entered
    | none => g
  | .shuffleLibrary p =>
    g.requestShuffle p
  | .shuffleThenGainLife p life =>
    g.withContinuationFrame fun g =>
      (g.requestShuffle p (.gainLife p life)).continueIfShuffled
  | .discardCleanupIds p remainingIds justDiscarded =>
    let g :=
      match justDiscarded with
      | some (cid, owner) =>
        match g.followMovedToZone? cid (· == Zone.graveyard owner) with
        | some _ =>
          let name :=
            match g.findObject? cid with
            | some o => g.name o
            | none => ((g.lastKnownBefore? cid).map (fun (eo : EventObject) => eo.name)).getD "card"
          g.logMsg s!"{g.playerName p} discards {name} (cleanup)"
        | none => g
      | none => g
    g.discardCleanupIds p remainingIds
  | .beginDiscardCardsStep players =>
    g.beginDiscardCards players (resuming := g.thirstDiscardsLeft > 0 || g.discardBatch.isSome)
  | .continueAfterDiscardStep remaining samePlayer count =>
    g.continueAfterDiscard remaining (samePlayer := samePlayer) (count := count)
  | .closeDiscardBatchStep =>
    g.closeCurrentDiscardBatch
  | .logPutsIntoHand revealer fromId cardName =>
    if (g.followMovedToZone? fromId (· == .hand revealer)).isSome then
      g.logMsg s!"{g.playerName revealer} puts {cardName} into their hand"
    else g
  | .logInfluenceThenScryTwo sourceId beforeInfluence =>
    match g.findObject? sourceId with
    | some src =>
      if src.isOnBattlefield then
        let g :=
          if src.status.influence > beforeInfluence then
            g.logMsg s!"{g.name src} gets an influence counter"
          else g
        g.beginScry (g.you src) 2
      else g
    | none => g
  | .logCreatedTokensSummary controller startEventIdx =>
    g.logCreatedTokensSummary controller startEventIdx
  | .putRestOnBottomRandom p rest cause =>
    g.putRestOnBottomRandom p rest (cause := cause)
  | .continueOpeningBegin remainingIds exileOwner? =>
    g.continueOpeningBeginOrExileWith drain remainingIds exileOwner?
  | _ => g

@[noinline] private def promptTriggersNeedingTargetsLocal (g : Game) : Game :=
  if !g.over && g.pending == .none && g.continuations.isEmpty &&
      g.triggerNeedingTargets.isSome then
    g.promptTriggerTargetsIfNeeded
  else g

@[noinline] private def resumeChooseModeAfterLeaveStep (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) : Game :=
  if g.over then
    let g :=
      if g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
        (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
          (resumeContinuation := true) (alwaysGrantPriority := true)
      else g
    g.completeActiveResolutions
  else if !g.stillInGame p then
    if g.proposedSpell.any (·.caster == p) then
      promptTriggersNeedingTargetsLocal
        (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
    else g
  else
    match g.proposedSpell with
    | none => g
    | some prop =>
      if prop.caster != p then g
      else
        match prop.kind with
        | .activatedAbility =>
          if g.sourceStillPayable prop &&
              (g.findObject? prop.spellId).any (·.zone == .stack) &&
              prop.abilityModes.any (fun m => g.modeIsChoosable p m prop.sourceId) then
            g.change (.pending (.chooseMode p))
          else
            promptTriggersNeedingTargetsLocal
              (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
        | .spell =>
          match g.findObject? prop.spellId with
          | none =>
            promptTriggersNeedingTargetsLocal
              (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
          | some spell =>
            if spell.zone != .stack || !g.sourceStillPayable prop then
              promptTriggersNeedingTargetsLocal
                (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
            else
              let face := g.baseCard spell
              let effModes := g.evalSpellModes p spell
              let chosen := g.chosenModesOf spell
              let validChosen := chosen.filter (fun i =>
                effModes[i]?.any (fun m => g.modeIsChoosable p m (some spell.id)))
              let g :=
                if validChosen == chosen then g
                else if validChosen.isEmpty then
                  g.change (.stackEntry spell.id .clearChosenModes)
                else
                  g.record (GameEvent.announced g.turnNumber spell.id (modes := validChosen))
              let allowRepeat := face.modalSpec?.any (·.allowRepeat)
              let pawCostOf (idx : Nat) : Nat := (face.modalSpec?.bind (·.modePawprints[idx]?)).getD 1
              let pawSpent := validChosen.foldl (fun acc m => acc + pawCostOf m) 0
              let pawCanPick (i : Nat) : Bool :=
                match face.modalSpec?.bind (·.pawprintBudget?) with
                | none => true
                | some budget => pawSpent + pawCostOf i <= budget
              let more := (List.finRange effModes.size).any (fun i =>
                (allowRepeat || !validChosen.contains i.val) && pawCanPick i.val &&
                  g.modeIsChoosable p (effModes[i.val]'i.isLt) (some spell.id))
              let minModes := g.minModesFor p face
              let underBudget :=
                match face.modalSpec?.bind (·.pawprintBudget?) with
                | none => validChosen.size < g.maxModesFor p face
                | some budget => pawSpent < budget
              if underBudget && more then
                g.change (.pending (.chooseMode p))
              else if !validChosen.isEmpty && validChosen.size ≥ minModes then
                g.afterModesChosenWith drain p
              else if validChosen.isEmpty && minModes == 0 then
                g.change (.pending (.chooseMode p))
              else
                promptTriggersNeedingTargetsLocal
                  (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
        | .turnFaceUp | .unlockDoor _ =>
          if g.sourceStillPayable prop && (g.findObject? prop.spellId).any (·.isOnBattlefield) then g
          else
            promptTriggersNeedingTargetsLocal
              (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))

@[noinline] private def resumeChooseTargetsAfterLeaveStep (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) : Game :=
  let ownPropNeedsReverse :=
    g.proposedSpell.any (fun prop =>
      prop.caster == p &&
        (!g.stillInGame p || (g.findObject? prop.spellId).isNone || !g.sourceStillPayable prop))
  let g :=
    if ownPropNeedsReverse then
      (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
        (resumeContinuation := true) (alwaysGrantPriority := true)
    else g
  let pendingBlocksTargets :=
    match g.pending with
    | .none | .chooseTargets _ => false
    | _ => true
  if g.over then
    if ownPropNeedsReverse then g
    else g.afterTriggerTargetsChosenWith drain
  else if ownPropNeedsReverse && (pendingBlocksTargets || g.afterRandom != .none) then
    g
  else
    match g.objectAwaitingTargets with
    | none =>
      if ownPropNeedsReverse then
        promptTriggersNeedingTargetsLocal g
      else
        g.afterTriggerTargetsChosenWith drain
    | some obj =>
      let isPropSpell := g.proposedSpell.any (·.spellId == obj.id)
      let caster :=
        match g.proposedSpell with
        | some prop =>
          if prop.spellId == obj.id then prop.caster
          else (g.stack.find? (·.objectId == obj.id)).map (·.controller) |>.getD p
        | none =>
          (g.stack.find? (·.objectId == obj.id)).map (·.controller) |>.getD p
      if !g.stillInGame caster then
        if isPropSpell then
          promptTriggersNeedingTargetsLocal
            (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
        else
          (g.ceaseToExist obj.id (cause := some (.gameRule .triggeredAbility))).afterTriggerTargetsChosenWith drain
      else
        let hasLegal := !(g.legalProposedTargets caster obj).isEmpty
        let allowZero :=
          (g.targetSpecOf obj).allowsZero ||
          match obj.triggeredAbility with
          | some ab => ab.allowsZeroTargets || obj.abilityEffect.any (·.allowsZeroTargets)
          | none =>
            match g.currentSpellEffect obj with
            | some e => e.allowsZeroTargets
            | none => obj.abilityEffect.any (·.allowsZeroTargets)
        let canDeclineOrPick :=
          hasLegal || g.canSkipCurrentOptionalSlot obj || g.canFinishOptionalTargets obj || allowZero
        if canDeclineOrPick then
          if g.pending == .chooseTargets caster then g
          else g.change (.pending (.chooseTargets caster))
        else if isPropSpell then
          promptTriggersNeedingTargetsLocal
            (g.reverseProposedSpellWith drain (resumeContinuation := true)
              (extraLog := some s!"{g.name obj} has no legal target and can't be cast")
              (alwaysGrantPriority := true))
        else
          let objName := g.name obj
          let g := g.ceaseToExist obj.id (cause := some (.gameRule .triggeredAbility))
            |>.logMsg s!"{objName}'s triggered ability has no legal target and is removed from the stack (CR 603.3d)"
          g.afterTriggerTargetsChosenWith drain

@[noinline] private def resumeTriggerModesAfterLeaveStep (g : Game) (p : PlayerId)
    (objectId : ObjectId) (minTotal maxTotal : Nat) (chosen : Array Nat) : Game :=
  let finishMode (g1 : Game) : Game := g1.ensureControlOwner g1.activePlayer
  if g.over || !g.stillInGame p then finishMode g
  else
    match g.findObject? objectId with
    | none => finishMode g
    | some obj =>
      if obj.zone != .stack then finishMode g
      else
        let modes := g.triggerModesOf obj
        let validChosen := chosen.filter (fun i =>
          modes[i]?.any (g.triggerModeChoosable p obj))
        let maxEff := Nat.min maxTotal modes.size
        let avail : Array Nat := ((List.range modes.size).filter fun i =>
          !validChosen.contains i && (modes[i]?.any (g.triggerModeChoosable p obj))).toArray
        if validChosen.size + avail.size < minTotal || maxEff < minTotal then
          let objName := g.name obj
          finishMode (g.ceaseToExist obj.id (cause := some (.gameRule .noLegalMode))
            |>.logMsg s!"{objName}'s triggered ability has too few legal modes and is removed from the stack (CR 603.3c)")
        else if validChosen.size < maxEff && !avail.isEmpty then
          g.change (.pending (.resolutionChoice p (.chooseOption (.mode
            (.stackTrigger obj.id minTotal maxEff validChosen) avail
            (ModeChoiceTarget.triggerModePrompt minTotal maxEff validChosen.size)))))
        else if validChosen.isEmpty then
          let noop : Effect := { body := .noop }
          let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := #[]))
          let g := g.changes #[
            .object obj.id (.abilityEffect (some noop)),
            .stackEntry obj.id (.targetsAnnounced true)]
          finishMode g
        else
          let sorted := validChosen.qsort (· < ·)
          let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
          let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := some obj.id))
          let distinctTgts :=
            (obj.triggeredAbility.bind (·.modalSpec?) |>.orElse (fun _ => obj.abilityEffect.bind (·.modalSpec?))).any
              (·.distinctTargetsAcrossModes)
          match combineTriggerModes (modes.map (fun m => g.expandEachOpponentEffect p m (some obj.id) (sourceId := obj.sourceId))) sorted (distinctTargets := distinctTgts) with
          | none => finishMode g
          | some eff =>
            let g := g.changeObject obj.id (.abilityEffect (some eff))
            let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
            finishMode g

@[noinline] private def stepPostStepLeaveResume (g : Game) (drain : TrampolineDrain)
    (step : PostStep) : Game :=
  match step with
  | .resumeChooseModeAfterLeave p =>
    resumeChooseModeAfterLeaveStep g drain p
  | .resumeChooseTargetsAfterLeave p =>
    resumeChooseTargetsAfterLeaveStep g drain p
  | .resumeTriggerModesAfterLeave p objectId minTotal maxTotal chosen =>
    resumeTriggerModesAfterLeaveStep g p objectId minTotal maxTotal chosen
  | .resumeProposalCostAfterLeave p savedP =>
    if g.proposalCostPromptStillPayable p savedP then
      g.change (.pending savedP)
    else if g.proposedSpell.any (·.caster == p) then
      promptTriggersNeedingTargetsLocal
        (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
    else if g.over then
      g.completeActiveResolutions
    else g
  | .resumeAdditionalSacrificeAfterLeave p =>
    if g.over then
      g.completeActiveResolutions
    else if let some prop := g.proposedSpell then
      if prop.caster == p && g.stillInGame p then
        g.advanceProposalWindowWith drain .afterAdditionalCost
      else g
    else g
  | .resumeAssistPlayerAfterLeave p =>
    if g.over then
      g.completeActiveResolutions
    else if let some prop := g.proposedSpell then
      if prop.caster == p && g.stillInGame p then
        g.advanceProposalWindowWith drain .afterPhyrexian
      else g
    else g
  | .resumeAssistPayAfterLeave p =>
    if g.over then
      g.completeActiveResolutions
    else if let some prop := g.proposedSpell then
      if prop.caster == p && g.stillInGame p then
        let g :=
          match g.payAndFinishProposedSpellWith drain prop (alwaysGrantPriorityOnReverse := true) with
          | .ok g' => g'
          | .error _ =>
            g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true)
        promptTriggersNeedingTargetsLocal g
      else g
    else g
  | .reverseProposalAfterLeave p extraLog? =>
    if g.over then
      let g :=
        if g.proposedSpell.any (fun prop =>
            !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
          (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
            (resumeContinuation := true) (alwaysGrantPriority := true)
        else g
      g.completeActiveResolutions
    else if g.proposedSpell.any (·.caster == p) then
      promptTriggersNeedingTargetsLocal
        ((if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
          (resumeContinuation := true) (extraLog := extraLog?) (alwaysGrantPriority := true))
    else g
  | _ => g

@[noinline] private def stepPostStepExileAndLogs (g : Game) (step : PostStep) : Game :=
  match step with
  | .grantAdventureExilePermission controller cardId cause =>
    match g.followMovedToZone? cardId (· == .exile) with
    | some o =>
      if !g.stillInGame controller then
        g.logMsg s!"{g.name o} is exiled"
      else
        (g.createEffect (.playPermission o.id { player := controller, fromAdventure := true, landsAllowed := true }) (cause := cause))
          |>.logMsg s!"{g.name o} is exiled. {g.playerName controller} may cast it for as long as it remains exiled (CR 716.3d)"
    | none => g
  | .finishExileUntilSourceLeaves sourceId fromId =>
    g.finishExileUntilSourceLeaves sourceId fromId
  | .finishExileUntilNextEndStep controller fromId cause tapped underController tappedIfPred? enterCounters ifEnteredUnderYourControl? enterTransformed enterCountersIf =>
    g.finishExileUntilNextEndStep controller fromId cause tapped underController tappedIfPred? enterCounters ifEnteredUnderYourControl? enterTransformed enterCountersIf
  | .finishExileUntilNextEndStepUnlessPays controller fromId cost cause tapped underController =>
    g.finishExileUntilNextEndStepUnlessPays controller fromId cost cause tapped underController
  | .logGiftTreasureGiven recipient =>
    if g.stillInGame recipient then g.logMsg s!"{g.playerName recipient} is given a Treasure (gift)" else g
  | .resolveCascadeLoop p maxMv cause exiled pendingFromId =>
    g.resolveCascadeLoop p maxMv cause exiled pendingFromId
  | .finishAvernaCascadeLand p maxMv cause castCard? others =>
    g.finishAvernaCascadeLand p maxMv cause castCard? others
  | .exileUntilInstantOrSorceryLoop victim controller cause others pendingFromId =>
    g.exileUntilInstantOrSorceryLoop victim controller cause others pendingFromId
  | .logExiledIfInExile fromId msg =>
    if (g.followMovedToZone? fromId (· == .exile)).isSome then g.logMsg msg else g
  | .finishWarpExile fromId owner name cause =>
    g.finishWarpExile fromId owner name cause
  | .recordCostSacrificedPower abilityId fromId pw =>
    if !(g.findObject? fromId).any (·.isOnBattlefield) then
      match abilityId with
      | some aid =>
        if (g.findObject? aid).isSome then
          g.setStackEntryLastKnown aid (lastKnownPower := some pw)
        else g
      | none => g
    else g
  | .logReturnedToHand fromId to cardName =>
    if (g.followMovedToZone? fromId (· == .hand to)).isSome then
      g.logMsg s!"{cardName} is returned to {g.playerName to}'s hand"
    else g
  | .finishBounceCost p spellId choice label cause =>
    let g := g.record (GameEvent.announced g.turnNumber spellId
      (costs := #[choice]) (cause := cause))
    g.logMsg s!"{g.playerName p} pays a {label} cost"
  | .finishMoveToOwnerGraveyardLog fromId fromZone owner cardName reason verb =>
    g.finishMoveToOwnerGraveyardLog fromId fromZone owner cardName reason verb
  | .finishSurveilHandMove p fromId cardName remainingGy cause =>
    let g :=
      if (g.followMovedToZone? fromId (· == .hand p)).isSome then
        g.logMsg s!"{g.playerName p} puts {cardName} into their hand"
      else g
    g.surveilMoveLoop p remainingGy cause
  | .logPutOnOwnerLibrary fromId owner cardName top msgOverride =>
    if (g.followMovedToZone? fromId (· == .library owner)).isSome then
      let side := if top then "top" else "bottom"
      g.logMsg (msgOverride.getD s!"{g.playerName owner} puts {cardName} on the {side} of their library")
    else g
  | .finishZemoBoastExileLogs p sourceId preIds =>
    let g := if g.proposedSpell.isSome then g.changeProposal (.choiceCostPaid true) else g
    let exiledCount := (preIds.filter (fun id => (g.followMovedToZone? id (· == .exile)).isSome)).size
    let g :=
      if exiledCount > 0 then
        g.logMsg s!"{g.playerName p} exiles {exiledCount} card(s) from their graveyard"
      else g
    if g.proposedSpell.isSome then g
    else
      match g.findObject? sourceId with
      | some src => g.logMsg s!"{g.name src}'s boast ability is activated"
      | none => g
  | _ => g

@[noinline] private def stepPostStepMisc (g : Game) (drain : TrampolineDrain)
    (step : PostStep) : Game :=
  match step with
  | .runAfterRandom after =>
    g.runInGameAfterRandomWith drain after (guardDeparted := true)
  | .finishEndCombatPhase rem actor cause stage =>
    g.endCombatPhaseContinue rem actor cause stage
  | .finishEndTurn rem actor cause stage =>
    g.endTurnContinue rem actor cause stage
  | .turnPermanentsFaceUp actor remainingIds cause =>
    g.turnPermanentsFaceUp actor remainingIds cause
  | .transformPermanents actor remainingIds cause =>
    g.transformPermanents actor remainingIds cause
  | .markNonManaCostPaid =>
    if g.proposedSpell.isSome then g.changeProposal (.choiceCostPaid true) else g
  | .moveIdsInOrderLoop ids dest log cause placedCount prevMoved extraPlaced =>
    g.moveIdsInOrderLoop ids dest log cause placedCount prevMoved extraPlaced
  | .millOpponentsOnly opponents n cause =>
    g.millOpponentsOnly opponents n cause
  | .gainLifePlayer p amount cause =>
    g.gainLife p amount (cause := cause)
  | .drawCardsPlayer p amount cause =>
    g.draw p amount (cause := cause)
  | .exileOpponentLibrariesLoop remainingOpps curOpp curIds movedAnyForCur pendingId keepCount faceDown =>
    g.exileOpponentLibrariesLoop remainingOpps curOpp curIds movedAnyForCur pendingId keepCount faceDown
  | .logDiscardIfInGraveyard cardId owner msg =>
    if (g.followMovedToZone? cardId (· == .graveyard owner)).isSome then g.logMsg msg else g
  | .applyRiddlesToHandLoop p remainingHand toGy =>
    g.applyRiddlesToHandLoop p remainingHand toGy
  | .logIfCountersIncreased targetId before msg =>
    g.logIfCountersIncreased targetId before msg
  | .afterTriggerTargetsChosen =>
    g.afterTriggerTargetsChosenWith drain
  | .finishAbilityResolution snap controller sourceId sagaChapter ab? alreadyResolved =>
    g.finishAbilityResolutionTail snap controller sourceId sagaChapter ab? alreadyResolved
  | .finishInspectLibraryRest p restSpec rest cause =>
    g.finishInspectLibraryRest p restSpec rest cause
  | .fightCreatures srcId destId cause =>
    match g.findObject? srcId, g.findObject? destId with
    | some src, some dest => g.fightCreatures src dest (cause := cause)
    | _, _ => g
  | .continueDrawUpTo maxCards remaining cause prompt =>
    if g.over then g
    else
      let livingRem := remaining.filter g.stillInGame
      match livingRem[0]? with
      | some nextP =>
        g.beginResolutionChoice nextP
          (.chooseOption (.drawUpTo maxCards (livingRem.extract 1 livingRem.size) cause prompt))
      | none => g
  | .advanceProposalAfterOffering =>
    let g :=
      match g.proposedSpell with
      | some prop =>
        match g.findObject? prop.spellId with
        | some sp =>
          let (_, newCost) := prop.effectiveFaceAndCost g sp
          g.changeProposal (.cost newCost)
        | none => g
      | none => g
    g.advanceProposalWindowWith drain .afterAdditionalCost
  | _ => g

/-- Execute a deferred `PostStep` continuation after a CR 616.1
`Pending.chooseReplacement` pause finishes. -/
partial def stepPostStepWith (g : Game) (drain : TrampolineDrain) (step : PostStep) : Game :=
  match step with
  | .enteredBattlefieldPutRestBottomRandom .. | .enteredBattlefieldSilent ..
  | .returnedBattlefieldEndStep .. | .returnedToBattlefield .. | .shuffleLibrary .. | .shuffleThenGainLife ..
  | .discardCleanupIds .. | .beginDiscardCardsStep .. | .continueAfterDiscardStep ..
  | .closeDiscardBatchStep | .logPutsIntoHand .. | .logInfluenceThenScryTwo ..
  | .logCreatedTokensSummary .. | .putRestOnBottomRandom .. | .continueOpeningBegin .. =>
    stepPostStepEntryAndDiscard g drain step
  | .resumeChooseModeAfterLeave .. | .resumeChooseTargetsAfterLeave ..
  | .resumeTriggerModesAfterLeave .. | .resumeProposalCostAfterLeave ..
  | .resumeAdditionalSacrificeAfterLeave .. | .resumeAssistPlayerAfterLeave ..
  | .resumeAssistPayAfterLeave .. | .reverseProposalAfterLeave .. =>
    stepPostStepLeaveResume g drain step
  | .grantAdventureExilePermission .. | .finishExileUntilSourceLeaves ..
  | .finishExileUntilNextEndStep .. | .finishExileUntilNextEndStepUnlessPays ..
  | .logGiftTreasureGiven ..
  | .resolveCascadeLoop .. | .finishAvernaCascadeLand .. | .exileUntilInstantOrSorceryLoop ..
  | .logExiledIfInExile .. | .finishWarpExile .. | .recordCostSacrificedPower .. | .logReturnedToHand ..
  | .finishBounceCost .. | .finishMoveToOwnerGraveyardLog ..
  | .finishSurveilHandMove .. | .logPutOnOwnerLibrary .. | .finishZemoBoastExileLogs .. =>
    stepPostStepExileAndLogs g step
  | _ =>
    stepPostStepMisc g drain step

/-- Restore a saved `Pending` decision (and optional deferred aborted-proposal
rewind) once a departure or replacement pause completes (CR 616.1 / 734.1 /
800.4a). Uses `Game.tasks` and delimited `.proposalScope` frames directly. -/
private def stepRestorePending (g : Game) (drain : TrampolineDrain) (p : Pending)
    (promptLog : Option String) (departed : Array PlayerId)
    (rewindProposal : Bool) : Game :=
  let g := g.popEmptyTopContinuationFrames
  let shouldSplitBatch : Bool :=
    g.openBatchAwaitedPausePrompt &&
      if rewindProposal then !g.isPreProposalCheckpointBatch && !g.batchPausePromptValid p
      else g.pending == .none && g.batchPausePromptGoneOrInvalid p
  let splitResult? : Option Game :=
    if !shouldSplitBatch then none
    else
      match g.currentBatch with
      | some (curBid, _) =>
        (g.indexBelowCloseBatch? curBid).map fun idx =>
          g.change (.insertTask idx (.work (.restorePending p promptLog departed rewindProposal)))
      | none => none
  match splitResult? with
  | some gSplit => gSplit
  | none =>
  let validReplForDefer := rewindProposal && g.batchPausePromptValid p
  let (g, p, earlyReturn) : Game × Pending × Bool :=
    if validReplForDefer then
      (g.insertRestoreAfterOpenBatch (.work (.restorePending .none none departed true)), p, false)
    else if rewindProposal then
      let g := g.rewindAbortedProposalOnLeaveWith drain departed
      let g := g.popEmptyTopContinuationFrames
      if g.sbaPaused then
        let g := if p != .none then g.chainWork (.restorePending p promptLog departed false) else g
        (g, .none, true)
      else
        let savedIn? := if p == .none then none else some p
        let (g', savedOut?) := g.stashPostRewindPending savedIn? departed
        (g', savedOut?.getD Pending.none, false)
    else
      (g, p, false)
  if earlyReturn then g
  else
  let openPromptWith (g : Game) (p' : Pending) : Game :=
    let g :=
      if g.continuations.isEmpty &&
          (match p' with | .resolutionChoice .. | .chooseReplacement .. => true | _ => false) then
        g.change (.pushContinuationFrame {})
      else g
    let g := g.change (.pending p')
    match promptLog with
    | some msg => g.logMsg msg
    | none => g
  let openPrompt (g : Game) : Game := openPromptWith g p
  let reverseIfProposed (g : Game) : Game :=
    if g.proposedSpell.isSome then
      g.reverseProposedSpellWith drain (resumeContinuation := true)
    else g
  match p with
  | .none => g
  | .resolutionChoice caster (.payProposalCost ..) =>
    if g.proposalCostPromptStillPayable caster p then openPrompt g
    else reverseIfProposed g
  | .activateManaAbilities caster | .chooseX caster
  | .chooseAdditionalCost caster | .chooseAlternativeCast caster _
  | .chooseKicker caster | .chooseRepeatableCost caster _
  | .chooseGift caster | .chooseTeamwork caster =>
    if !g.over && g.stillInGame caster &&
        g.proposedSpell.any (fun prop =>
          prop.caster == caster &&
            (g.findObject? prop.spellId).any (fun o =>
              if prop.kind.isSpecialAction then o.isOnBattlefield else o.zone == .stack) &&
            g.sourceStillPayable prop) then
      openPrompt g
    else
      reverseIfProposed g
  | .chooseLegend q name ids =>
    let liveIds := g.validLegendChoiceIds q name ids
    if !g.stillInGame q || liveIds.size < 2 then g
    else openPromptWith g (.chooseLegend q name liveIds)
  | .chooseReplacement q choices =>
    if g.replacementChoiceValid q choices then openPrompt g
    else g
  | .assignCombatDamage q forAttackers =>
    let cleanAsgns := g.pendingBlockerAssignments.filter fun a =>
      (g.findObject? a.source).any (·.isOnBattlefield) &&
        a.toCreatures.all (fun (tid, _) => (g.findObject? tid).any (·.isOnBattlefield))
    let g :=
      if cleanAsgns != g.pendingBlockerAssignments then
        g.change (.pendingBlockerAssignments cleanAsgns)
      else g
    let already := cleanAsgns.map (·.source)
    let playerStillNeeds (r : PlayerId) : Bool :=
      (g.creaturesAssigningCombatDamage forAttackers).any fun o =>
        (if forAttackers then g.isOnActiveTeam r && (g.controllerOf o).any g.isOnActiveTeam
         else g.controlledBy o r) &&
          !already.contains o.id &&
          (g.legalCombatDamageRecipients o forAttackers).size ≥ 2 &&
          g.combatDamageAmount o > 0
    if g.stillInGame q && playerStillNeeds q then
      openPrompt g
    else if forAttackers then
      if !g.stillInGame q then
        let nextAtk? := (g.teamMembers q).find? (fun r =>
          r != q && g.stillInGame r && playerStillNeeds r)
        match nextAtk? with
        | some nextAtk =>
          openPromptWith (g.logMsg s!"{g.playerName nextAtk} assigns combat damage (CR 800.4h)")
            (.assignCombatDamage nextAtk true)
        | none =>
          let g :=
            g.changes
              ((if g.pending == .none then #[] else #[EngineChange.pending .none]) ++
               #[EngineChange.pendingBlockerAssignments #[]])
          g.logMsg "no active player assigns combat damage (CR 800.4j)"
      else
        if g.pending == .none then g else g.change (.pending .none)
    else
      let nextP? := g.apnapPlayers.find? fun r =>
        r != q && !g.isOnActiveTeam r && g.stillInGame r && playerStillNeeds r
      match nextP? with
      | some nextP =>
        openPromptWith (g.logMsg s!"{g.playerName nextP} assigns combat damage (CR 800.4h)")
          (.assignCombatDamage nextP false)
      | none =>
        if g.pending == .none then g else g.change (.pending .none)
  | _ =>
    let promptSeat? : Option PlayerId :=
      match p with
      | .declareAttackers => some g.activePlayer
      | .declareBlockers => some g.currentBlockersPlayer
      | .resolveRandom (.chooseObject _) | .resolveRandom (.chooseIndex _) =>
        if g.pregameRandom == .none then
          g.afterRandom.player?.orElse (fun _ => g.currentResolvingContext?.bind Prod.snd)
        else p.promptPlayer?
      | _ => p.promptPlayer?
    let effectiveDeparted :=
      match promptSeat? with
      | some q =>
        if !g.stillInGame q then #[q] ++ departed.filter (· != q)
        else departed
      | none => departed
    if effectiveDeparted.isEmpty then
      match p with
      | .resolveRandom (.chooseObject ids) =>
        if ids.any (fun id => (g.findObject? id).isNone) then
          let liveIds := ids.filter (fun id => (g.findObject? id).isSome)
          if g.afterRandom.player?.any (fun r => !g.stillInGame r) then
            g.changes #[.afterRandom .none, .stashedCause none]
          else if liveIds.isEmpty then
            match g.afterRandom with
            | .chooseRandomTriggerTarget _ tid none =>
              let g := g.changes #[.afterRandom .none, .stashedCause none]
              let g :=
                match g.findObject? tid with
                | some obj =>
                  if obj.zone == Zone.stack then
                    let objName := g.name obj
                    (g.ceaseToExist tid (cause := some (.gameRule .triggeredAbility)))
                      |>.logMsg s!"{objName}'s triggered ability has no legal target and is removed from the stack (CR 603.3d)"
                  else g
                | none => g
              g.afterTriggerTargetsChosenWith drain
            | _ =>
              let g := g.change (.afterRandom .none)
              match g.tasks.back? with
              | some (.interp st) =>
                if st.stack.back?.any (fun | .afterRandomObject .. => true | _ => false) then
                  drain g (g.tasks.size - 1)
                else g.change (.stashedCause none)
              | _ => g.change (.stashedCause none)
          else if h1 : liveIds.size = 1 then
            g.autoResolveSingleChooseObjectCoreWith drain (liveIds[0]'(by omega))
          else
            openPromptWith g (.resolveRandom (.chooseObject liveIds))
        else
          openPrompt g
      | _ => openPrompt g
    else
      let (g, nextP) := effectiveDeparted.foldl (fun (g, curP) dep =>
        if curP == .none then (g, .none)
        else g.redirectPendingAfterLeaveWith drain dep (pending := curP)) (g, p)
      if nextP != .none then
        openPromptWith g nextP
      else g

@[noinline] private def stepWorkStepDamageMove (g : Game) (drain : TrampolineDrain)
    (step : WorkStep) : Game :=
  match step with
  | .shuffleThen p onDone =>
    g.shuffleThen p onDone
  | .dealDamageToPlayer p n source unpreventable cause suppressLifelink reflectedFrom =>
    let srcObj := g.damageSourceObjFromSnapshot? source
    g.dealDamageToPlayer p (Int.ofNat n) (preventable := !unpreventable)
      (source := srcObj) (sourceSnap := source) (cause := cause)
      (suppressLifelink := suppressLifelink) (reflectedFrom := reflectedFrom)
  | .dealDamageToPlayers players n source cause startEventIdx suppressLifelink =>
    let srcObj := g.damageSourceObjFromSnapshot? source
    g.dealDamageToPlayers players (Int.ofNat n) (source := srcObj) (sourceSnap := source)
      (cause := cause) (startEventIdx := startEventIdx) (suppressLifelink := suppressLifelink)
  | .dealDamageFrom sourceName source targetId n deathtouch cause suppressLifelink =>
    match g.findObject? targetId with
    | some tgt =>
      if tgt.isOnBattlefield then
        let srcObj? := g.damageSourceObjFromSnapshot? source
        g.dealDamageFrom sourceName tgt (Int.ofNat n) (deathtouch := deathtouch)
          (source := srcObj?) (sourceSnap := source) (cause := cause)
          (suppressLifelink := suppressLifelink)
      else g
    | none => g
  | .dealFightDamage sourceId targetId cause amount =>
    match g.findObject? sourceId, g.findObject? targetId with
    | some src, some dest =>
      if src.isOnBattlefield && dest.isOnBattlefield && g.isCreature src && g.isCreature dest then
        g.dealFightDamage src dest (cause := cause) (amount := amount)
      else g
    | _, _ => g
  | .dealDamageToPermanent targetId n source cause suppressLifelink =>
    match g.findObject? targetId with
    | some tgt =>
      g.dealDamageToPermanent tgt (Int.ofNat n) (source := source) (cause := cause)
        (suppressLifelink := suppressLifelink)
    | none => g
  | .markDamageOn targetId n msg deathtouch source combat unpreventable cause skipReplace applied =>
    match g.findObject? targetId with
    | some tgt =>
      let srcObj := g.damageSourceObjFromSnapshot? source
      g.markDamageOn tgt (Int.ofNat n) msg (deathtouch := deathtouch) (combat := combat)
        (source := source) (sourceObj := srcObj) (applied := applied) (unpreventable := unpreventable)
        (cause := cause) (skipReplace := skipReplace)
    | none => g
  | .applyLifelinkSince startIdx srcId? srcSnap? cause clampedLossEvIdx? =>
    let amt := g.dealtDamageAmountSince startIdx (combat := false) (srcId? := srcId?)
    let g :=
      if amt == 0 then g
      else
        match g.lifelinkControllerOf srcId? srcSnap? with
        | some c => g.gainLife c amt (cause := cause)
        | none => g
    match clampedLossEvIdx? with
    | some evIdx =>
      -- Apply ONLY the single deferred damage-clamped-at-1 event recorded by the originating
      -- `dealDamageToPlayer` call so player-damage events already finalized inside `[startIdx:]`
      -- are never applied a second time.
      g.applyDeferredClampedDamageLossSince startIdx (combat := false) (cause := cause)
        (evIdxOnly? := some evIdx)
    | none => g
  | .dealAssignedCombatDamage startIdx =>
    g.dealAssignedCombatDamageWith drain startIdx (isResume := true)
  | .gainLife p n cause =>
    g.gainLife p n (cause := cause)
  | .createReplacementToken p spec cause =>
    if !g.stillInGame p then g
    else
      match g.resolveTokenPrinted? spec (controller := p) with
      | some printed => (g.createToken p printed (cause := some cause)).1
      | none => g
  | .mill p n cause followUp? =>
    g.millWithFollowUp p n (cause := cause) (followUp? := followUp?)
  | .putCounters targetId kind n byPlayer cause log? entersWith requireSaga =>
    g.putCountersCore targetId kind n (byPlayer := byPlayer) (cause := cause)
      (log? := log?) (entersWith := entersWith) (requireSaga := requireSaga)
  | .move id dest controller verb actor faceDown? tapped
      attacking attackingTarget transformed returnedAsArtifact onlyFoodArtifact
      extraEntersWith libraryPosition fromStackTime applyHope preBattlefield
      isCopy overridePrinted adventurerCard summoningSick attachedTo enterMods cause
      lkiController? skipUnattachIds coEnteringIds etbResume? attachedToPlayer meldCards?
      meldLibOrder? =>
    (g.move id dest controller (tapped := tapped) (summoningSick := summoningSick)
      (attachedTo := attachedTo) (applyHope := applyHope)
      (attacking := attacking) (attackingTarget := attackingTarget)
      (returnedAsArtifact := returnedAsArtifact) (onlyFoodArtifact := onlyFoodArtifact)
      (nightBack := transformed) (extraEntersWith := extraEntersWith)
      (verb := verb) (actor := actor) (libraryPosition := libraryPosition)
      (preBattlefield := preBattlefield) (isCopy := isCopy)
      (overridePrinted := overridePrinted) (adventurerCard := adventurerCard)
      (faceDown? := faceDown?) (fromStackTime? := some fromStackTime)
      (enterMods := enterMods) (cause := cause)
      (lkiController? := lkiController?) (skipUnattachIds := skipUnattachIds)
      (attachedToPlayer := attachedToPlayer)
      (coEnteringIds := coEnteringIds) (etbResume? := etbResume?)
      (meldCards? := meldCards?) (meldLibOrder? := meldLibOrder?)).1
  | .moveSimultaneousToGraveyard ids preBattlefield cause =>
    g.moveSimultaneousToGraveyard ids (preBattlefield := preBattlefield) (cause := cause)
  | .destroyPermanent targetId cause preBattlefield reason cantBeRegenerated =>
    match g.findObject? targetId with
    | some tgt =>
      g.destroyPermanent tgt (preBattlefield := preBattlefield) (cause := cause)
        (reason := reason) (cantBeRegenerated := cantBeRegenerated)
    | none => g
  | _ => g

@[noinline] private def stepWorkStepTokensDrawUntap (g : Game) (step : WorkStep) : Game :=
  match step with
  | .createToken controller card tapped attacking attackingTarget applyFoodBonus extraCounters recordRecent cause count attachToPlayer attachToHost isEmbalmed etbResume? =>
    (g.createToken controller card (tapped := tapped) (attacking := attacking)
      (attackingTarget := attackingTarget) (applyFoodBonus := applyFoodBonus)
      (extraCounters := extraCounters) (recordRecent := recordRecent)
      (cause := cause) (count := count) (attachToPlayer := attachToPlayer)
      (attachToHost := attachToHost) (isEmbalmed := isEmbalmed)
      (etbResume? := etbResume?)).1
  | .createTokenBatches batches attacking attackingTarget extraCounters recordRecent cause =>
    (g.createTokenBatches batches (attacking := attacking) (attackingTarget := attackingTarget)
      (extraCounters := extraCounters) (recordRecent := recordRecent) (cause := cause)).1
  | .conjureCards owner cards destZone enteringController? tapped extraCounters attachToHost? attachToPlayer? cause etbResume? =>
    (g.conjureCards owner cards destZone (enteringController? := enteringController?)
      (tapped := tapped) (extraCounters := extraCounters)
      (attachToHost? := attachToHost?) (attachToPlayer? := attachToPlayer?)
      (cause := cause) (etbResume? := etbResume?)).1
  | .createTreasureTokens controller n tapped cause =>
    g.createTreasureTokens controller n (tapped := tapped) (cause := cause)
  | .createKindTokens controller kind n tapped attacking attackingTarget resetRecent cause copyEnv attachToPlayer attachToHost isEmbalmed =>
    g.createKindTokens controller kind n (tapped := tapped) (attacking := attacking)
      (attackingTarget := attackingTarget) (resetRecent := resetRecent) (cause := cause)
      (copyEnv := copyEnv) (attachToPlayer := attachToPlayer) (attachToHost := attachToHost)
      (isEmbalmed := isEmbalmed)
  | .createAndMarkTokensAttacking controller kind n tapped holds sourceId cause copyEnv extraCounters attackTargetOptions =>
    g.createAndMarkTokensAttacking controller kind n tapped holds (sourceId := sourceId)
      (cause := cause) (copyEnv := copyEnv) (extraCounters := extraCounters)
      (attackTargetOptions := attackTargetOptions)
  | .commitEnteringAttackItems chosen cause resetRecent postEntries preBattlefield =>
    g.commitEnteringAttackItems chosen (cause := cause) (resetRecent := resetRecent)
      (postEntries := postEntries) (preBattlefield := preBattlefield)
  | .finishEnteringAttackCards postEntries cause =>
    g.finishEnteringAttackCards postEntries (cause := cause)
  | .finishEnteringAttackCard newId? effectController cardName mods logKind cause =>
    match newId?.bind (fun id => g.followMovedToZone? id (· == .battlefield)) with
    | some entered =>
      g.finishEnteringAttackCard entered.id effectController cardName mods logKind (cause := cause)
    | none => g
  | .afterLastPermanentEnters fromId isPlayLand attachedToHost copyMods? =>
    match fromId.bind (fun id => g.followMovedToZone? id (· == .battlefield)) with
    | some entered =>
      if isPlayLand then
        let g := if entered.status.tapped then g.logMsg s!"{g.name entered} enters tapped" else g
        g.afterLandEnters entered
      else
        let g := g.applySpellCopyEnterMods entered copyMods? (.gameRule .permanentSpellResolved)
        let g :=
          match (attachedToHost <|> entered.attachedTo).bind g.findObject? with
          | some host => g.logMsg s!"{g.name entered} enters the battlefield attached to {g.name host}"
          | none => g.logMsg s!"{g.name entered} enters the battlefield"
        g.afterPermanentEnters entered
    | none => g
  | .addExtraCombatDamageStep =>
    g.record (GameEvent.extraStepAdded g.turnNumber .combatDamage .afterCurrent
      (cause := .gameRule .stepAdvance))
  | .draw p n cause applied =>
    g.draw p n (cause := cause) (applied := applied)
  | .drawOne p applied drawStepFirst cause =>
    g.drawOneWithReplacements p (applied := applied)
      (firstOfYourDrawStep? := some drawStepFirst) (cause := cause)
  | .drawSubDraws p remaining applied cause =>
    g.drawSubDraws p remaining applied (cause := cause)
  | .runDrawReplacement srcId ctrl affectedPlayer repl applied cause =>
    let srcSnap := (g.findObject? srcId).map g.snapshot
    let st : InterpState := {
      ctx := {
        controller := ctrl
        sourceId := some srcId
        sourceSnapshot := srcSnap
        triggerPlayers := #[(.actor, affectedPlayer)]
        oneShotEffectId := (cause.bind EventCause.oneShotEffectId?).getD ⟨0⟩
        drawReplApplied := applied
        drawReplCause? := cause
      }
      queue := #[repl]
      pc := 0
      stack := #[]
    }
    let isoFrame : ContinuationFrame := {
      isolatedStepEnv := true
      resolvingContext := g.currentResolvingContext?.map fun (src, c?) => (src, c?.getD ctrl)
    }
    let g := g.change (.pushContinuationFrame isoFrame)
    g.pushTasks #[.interp st, .work .popIsolatedContinuationFrame]
  | .popIsolatedContinuationFrame =>
    if g.topFrame.isolatedStepEnv then g.change .popContinuationFrame else g
  | .connive controller sourceId count =>
    g.applyConnive controller sourceId count
  | .finishSbaSweep moves preBattlefield stage pwMoves sagaMoves tokensOutsideBf copiesOutside illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves =>
    (g.finishSbaSweep moves preBattlefield stage pwMoves sagaMoves tokensOutsideBf
      copiesOutside illegalAuras illegalEquips illegalCreatureAtts illegalPlayerAtts legendGroups worldMoves).1
  | .untapPermanent targetId duringUntapStep logUntap cause =>
    match g.findObject? targetId with
    | some tgt =>
      if tgt.isOnBattlefield && !duringUntapStep && logUntap then
        if g.hostCantBecomeUntapped tgt then
          g.logMsg s!"{g.name tgt} can't become untapped"
        else if !tgt.status.tapped then
          g.logMsg s!"{g.name tgt} is already untapped"
        else
          g.untapPermanent tgt (duringUntapStep := duringUntapStep)
            (logUntap := logUntap) (cause := cause)
      else
        g.untapPermanent tgt (duringUntapStep := duringUntapStep)
          (logUntap := logUntap) (cause := cause)
    | none => g
  | .untapStepPermanents ids =>
    g.untapStepPermanents ids
  | .untapStepContinueObject targetId applied cause restIds =>
    g.untapStepContinueObject targetId applied cause restIds
  | .addLoreAfterDrawStep sagaIds =>
    g.addLoreAfterDrawStepIds sagaIds
  | .copyNontokenCreatures controller snapshots cause =>
    g.copyNontokenCreaturesStep controller snapshots cause
  | .finishManaAbilityMountainTrigger player sourceId =>
    g.finishManaAbilityMountainTrigger player sourceId
  | _ => g

@[noinline] private def stepWorkStepProposalAndActivation (g : Game) (drain : TrampolineDrain)
    (step : WorkStep) : Game :=
  match step with
  | .restorePending p promptLog departed rewindProposal =>
    g.stepRestorePending drain p promptLog departed rewindProposal
  | .closeBatch batchId startIdx =>
    g.finishOpenBatchAndLinkedExile batchId startIdx
  | .restorePausedBatch batchId startIdx wasDiscard cause snapshot closeIfOrphaned queuedLinkedExile =>
    g.restorePausedBatch batchId startIdx wasDiscard cause snapshot closeIfOrphaned queuedLinkedExile
  | .completeActivation =>
    match g.proposedSpell with
    | none => g
    | some prop =>
      match g.completeActivationWith drain prop with
      | .ok g' => g'
      | .error _ => g.reverseProposedSpellWith drain (resumeContinuation := true)
  | .finishBecomeActivated caster srcName srcId act abId srcSnap srcOrig =>
    g.becomeActivatedWith drain caster srcName srcId act
      (abilityId := abId) (sourceSnapshot := srcSnap) (sourceOriginal := srcOrig)
  | .finishBecomeCast caster spellId grantPriority =>
    if g.sbaPaused then
      (g.change (.consecutivePasses 0)).chainWork (.finishBecomeCast caster spellId grantPriority)
    else if let some sp := (if !g.over && g.stillInGame caster then g.findObject? spellId else none).filter (fun sp =>
        sp.zone == .stack &&
          !g.proposedSpell.any (fun prop =>
            prop.spellId == spellId &&
              prop.maxCastManaValue?.any (fun mx => g.objectManaValue sp > mx))) then
      g.becomeCastWith drain caster sp (grantPriority := grantPriority)
    else if g.proposedSpell.isSome && g.hasProposalScope then
      g.reverseProposedSpellWith drain (resumeContinuation := true)
    else
      let clearChanges : Array EngineChange :=
        (if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]) ++
        (if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[])
      let g := if clearChanges.isEmpty then g else g.changes clearChanges
      if g.over || g.pending != .none then g
      else if grantPriority then g.ensureControlOwner caster
      else g
  | .finishPostCast caster grantPriority =>
    g.finishPostCastWith drain caster (grantPriority := grantPriority)
  | .finishProposedSpellCosts stage grantPriority =>
    match g.finishProposedSpellCostsWith drain stage grantPriority with
    | .ok g' => g'
    | .error _ => g.reverseProposedSpellWith drain (resumeContinuation := true)
  | .finishTurnFaceUp caster spellId =>
    g.completeTurnFaceUpWith drain caster spellId
  | .finishUnlockDoor caster spellId rightDoor =>
    g.completeUnlockDoorWith drain caster spellId rightDoor
  | .endProposalAction clearScope =>
    let g := if clearScope && g.hasProposalScope then g.change .clearProposalScope else g
    if g.hasProposalScope then g.change .endProposalAction else g
  | .payCostPickItems p abilityId sourceId pick remainingIds counterKinds =>
    g.payCostPickItemsWith drain p abilityId sourceId pick remainingIds (counterKinds := counterKinds)
  | .finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource stage sinceIdx removeIndestructible removePlusOnes? loyaltyDelta? putSelfCounter? tapSourceAfterUntap =>
    g.finishActivationExtraCostsWith drain p sourceId forObject sacrificeSource exileSource stage
      (sinceIdx := sinceIdx)
      (removeIndestructible := removeIndestructible)
      (removePlusOnes := removePlusOnes?)
      (loyaltyDelta := loyaltyDelta?)
      (putSelfCounter? := putSelfCounter?)
      (tapSourceAfterUntap := tapSourceAfterUntap)
  | .finishPostLoyaltyActivated caster srcName srcId act abId srcSnap srcOrig =>
    g.finishPostLoyaltyActivatedWith drain caster srcName srcId act abId srcSnap srcOrig
  | .finishActivateManaAbilityPicks p id oname mana remainingPicks remainingCostIds tap sacrificeSelf activatedIdx restriction damageYou isMountain prevPending exileSelf powerUp exhaust riders exileFromZone? discardSelf exileSymIds extraEffect? removeIndestructible removePlusOnesCount crewIds putSelfCounterOnSource? crewPower? keepUntilEot untap =>
    g.finishActivateManaAbilityPicksWith drain p id oname mana remainingPicks remainingCostIds tap sacrificeSelf activatedIdx restriction damageYou isMountain prevPending
      (exileSelf := exileSelf) (powerUp := powerUp) (exhaust := exhaust) (riders := riders)
      (exileFromZone? := exileFromZone?) (discardSelf := discardSelf) (exileSymIds := exileSymIds)
      (extraEffect? := extraEffect?) (removeIndestructible := removeIndestructible)
      (removePlusOnesCount := removePlusOnesCount) (crewIds := crewIds)
      (putSelfCounterOnSource? := putSelfCounterOnSource?) (crewPower? := crewPower?)
      (keepUntilEot := keepUntilEot) (untap := untap)
  | .finishActivateManaAbilityPostSac p id oname srcSnap mana tap activatedIdx restriction damageYou isMountain prevPending powerUp exhaust riders extraEffect? keepUntilEot untap =>
    g.finishActivateManaAbilityPostSacWith drain p id oname srcSnap mana tap activatedIdx restriction damageYou isMountain prevPending
      (powerUp := powerUp) (exhaust := exhaust) (riders := riders) (extraEffect? := extraEffect?)
      (keepUntilEot := keepUntilEot) (untap := untap)
  | .runModalManaEffect p sourceId eff =>
    g.applyUnifiedAbility p eff #[] (some sourceId)
  | _ => g

@[noinline] private def stepWorkStepSearchAndModes (g : Game) (drain : TrampolineDrain)
    (step : WorkStep) : Game :=
  match step with
  | .finishBeginRecruit p =>
    g.finishBeginRecruit p
  | .finishConniveDraws controller extraDraws conniveDrawCause stage count =>
    g.finishConniveDraws controller extraDraws conniveDrawCause stage count
  | .amass controller subtype n attach cause =>
    g.amass controller subtype n (attach := attach) (cause := cause)
  | .finishAmassOn controller armyId subtype n attach stage cause =>
    g.finishAmassOn controller armyId subtype n (attach := attach) (stage := stage) (cause := cause)
  | .finishFreshAmass controller subtype n attach cause startEventIdx =>
    g.finishFreshAmass controller subtype n attach (cause := cause) (startEventIdx := startEventIdx)
  | .finishPlaceSearched p fromId name tapped _ =>
    g.finishPlaceSearched p fromId name tapped
  | .finishSearchAfterPlace p fromId dest after fromLibrary handRest cause libraryOwner? =>
    g.finishSearchAfterPlace p fromId dest after fromLibrary handRest cause libraryOwner?
  | .continueEachMayPutPermanentFromHand remaining cause =>
    g.stepEachMayPutPermanentFromHand remaining cause
  | .surveilMoveLoop p remainingGy cause =>
    g.surveilMoveLoop p remainingGy cause
  | .finishSurveilPostMove p card fromId remainingGy cause =>
    g.finishSurveilPostMove p card fromId remainingGy cause
  | .finishLibraryLook =>
    g.finishLibraryLookCore
  | .requestOrderInto ids dest log cause =>
    g.requestOrderInto ids dest log (cause := cause)
  | .finishProliferateEachKind controller targetId remainingKinds hasPlusOne effCause =>
    g.finishProliferateEachKind controller targetId remainingKinds hasPlusOne effCause
  | .finishProliferateTarget p targetId remainingKinds hasPlusOne remainingTargets permIds playerIds chosenEmpty remainingRounds cause =>
    g.finishProliferateTarget p targetId remainingKinds hasPlusOne remainingTargets permIds playerIds chosenEmpty remainingRounds cause
  | .finishProliferatePlayerKinds p targetPlayer remainingKinds remainingTargets permIds playerIds chosenEmpty remainingRounds cause singleTargetMode =>
    g.finishProliferatePlayerKinds p targetPlayer remainingKinds remainingTargets permIds playerIds chosenEmpty remainingRounds cause singleTargetMode
  | .finishGivePlayerCounters entries cause =>
    g.givePlayerCountersEntries entries cause
  | .finishTimeTravelLoop p remainingAdd remainingRemove addedIds removedIds chosenEmpty cause =>
    g.finishTimeTravelLoop p remainingAdd remainingRemove addedIds removedIds chosenEmpty cause
  | .continueTimeTravel p remaining cause =>
    g.continueTimeTravel p remaining cause
  | .finishChooseDiscardCard p card remaining =>
    g.finishChooseDiscardCard p card remaining
  | .finishRecruitDiscard p isLand =>
    g.finishRecruitDiscard p isLand
  | .finishBeginOnBattlefield fromId remainingIds exileOwner? =>
    g.finishBeginOnBattlefieldWith drain fromId remainingIds exileOwner?
  | .loseLifeAfterDraw p life cause =>
    g.loseLife p life (cause := cause)
  | .continueSpellModes controller modeEffects remainingTargets castFromGraveyard kicked giftPromised chosenX sourceId skippedOptionalSlots lastKnownPower lastKnownToughness =>
    g.runSpellModesAndEmpower controller modeEffects remainingTargets castFromGraveyard kicked giftPromised chosenX sourceId skippedOptionalSlots lastKnownPower lastKnownToughness
  | .empowerJace controller n stage targetId cause =>
    g.empowerJaceStep controller n stage targetId cause
  | _ => g

@[noinline] private def stepWorkStepLoopsAndPhasing (g : Game) (drain : TrampolineDrain)
    (step : WorkStep) : Game :=
  match step with
  | .destroyPermanentsLoop remainingIds logMsgAfter preBattlefield cause cantBeRegenerated =>
    g.destroyPermanentsLoop remainingIds
      (logMsgAfter := logMsgAfter)
      (preBattlefield := preBattlefield) (cause := cause)
      (cantBeRegenerated := cantBeRegenerated)
  | .sacrificePermanentsLoop remaining preBattlefield cause createBeastFor passiveLog =>
    g.sacrificePermanentsLoop remaining
      (preBattlefield := preBattlefield) (cause := cause)
      (createBeastFor := createBeastFor) (passiveLog := passiveLog)
  | .enterBattlefieldBatch controller remainingIds entered useCardOwner haste tapped
      onlyFoodArtifact entryLog extraEntersWith cause preBattlefield pauseOnAnyPending =>
    g.enterBattlefieldBatch controller remainingIds entered
      (useCardOwner := useCardOwner) (haste := haste) (tapped := tapped)
      (onlyFoodArtifact := onlyFoodArtifact) (entryLog := entryLog)
      (extraEntersWith := extraEntersWith) (cause := cause)
      (preBattlefield := preBattlefield) (pauseOnAnyPending := pauseOnAnyPending)
  | .moveBatch ids kind cause pendingLog =>
    g.runMoveBatch ids kind cause pendingLog
  | .putShadowCounter targetId =>
    match g.findObject? targetId with
    | some o => g.putShadowCounter o
    | none => g
  | .finishShadowCounter targetId before =>
    g.finishShadowCounter targetId before
  | .finishEvolve targetId fallbackCtrl evIdxBefore cause =>
    g.finishEvolve targetId fallbackCtrl evIdxBefore cause
  | .finishTrain targetId fallbackCtrl evIdxBefore cause =>
    g.finishTrain targetId fallbackCtrl evIdxBefore cause
  | .finishMentor mentorId? mentorSnap? targetId fallbackCtrl cause =>
    g.finishMentor mentorId? mentorSnap? targetId fallbackCtrl cause
  | .finishMonstrosity targetId remainingIds n monX? controller cause =>
    let g := g.finishMonstrosityOne targetId monX? cause
    if remainingIds.isEmpty then g
    else g.runMonstrosityList remainingIds.toList n monX? controller cause
  | .finishLinkedExileMove remainingIds preBattlefield pendingLog enteredFromIds cause =>
    if preBattlefield.isSome || pendingLog.isSome || !enteredFromIds.isEmpty || cause.isSome then
      let g := g.runLinkedExileBatch remainingIds preBattlefield pendingLog enteredFromIds
        (cause := cause)
      if cause.isSome && g.currentBatch.isNone && !g.sbaPaused then
        g.promptTriggerTargetsIfNeeded
      else g
    else
      g.returnLinkedExileMoves remainingIds
  | .untapPermanentsLoop remainingIds cause logged sourceId =>
    g.untapPermanentsLoop remainingIds (cause := cause) (logged := logged)
      (sourceId := sourceId)
  | .millCardsLoop p remainingIds emptyTail cause logCard freshCount =>
    g.millCardsLoop p remainingIds (emptyTail := emptyTail) (cause := cause)
      (logCard := logCard) (freshCount := freshCount)
  | .flickerLoop remainingIds exiledPreIds enteredFromIds logText stage tapped onlyLandTapped clearExileFields cause preBattlefield =>
    g.resumeFlickerLoop remainingIds exiledPreIds enteredFromIds logText stage
      tapped onlyLandTapped clearExileFields cause preBattlefield
  | .finishMillChooseForHand p preIds types matchedPreIds max mustOne allMatches maxPut cause =>
    g.runMillFollowUp p preIds
      { types, matchedPreIds, max, mustOne, allMatches, maxPut } cause
  | .finishRadMill p preIds cause =>
    g.runRadMillFollowUp p preIds cause
  | .finishPostStep step =>
    g.stepPostStepWith drain step
  | .setLife p life msg cause =>
    g.setLife p life msg (cause := cause)
  | .logMessage msg =>
    g.logMsg msg
  | .counterStackSpell spellId exilePermanent grantFreeCast ctrl cause postMove name toHandInstead exileInstead =>
    if postMove then
      g.finishCounterStackSpell spellId grantFreeCast ctrl (cause.getD (.gameRule .spellCast)) name
    else
      g.counterStackSpell spellId exilePermanent grantFreeCast ctrl
        (toHandInstead := toHandInstead) (exileInstead := exileInstead)
  | .returnStackSpell spellId owner name postMove =>
    if postMove then
      g.finishReturnStackSpell spellId owner name
    else
      g.returnStackSpell spellId
  | .endControlExileLoop remaining cause pendingLog extraSkipIds =>
    g.runEndControlExileLoop remaining (cause := cause) (pendingLog := pendingLog)
      (extraSkipIds := extraSkipIds)
  | .runPostCastCleanup cleanup =>
    if g.over || g.suppressInteractiveReplay then g
    else
      let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
      let (g, stop, _) := g.withProtectedTaskPrefix fun g =>
        ((g.change (.postCastCleanup (some cleanup))).runPostCastCleanup, ())
      let g := drain g stop
      if g.pending == .none && g.afterRandom == .none then g.popEmptyTopContinuationFrames else g
  | .continueCheckpointReplay st =>
    let quiet := st.suppressInteractive || g.over || g.suppressInteractiveReplay
    let g := g.replayKeptStreamCoreWith drain { st with suppressInteractive := quiet }
      (runBatch := if quiet then
        (fun g0 f =>
          let (g1, res) := g0.withBatchCoreReturn none f (suppressInteractive := true)
          (g1.flushQueuedLinkedExile (suppressInteractive := true), res))
      else
        (fun g0 f => g0.withBatchReturn none f))
    let hasMoreReplay := g.tasks.any fun
      | .work (.continueCheckpointReplay _) => true
      | _ => false
    if g.players.any (·.leftTheGame) && !g.sbaPaused && !hasMoreReplay then
      g.reconcilePostReplayDepartures (suppressInteractive := quiet)
    else g
  | .phaseOutPermanentsLoop remainingIds cause preSnaps preCtrls reconcile preStateSnap =>
    g.phaseOutPermanentsLoop remainingIds (cause := cause) (preSnaps := preSnaps)
      (preCtrls := preCtrls) (reconcile := reconcile) (preStateSnap := preStateSnap)
  | .phaseInControlled p includeTeammates =>
    g.phaseInControlled p (includeTeammates := includeTeammates)
  | .phaseInControlledLoop remainingIds cause preCtrls reconcile allowDirectSingle preStateSnap =>
    g.phaseInControlledLoop remainingIds (cause := cause) (preCtrls := preCtrls)
      (reconcile := reconcile) (allowDirectSingle := allowDirectSingle)
      (preStateSnap := preStateSnap)
  | .untapStepPhasing p includeTeammates =>
    g.untapStepPhasing p (includeTeammates := includeTeammates)
  | .untapStepPhasingLoop phaseOutIds phaseInIds cause preSnaps preCtrls reconcile preStateSnap =>
    g.untapStepPhasingLoop phaseOutIds phaseInIds (cause := cause) (preSnaps := preSnaps)
      (preCtrls := preCtrls) (reconcile := reconcile) (preStateSnap := preStateSnap)
  | .returnExiledOnOpponentMonarchLoop remaining cause pendingReturn =>
    g.returnExiledOnOpponentMonarchLoop remaining cause pendingReturn
  | .finishAsEntersDiscards discP pendingCard remainingCards keywordPool gainedKeywords cause resumeStep =>
    match g.runAsEntersDiscardsCore discP pendingCard remainingCards keywordPool gainedKeywords cause resumeStep with
    | (gPaused, none) => gPaused
    | (gDone, some finalGained) =>
      let updatedResume := resumeStep.withEtbResume (finalizeEtbResumeWithDiscards resumeStep.etbResume? finalGained)
      gDone.chainWork updatedResume
  | .finishAuraSwap ctrl srcId handCardId srcName handName cause =>
    g.finishAuraSwap ctrl srcId handCardId srcName handName cause
  | .finishAuraSwapOutgoing ctrl srcName handName =>
    g.finishAuraSwapOutgoing ctrl srcName handName
  | .continuePostRestartEnter entries entered preBattlefield =>
    g.continuePostRestartEnterWith drain entries entered preBattlefield
  | _ => g

/-- Single-step executor for `TaskFrame.work step` on the trampoline. -/
def stepWorkStepWith (g : Game) (drain : TrampolineDrain) (step : WorkStep) : Game :=
  match step with
  | .shuffleThen .. | .dealDamageToPlayer .. | .dealDamageToPlayers ..
  | .dealDamageFrom .. | .dealFightDamage .. | .dealDamageToPermanent ..
  | .markDamageOn .. | .applyLifelinkSince .. | .dealAssignedCombatDamage .. | .gainLife .. | .createReplacementToken .. | .mill ..
  | .putCounters .. | .move .. | .moveSimultaneousToGraveyard .. | .destroyPermanent .. =>
    stepWorkStepDamageMove g drain step
  | .createToken .. | .createTokenBatches .. | .conjureCards ..
  | .createTreasureTokens .. | .createKindTokens .. | .createAndMarkTokensAttacking ..
  | .commitEnteringAttackItems .. | .finishEnteringAttackCards ..
  | .finishEnteringAttackCard .. | .afterLastPermanentEnters ..
  | .addExtraCombatDamageStep | .draw .. | .drawOne .. | .drawSubDraws .. | .runDrawReplacement ..
  | .popIsolatedContinuationFrame
  | .connive .. | .finishSbaSweep .. | .untapPermanent .. | .untapStepPermanents ..
  | .untapStepContinueObject ..
  | .addLoreAfterDrawStep .. | .copyNontokenCreatures .. | .finishManaAbilityMountainTrigger .. =>
    stepWorkStepTokensDrawUntap g step
  | .restorePending .. | .closeBatch .. | .restorePausedBatch .. | .completeActivation
  | .finishBecomeActivated .. | .finishBecomeCast .. | .finishPostCast ..
  | .finishProposedSpellCosts .. | .finishTurnFaceUp .. | .finishUnlockDoor .. | .endProposalAction ..
  | .payCostPickItems .. | .finishActivationExtraCosts .. | .finishPostLoyaltyActivated ..
  | .finishActivateManaAbilityPicks .. | .finishActivateManaAbilityPostSac ..
  | .runModalManaEffect .. =>
    stepWorkStepProposalAndActivation g drain step
  | .finishBeginRecruit .. | .finishConniveDraws .. | .amass .. | .finishAmassOn ..
  | .finishFreshAmass .. | .finishPlaceSearched .. | .finishSearchAfterPlace ..
  | .continueEachMayPutPermanentFromHand ..
  | .surveilMoveLoop .. | .finishSurveilPostMove .. | .finishLibraryLook
  | .requestOrderInto .. | .finishProliferateEachKind .. | .finishProliferateTarget .. | .finishProliferatePlayerKinds ..
  | .finishGivePlayerCounters ..
  | .finishTimeTravelLoop .. | .continueTimeTravel ..
  | .finishChooseDiscardCard .. | .finishRecruitDiscard .. | .finishBeginOnBattlefield ..
  | .loseLifeAfterDraw .. | .continueSpellModes .. | .empowerJace .. =>
    stepWorkStepSearchAndModes g drain step
  | _ =>
    stepWorkStepLoopsAndPhasing g drain step

/-- CR 702.149c: Resuming `WorkStep.finishTrain` on the trampoline dispatches directly to
`Game.finishTrain`. -/
theorem stepWorkStepWith_finishTrain (g : Game) (drain : TrampolineDrain)
    (targetId : ObjectId) (fallbackCtrl : PlayerId) (evIdxBefore : Nat) (cause : EventCause) :
    g.stepWorkStepWith drain (.finishTrain targetId fallbackCtrl evIdxBefore cause) =
      g.finishTrain targetId fallbackCtrl evIdxBefore cause := rfl

/-- CR 702.65a–b: Resuming `WorkStep.finishAuraSwap` on the trampoline dispatches directly to
`Game.finishAuraSwap`. -/
theorem stepWorkStepWith_finishAuraSwap (g : Game) (drain : TrampolineDrain)
    (ctrl : PlayerId) (srcId handCardId : ObjectId) (srcName handName : String)
    (cause : EventCause) :
    g.stepWorkStepWith drain (.finishAuraSwap ctrl srcId handCardId srcName handName cause) =
      g.finishAuraSwap ctrl srcId handCardId srcName handName cause := rfl

/-- CR 702.65a: Resuming `WorkStep.finishAuraSwapOutgoing` on the trampoline dispatches directly to
`Game.finishAuraSwapOutgoing`. -/
theorem stepWorkStepWith_finishAuraSwapOutgoing (g : Game) (drain : TrampolineDrain)
    (ctrl : PlayerId) (srcName handName : String) :
    g.stepWorkStepWith drain (.finishAuraSwapOutgoing ctrl srcName handName) =
      g.finishAuraSwapOutgoing ctrl srcName handName := rfl

end Game
end Mtg.Engine
