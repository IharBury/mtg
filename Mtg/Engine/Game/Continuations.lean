import Mtg.Engine.Game.Concede

/-!
# Atomic WorkStep & PostStep Dispatch

Single-step executors (`stepPostStep`, `stepWorkStep`) for `TaskFrame.work`
frames popped by `Trampoline.runUntilIdleOrPrompt` (CR 616.1 / 704.5j / 800.4a).
-/

namespace Mtg.Engine
namespace Game

/-- Execute a deferred `PostStep` continuation after a CR 616.1
`Pending.chooseReplacement` pause finishes. -/
partial def stepPostStep (g : Game) (step : PostStep) : Game :=
  match step with
  | .putArtifactOntoBattlefield p cardId _ =>
    match g.followMovedToZone? cardId (· == .battlefield) with
    | some entered =>
      let g := g.logMsg s!"{(g.player p).name} puts {g.name entered} onto the battlefield"
      g.afterPermanentEnters entered
    | none => g
  | .enteredBattlefieldPutRestBottomRandom p cardId rest cause =>
    let g :=
      match g.followMovedToZone? cardId (· == .battlefield) with
      | some entered => (g.logMsg s!"{g.name entered} enters the battlefield").afterPermanentEnters entered
      | none => g
    if rest.isEmpty then g
    else
      g.requestOrderInto rest (.library p)
        s!"{(g.player p).name} puts the rest on the bottom of their library in a random order"
        (cause := cause)
  | .hawkeyeArrows controller modes targets targetIdx sourceId =>
    g.runHawkeyeArrows controller modes targets targetIdx sourceId
  | .addPlusOnesForLoggedDiscards p sourceId =>
    if !g.stillInGame p then g
    else
      let cnt := g.loggedDiscards p
      match sourceId.bind (fun id => (g.findObject? id).filter (·.isOnBattlefield)) with
      | some o => if cnt > 0 then g.addPlusOnePlusOneTo o cnt else g
      | none => g
  | .enteredBattlefieldSilent cardId isLand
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
  | .revealPutCreaturesStep p remaining put enteredFromIds cause =>
    g.finishRevealPutCreaturesStep p remaining put enteredFromIds (cause := cause)
  | .shuffleThenGainLife p life =>
    g.withContinuationFrame fun g =>
      (g.requestShuffle p (.gainLife p life)).continueIfShuffled
  | .dealDamageToEachOpponent p amount sourceId cause startEventIdx =>
    g.dealDamageToEachOpponent p amount (source := sourceId.bind g.damageSourceById?)
      (cause := cause) (startEventIdx := startEventIdx)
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
          g.logMsg s!"{(g.player p).name} discards {name} (cleanup)"
        | none => g
      | none => g
    g.discardCleanupIds p remainingIds
  | .wheelDrawThenOfferNext p cards rest =>
    let g := g.draw p cards
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishPostStep (.wheelOfferNext cards rest #[]))
    else
      g.stepPostStep (.wheelOfferNext cards rest #[])
  | .wheelOfferNext cards rest accepted =>
    let restLiving := rest.filter g.stillInGame
    match restLiving[0]? with
    | some next =>
      g.beginResolutionChoice next (.mayWheel cards (restLiving.extract 1 restLiving.size) accepted)
        s!"{(g.player next).name} may discard their hand and draw {cards} cards"
    | none =>
      let acceptedLiving := accepted.filter g.stillInGame
      if acceptedLiving.isEmpty then g
      else
        let pairs := acceptedLiving.foldl (fun acc q =>
          acc ++ ((g.discardableHandIds q).map (fun id => (q, id)))) #[]
        let g :=
          if pairs.isEmpty then g
          else
            g.withBatch none fun g =>
              g.discardMultiHandIdsLoop pairs (logEach := true)
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishPostStep (.wheelDrawsLoop cards acceptedLiving))
        else
          g.stepPostStep (.wheelDrawsLoop cards acceptedLiving)
  | .wheelDrawsLoop cards remainingPlayers =>
    let living := remainingPlayers.filter g.stillInGame
    match living[0]? with
    | none => g
    | some q =>
      let more := living.extract 1 living.size
      let g := if cards > 0 then g.draw q cards else g
      if more.isEmpty then g
      else if let .chooseReplacement .. := g.pending then
        g.chainWork (.finishPostStep (.wheelDrawsLoop cards more))
      else
        g.stepPostStep (.wheelDrawsLoop cards more)
  | .searchLibraryPlaneswalker p =>
    g.resolveSearchLibrary p (·.isPlaneswalker) false "planeswalker card"
  | .searchLibrarySphinx p =>
    g.resolveSearchLibrary p (fun c => c.isCreature && c.hasSubtype .sphinx) false
      "Sphinx creature card"
  | .drawOneThenPlusOnesForDiscards p sourceId =>
    if !g.stillInGame p then g
    else
      let g := g.draw p 1
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.finishPostStep (.addPlusOnesForLoggedDiscards p sourceId))
      else
        g.stepPostStep (.addPlusOnesForLoggedDiscards p sourceId)
  | .queueTapAndStunReflexive p nonlandCount sourceId =>
    if nonlandCount == 0 then g
    else
      g.putReflexiveTrigger p sourceId
        { targets := TargetSpec.creature.asUpTo nonlandCount
          body := .seq #[
            .permanent (.setTapped .allTargets true),
            .permanent (.modifyCounters (.put .stun (.const 1)) .allTargets)] }
        (deferToPriority := true)
  | .nickFuryMayTransformOrBottom p cardId rest cause =>
    if !g.stillInGame p then g
    else
      match g.followMovedToZone? cardId (· == .battlefield) with
      | some o =>
        if (g.baseCard o).otherFace.isSome && !g.cantTransform o then
          g.beginResolutionChoice p (.nickFuryMayTransform o.id rest)
            s!"{(g.player p).name} may transform {g.name o}"
        else g.putRestOnBottomRandom p rest (cause := cause)
      | none => g.putRestOnBottomRandom p rest (cause := cause)
  | .checkDrawThenOpponentsDraw p beforeDraws =>
    if g.loggedDraws p == beforeDraws then g
    else
      let (src, ctrl) :=
        match g.currentResolvingContext? with
        | some (s, c) => (s, c.orElse (fun _ => some p))
        | none => (none, some p)
      let (g, c) := g.allocDelayedCause ctrl src
      let opps := g.apnapOrder.filter (g.isLivingOpponentOf p ·)
      g.stepPostStep (.opponentsDrawOneLoop p opps (some c))
  | .opponentsDrawOneLoop drawer remainingOpponents cause =>
    let living := remainingOpponents.filter g.stillInGame
    match living[0]? with
    | none =>
      if g.stillInGame drawer then
        g.logMsg s!"{(g.player drawer).name} draws, so each opponent draws a card"
      else g
    | some opp =>
      let rest := living.extract 1 living.size
      let g := g.draw opp 1 (cause := cause)
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.finishPostStep (.opponentsDrawOneLoop drawer rest cause))
      else
        g.stepPostStep (.opponentsDrawOneLoop drawer rest cause)
  | .loseLifeForMilledManaValue p tops cause =>
    if !g.stillInGame p then g
    else
      let milled := tops.filterMap (fun id => g.followMilledPublic? id)
      let mv := milled.foldl (fun acc o => acc + g.objectManaValue o) 0
      g.loseLife p mv (cause := cause)
  | .addPlusOnesToSource sourceId count =>
    match g.findObject? sourceId with
    | some src => if src.isOnBattlefield then g.addPlusOnePlusOneTo src count else g
    | none => g
  | .beginDiscardCardsStep players =>
    g.beginDiscardCards players (resuming := g.thirstDiscardsLeft > 0 || g.discardBatch.isSome)
  | .continueAfterDiscardStep remaining samePlayer count =>
    g.continueAfterDiscard remaining (samePlayer := samePlayer) (count := count)
  | .discardHandIdsLoop p ids logEach cause =>
    g.discardHandIdsLoop p ids (logEach := logEach) (cause := cause)
  | .discardMultiHandIdsLoop remaining logEach cause =>
    g.discardMultiHandIdsLoop remaining (logEach := logEach) (cause := cause)
  | .closeDiscardBatchStep =>
    g.closeCurrentDiscardBatch
  | .logPutsIntoHand revealer fromId cardName =>
    if (g.followMovedToZone? fromId (· == .hand revealer)).isSome then
      g.logMsg s!"{(g.player revealer).name} puts {cardName} into their hand"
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
  | .returnToHandLoop remainingIds cause =>
    g.returnPermanentsToHandLoop remainingIds (cause := cause)
  | .millSourceInfluenceCount controller sourceId =>
    if g.stillInGame controller then
      let n := ((g.damageSourceById? sourceId).map (·.status.influence)).getD 0
      g.mill controller n
    else g
  | .continueOpeningBegin remainingIds =>
    g.continueOpeningBegin remainingIds
  | .resumeChooseModeAfterLeave p =>
    let promptIfTriggersNeedTargets (g : Game) : Game :=
      if !g.over && g.pending == .none && g.continuations.isEmpty &&
          g.triggerNeedingTargets.isSome then
        g.promptTriggerTargetsIfNeeded
      else g
    if g.over then
      let g :=
        if g.proposedSpell.any (fun prop =>
            !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
          (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpell
            (resumeContinuation := true) (alwaysGrantPriority := true)
        else g
      g.completeActiveResolutions
    else if !g.stillInGame p then
      if g.proposedSpell.any (·.caster == p) then
        promptIfTriggersNeedTargets
          (g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true))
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
              promptIfTriggersNeedTargets
                (g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true))
          | .spell =>
            match g.findObject? prop.spellId with
            | none =>
              promptIfTriggersNeedTargets
                (g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true))
            | some spell =>
              if spell.zone != .stack || !g.sourceStillPayable prop then
                promptIfTriggersNeedTargets
                  (g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true))
              else
                let face := g.baseCard spell
                let effModes := g.evalSpellModes p spell
                let chosen := g.chosenModesOf spell
                let validChosen := chosen.filter (fun i =>
                  effModes[i]?.any (fun m => g.spellModeIsChoosable p m (some spell.id)))
                let g :=
                  if validChosen == chosen then g
                  else if validChosen.isEmpty then
                    g.change (.stackEntry spell.id .clearChosenModes)
                  else
                    g.record (GameEvent.announced g.turnNumber spell.id (modes := validChosen))
                let more := (List.range effModes.size).any (fun i =>
                  !validChosen.contains i && g.spellModeIsChoosable p effModes[i]! (some spell.id))
                if validChosen.size < g.maxModesFor p face && more then
                  g.change (.pending (.chooseMode p))
                else if !validChosen.isEmpty then
                  g.afterModesChosen p
                else if isReturnUpToTwoGyModal face || face.allowsZeroTargets then
                  g.change (.pending (.chooseMode p))
                else
                  promptIfTriggersNeedTargets
                    (g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true))
          | .turnFaceUp =>
            if g.sourceStillPayable prop && (g.findObject? prop.spellId).any (·.isOnBattlefield) then g
            else
              promptIfTriggersNeedTargets
                (g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true))
  | .resumeChooseTargetsAfterLeave p =>
    let promptIfTriggersNeedTargets (g : Game) : Game :=
      if !g.over && g.pending == .none && g.continuations.isEmpty &&
          g.triggerNeedingTargets.isSome then
        g.promptTriggerTargetsIfNeeded
      else g
    let ownPropNeedsReverse :=
      g.proposedSpell.any (fun prop =>
        prop.caster == p &&
          (!g.stillInGame p || (g.findObject? prop.spellId).isNone || !g.sourceStillPayable prop))
    let g :=
      if ownPropNeedsReverse then
        (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpell
          (resumeContinuation := true) (alwaysGrantPriority := true)
      else g
    let pendingBlocksTargets :=
      match g.pending with
      | .none | .chooseTargets _ => false
      | _ => true
    if g.over then
      if ownPropNeedsReverse then g
      else g.afterTriggerTargetsChosen
    else if ownPropNeedsReverse && (pendingBlocksTargets || g.afterRandom != .none) then
      g
    else
      match g.objectAwaitingTargets with
      | none =>
        if ownPropNeedsReverse then
          promptIfTriggersNeedTargets g
        else
          g.afterTriggerTargetsChosen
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
            promptIfTriggersNeedTargets
              (g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true))
          else
            (g.ceaseToExist obj.id (cause := some (.gameRule .triggeredAbility))).afterTriggerTargetsChosen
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
            promptIfTriggersNeedTargets
              (g.reverseProposedSpell (resumeContinuation := true)
                (extraLog := some s!"{g.name obj} has no legal target and can't be cast")
                (alwaysGrantPriority := true))
          else
            let objName := g.name obj
            let g := g.ceaseToExist obj.id (cause := some (.gameRule .triggeredAbility))
              |>.logMsg s!"{objName}'s triggered ability has no legal target and is removed from the stack (CR 603.3d)"
            g.afterTriggerTargetsChosen
  | .resumeTriggerModesAfterLeave p objectId remaining chosen =>
    let finishMode (g1 : Game) : Game := g1.ensureControlOwner g1.activePlayer
    if g.over || !g.stillInGame p then finishMode g
    else
      match g.findObject? objectId with
      | some obj =>
        if obj.zone != .stack then finishMode g
        else
          let tModes := g.triggerModesOf obj
          let validChosen := chosen.filter (fun i =>
            tModes[i]?.any (g.triggerModeChoosable p obj))
          let needed := remaining + (chosen.size - validChosen.size)
          let choosableLeft :=
            ((List.range tModes.size).filter (fun i =>
              !validChosen.contains i && (tModes[i]?.any (g.triggerModeChoosable p obj)))).length
          if needed == 0 then
            let sorted := validChosen.qsort (· < ·)
            let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
            match combineTriggerModes (tModes.map (fun m => g.expandEachOpponentEffect p m (some obj.id))) sorted with
            | none => finishMode g
            | some eff =>
              let g := g.changeObject obj.id (.abilityEffect (some eff))
              let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
              finishMode g
          else if choosableLeft < needed then
            let objName := g.name obj
            finishMode (g.ceaseToExist obj.id (cause := some (.gameRule .noLegalMode))
              |>.logMsg s!"{objName}'s triggered ability has too few legal modes and is removed from the stack (CR 603.3c)")
          else
            g.change (.pending (.resolutionChoice p (.triggerModes obj.id needed validChosen)))
      | none => finishMode g
  | .resumeUpToTriggerModesAfterLeave p objectId remaining chosen =>
    let finishMode (g1 : Game) : Game := g1.ensureControlOwner g1.activePlayer
    if g.over || !g.stillInGame p then finishMode g
    else
      match g.findObject? objectId with
      | some obj =>
        if obj.zone != .stack then finishMode g
        else
          let modes := g.triggerModesOf obj
          let validChosen := chosen.filter (fun i =>
            modes[i]?.any (g.triggerModeChoosable p obj))
          let remaining := remaining + (chosen.size - validChosen.size)
          let anyChoosableLeft :=
            (List.range modes.size).any (fun i =>
              !validChosen.contains i && (modes[i]?.any (g.triggerModeChoosable p obj)))
          if remaining > 0 && anyChoosableLeft then
            g.change (.pending (.resolutionChoice p (.upToTriggerModes obj.id remaining validChosen)))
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
            match combineTriggerModes (modes.map (fun m => g.expandEachOpponentEffect p m (some obj.id))) sorted with
            | none => finishMode g
            | some eff =>
              let g := g.changeObject obj.id (.abilityEffect (some eff))
              let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
              finishMode g
      | none => finishMode g
  | .resumeHawkeyeModesAfterLeave p objectId left chosen =>
    let finishMode (g1 : Game) : Game := g1.ensureControlOwner g1.activePlayer
    if g.over || !g.stillInGame p then finishMode g
    else
      match g.findObject? objectId with
      | some obj =>
        if obj.zone != .stack then finishMode g
        else
          let validChosen := chosen.filter (fun i =>
            hawkeyeModeEffects[i]?.any (g.triggerModeChoosable p obj))
          let anyMoreChoosable :=
            (List.range hawkeyeModeEffects.size).any (fun i =>
              !validChosen.contains i && (hawkeyeModeEffects[i]?.any (g.triggerModeChoosable p obj)))
          if validChosen.size < left && anyMoreChoosable then
            g.change (.pending (.resolutionChoice p (.hawkeyeModes left validChosen (some obj.id))))
          else
            let sorted := validChosen.qsort (· < ·)
            let eff : Effect :=
              if sorted.isEmpty then { body := .noop }
              else hawkeyeArrowsEffect sorted
            let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
            let g := g.changeObject obj.id (.abilityEffect (some eff))
            let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
            finishMode g
      | none => finishMode g
  | .resumeProposalCostAfterLeave p savedP =>
    if g.proposalCostPromptStillPayable p savedP then
      g.change (.pending savedP)
    else if g.proposedSpell.any (·.caster == p) then
      let g := g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true)
      if !g.over && g.pending == .none && g.continuations.isEmpty &&
          g.triggerNeedingTargets.isSome then
        g.promptTriggerTargetsIfNeeded
      else g
    else if g.over then
      g.completeActiveResolutions
    else g
  | .runAfterRandom after =>
    g.runInGameAfterRandom after (guardDeparted := true)
  | .finishEndCombatPhase rem actor cause sbaDone =>
    g.endCombatPhaseContinue rem actor cause sbaDone
  | .exileZemoBoastCards p abilityId remainingIds =>
    g.exileZemoBoastCards p abilityId remainingIds
  | .grantAdventureExilePermission controller cardId cause =>
    match g.followMovedToZone? cardId (· == .exile) with
    | some o =>
      if !g.stillInGame controller then
        g.logMsg s!"{g.name o} is exiled"
      else
        (g.createEffect (.playPermission o.id { player := controller, fromAdventure := true }) (cause := cause))
          |>.logMsg s!"{g.name o} is exiled. {(g.player controller).name} may cast it for as long as it remains exiled (CR 716.3d)"
    | none => g
  | .exileSearchedLinkedLoop p remainingIds sourceId cause pendingFromId =>
    g.exileSearchedLinkedLoop p remainingIds sourceId cause pendingFromId
  | .grantPlayUntilEndOfNextTurn p cardId cause =>
    match g.followMovedToZone? cardId (· == .exile) with
    | some moved =>
      if !g.stillInGame p then
        g.logMsg s!"{(g.player p).name} exiles {g.name moved}"
      else
        (g.createEffect (.playPermission moved.id { player := p } (turnEnds := 2)) (cause := cause))
          |>.logMsg s!"{(g.player p).name} exiles {g.name moved} and may play it until the end of their next turn"
    | none => g
  | .finishExileUntilSourceLeaves sourceId fromId =>
    g.finishExileUntilSourceLeaves sourceId fromId
  | .exileTopForPlayLoop fromPlayer caster remaining mayCastStyle cause pendingFromId =>
    g.exileTopForPlayLoop fromPlayer caster remaining mayCastStyle cause pendingFromId
  | .finishExileUntilNextEndStep controller fromId cause =>
    g.finishExileUntilNextEndStep controller fromId cause
  | .logDiscardedCount p preDiscards =>
    let discarded := g.loggedDiscards p - preDiscards
    g.logMsg s!"{(g.player p).name} discards {discarded} card(s)"
  | .logGiftTreasureGiven recipient =>
    if g.stillInGame recipient then g.logMsg s!"{(g.player recipient).name} is given a Treasure (gift)" else g
  | .logDelayedBirdSoldiersCreated controller startEventIdx =>
    if g.stillInGame controller then
      let cnt := (g.tokensCreatedSince startEventIdx).size
      g.logMsg s!"{(g.player controller).name}'s delayed triggered ability creates {cnt} Bird Soldier token(s)"
    else g
  | .resolveCascadeLoop p maxMv cause exiled pendingFromId =>
    g.resolveCascadeLoop p maxMv cause exiled pendingFromId
  | .exileUntilInstantOrSorceryLoop victim controller castTheCard cause others pendingFromId promptChoice =>
    g.exileUntilInstantOrSorceryLoop victim controller castTheCard cause others pendingFromId
      (promptChoice := promptChoice)
  | .finishGrimaDirectCast controller victim fromId others cause =>
    g.finishGrimaDirectCast controller victim fromId others cause
  | .exileFromRevealedHandAfterMove p victim fromId cardName sourceId =>
    match g.followMovedToZone? fromId (· == .exile) with
    | some ex =>
      let g := g.changeObject ex.id (.exiledBy sourceId)
      g.logMsg s!"{(g.player p).name} exiles {cardName} from {(g.player victim).name}'s hand"
    | none => g
  | .logExiledIfInExile fromId msg =>
    if (g.followMovedToZone? fromId (· == .exile)).isSome then g.logMsg msg else g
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
      g.logMsg s!"{cardName} is returned to {(g.player to).name}'s hand"
    else g
  | .finishPaySneak p spellId attackerId atkTarget cause =>
    let g := g.record (GameEvent.announced g.turnNumber spellId
      (costs := #[.sneak attackerId atkTarget]) (cause := cause))
    g.logMsg s!"{(g.player p).name} pays a sneak cost"
  | .finishPayBeamMeUp p spellId creatureId cause =>
    let g := g.record (GameEvent.announced g.turnNumber spellId
      (costs := #[.beamMeUp creatureId]) (cause := cause))
    g.logMsg s!"{(g.player p).name} pays a beam me up cost"
  | .finishMoveToOwnerGraveyardLog fromId fromZone owner cardName reason verb =>
    g.finishMoveToOwnerGraveyardLog fromId fromZone owner cardName reason verb
  | .finishSurveilHandMove p fromId cardName remainingGy cause =>
    let g :=
      if (g.followMovedToZone? fromId (· == .hand p)).isSome then
        g.logMsg s!"{(g.player p).name} puts {cardName} into their hand"
      else g
    g.surveilMoveLoop p remainingGy cause
  | .logPutOnOwnerLibrary fromId owner cardName top msgOverride =>
    if (g.followMovedToZone? fromId (· == .library owner)).isSome then
      let side := if top then "top" else "bottom"
      g.logMsg (msgOverride.getD s!"{(g.player owner).name} puts {cardName} on the {side} of their library")
    else g
  | .finishZemoBoastExileLogs p sourceId preIds =>
    let g := if g.proposedSpell.isSome then g.changeProposal (.choiceCostPaid true) else g
    let exiledCount := (preIds.filter (fun id => (g.followMovedToZone? id (· == .exile)).isSome)).size
    let g :=
      if exiledCount > 0 then
        g.logMsg s!"{(g.player p).name} exiles {exiledCount} card(s) from their graveyard"
      else g
    if g.proposedSpell.isSome then g
    else
      match g.findObject? sourceId with
      | some src => g.logMsg s!"{g.name src}'s boast ability is activated"
      | none => g
  | .markNonManaCostPaid =>
    if g.proposedSpell.isSome then g.changeProposal (.choiceCostPaid true) else g
  | .moveIdsInOrderLoop ids dest log cause placedCount prevMoved =>
    g.moveIdsInOrderLoop ids dest log cause placedCount prevMoved
  | .millOpponentsOnly opponents n cause =>
    g.millOpponentsOnly opponents n cause
  | .conniveTricksterTarget caster connive sourceId =>
    g.conniveTricksterTarget caster connive (sourceId := sourceId)
  | .topOrBottomDamageFollowup fromId owner cardName top damage sourceId =>
    let arrived := (g.followMovedToZone? fromId (· == .library owner)).isSome
    let g :=
      if arrived then
        let side := if top then "top" else "the bottom"
        g.logMsg s!"{(g.player owner).name} puts {cardName} on {side} of their library"
      else g
    if arrived && top && damage > 0 then
      g.dealDamageToPlayer owner damage (source := sourceId.bind g.damageSourceById?)
    else g
  | .gainLifePlayer p amount cause =>
    g.gainLife p amount (cause := cause)
  | .drawCardsPlayer p amount cause =>
    g.draw p amount (cause := cause)
  | .sheHulkAfterDamage p startIdx sourceId =>
    if g.damageDealtSince startIdx > 0 then
      let g := g.record (GameEvent.sheHulkDealtDamage g.turnNumber p)
      let g :=
        match sourceId with
        | some sid => g.record (GameEvent.optionalOnceActed g.turnNumber p sid)
        | none => g
      g.logMsg "The Sensational She-Hulk deals damage (only once each turn)"
    else g
  | .damageUpToOneAndPlayerLoop controller kind remaining n srcName sourceId cause startEventIdx =>
    g.damageUpToOneAndPlayerLoop controller kind remaining n srcName sourceId cause startEventIdx
  | .applyAggregatedLifelink startEventIdx cause =>
    g.applyAggregatedLifelinkSince startEventIdx (cause := cause)
  | .movePublicCardsToHandLoop p remainingIds maxLeft playerPutsStyle cause pendingCard requirePublicZone =>
    g.movePublicCardsToHandLoop p remainingIds maxLeft playerPutsStyle cause pendingCard requirePublicZone
  | .exileOpponentLibrariesLoop remainingOpps curOpp curIds movedAnyForCur pendingId =>
    g.exileOpponentLibrariesLoop remainingOpps curOpp curIds movedAnyForCur pendingId
  | .logDiscardIfInGraveyard cardId owner msg =>
    if (g.followMovedToZone? cardId (· == .graveyard owner)).isSome then g.logMsg msg else g
  | .chooseCardsToHandLoop p remainingIds cause pendingCard =>
    g.chooseCardsToHandLoop p remainingIds cause pendingCard
  | .returnOwnedCreaturesLoop p remainingIds cause srcId returnedCount pendingCard =>
    g.returnOwnedCreaturesLoop p remainingIds cause srcId returnedCount pendingCard
  | .placeSearchedHandLoop p remainingIds cause pendingCard =>
    g.placeSearchedHandLoop p remainingIds (cause := cause) (pendingCard := pendingCard)
  | .applyRiddlesToHandLoop p remainingHand toGy =>
    g.applyRiddlesToHandLoop p remainingHand toGy
  | .exileCardsLoop remainingIds cause =>
    g.exileCardsLoop remainingIds (cause := cause)
  | .logIfCountersIncreased targetId before msg =>
    g.logIfCountersIncreased targetId before msg
  | .afterTriggerTargetsChosen =>
    g.afterTriggerTargetsChosen
  | .finishAbilityResolution snap controller sourceId sagaChapter ab? alreadyResolved =>
    g.finishAbilityResolutionTail snap controller sourceId sagaChapter ab? alreadyResolved
  | .finishInspectLibraryRest p restSpec rest cause =>
    g.finishInspectLibraryRest p restSpec rest cause
  | .fightCreatures srcId destId cause =>
    match g.findObject? srcId, g.findObject? destId with
    | some src, some dest => g.fightCreatures src dest (cause := cause)
    | _, _ => g

/-- Restore a saved `Pending` decision (and optional deferred aborted-proposal
rewind) once a departure or replacement pause completes (CR 616.1 / 734.1 /
800.4a). Uses `Game.tasks` and delimited `.proposalScope` frames directly. -/
private def stepRestorePending (g : Game) (p : Pending)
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
      let g := g.rewindAbortedProposalOnLeave departed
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
      g.reverseProposedSpell (resumeContinuation := true)
    else g
  match p with
  | .none => g
  | .resolutionChoice caster (.costPicks ..)
  | .resolutionChoice caster (.chooseCostCounterKinds _ _ _ _ _ _ _ none)
  | .resolutionChoice caster (.crew ..)
  | .resolutionChoice caster (.zemoBoastExile ..)
  | .chooseTeamworkCreatures caster _
  | .sacrificePermanent caster _
  | .discardForAdditionalCost caster =>
    if g.proposalCostPromptStillPayable caster p then openPrompt g
    else reverseIfProposed g
  | .activateManaAbilities caster | .chooseX caster
  | .chooseAdditionalCost caster | .chooseKicker caster | .chooseRepeatableCost caster _
  | .chooseGift caster | .chooseTeamwork caster =>
    if !g.over && g.stillInGame caster &&
        g.proposedSpell.any (fun prop =>
          prop.caster == caster &&
            (g.findObject? prop.spellId).any (fun o =>
              if prop.kind == .turnFaceUp then o.isOnBattlefield else o.zone == .stack) &&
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
          openPromptWith (g.logMsg s!"{(g.player nextAtk).name} assigns combat damage (CR 800.4h)")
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
        openPromptWith (g.logMsg s!"{(g.player nextP).name} assigns combat damage (CR 800.4h)")
          (.assignCombatDamage nextP false)
      | none =>
        if g.pending == .none then g else g.change (.pending .none)
  | .resolutionChoice q (.tricksterLibrary caster id connive sourceId) =>
    if g.stillInGame q && g.stillInGame caster &&
        (g.findObject? id).any (fun o => o.isOnBattlefield && g.isCreature o) then
      openPrompt g
    else
      let g := g.change (.pending .none)
      let g :=
        if g.stillInGame q && g.stillInGame caster &&
            !(g.findObject? id).any (fun o => o.isOnBattlefield && g.isCreature o) then
          g.logMsg "The target is no longer legal"
        else g
      if g.stillInGame caster && connive.isSome then
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishPostStep (.conniveTricksterTarget caster connive sourceId))
        else
          g.conniveTricksterTarget caster connive (sourceId := sourceId)
      else g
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
            | .revealRandomCreatureThenBottom ctrl revealed =>
              if g.stillInGame ctrl then
                let cause := g.stashedCause
                let g := g.changes #[.afterRandom .none, .stashedCause none]
                g.putRestOnBottomRandom ctrl
                  (revealed.filter (fun id => (g.findObject? id).isSome))
                  (cause := cause)
              else
                g.changes #[.afterRandom .none, .stashedCause none]
            | _ =>
              g.changes #[.afterRandom .none, .stashedCause none]
          else if liveIds.size == 1 then
            g.autoResolveSingleChooseObjectCore liveIds[0]!
          else
            openPromptWith g (.resolveRandom (.chooseObject liveIds))
        else
          openPrompt g
      | _ => openPrompt g
    else
      let (g, nextP) := effectiveDeparted.foldl (fun (g, curP) dep =>
        if curP == .none then (g, .none)
        else g.redirectPendingAfterLeave dep (pending := curP)) (g, p)
      if nextP != .none then
        openPromptWith g nextP
      else g

/-- Single-step executor for `TaskFrame.work step` on the trampoline. -/
def stepWorkStep (g : Game) (step : WorkStep) : Game :=
  match step with
  | .shuffleThen p onDone =>
    g.shuffleThen p onDone
  | .dealDamageToPlayer p n source unpreventable cause suppressLifelink =>
    let srcObj := g.damageSourceObjFromSnapshot? source
    g.dealDamageToPlayer p (Int.ofNat n) (preventable := !unpreventable)
      (source := srcObj) (sourceSnap := source) (cause := cause)
      (suppressLifelink := suppressLifelink)
  | .dealDamageToPlayers players n source cause startEventIdx suppressLifelink =>
    let srcObj := g.damageSourceObjFromSnapshot? source
    g.dealDamageToPlayers players (Int.ofNat n) (source := srcObj) (sourceSnap := source)
      (cause := cause) (startEventIdx := startEventIdx) (suppressLifelink := suppressLifelink)
  | .dealDamageFrom sourceName source targetId n deathtouch cause suppressLifelink =>
    match g.findObject? targetId with
    | some tgt =>
      let srcObj? := g.damageSourceObjFromSnapshot? source
      g.dealDamageFrom sourceName tgt (Int.ofNat n) (deathtouch := deathtouch)
        (source := srcObj?) (sourceSnap := source) (cause := cause)
        (suppressLifelink := suppressLifelink)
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
  | .markDamageOn targetId n msg deathtouch source combat unpreventable cause skipReplace =>
    match g.findObject? targetId with
    | some tgt =>
      let srcObj := g.damageSourceObjFromSnapshot? source
      g.markDamageOn tgt (Int.ofNat n) msg (deathtouch := deathtouch) (combat := combat)
        (source := source) (sourceObj := srcObj) (unpreventable := unpreventable)
        (cause := cause) (skipReplace := skipReplace)
    | none => g
  | .dealAssignedCombatDamage startIdx =>
    g.dealAssignedCombatDamage startIdx (isResume := true)
  | .gainLife p n cause =>
    g.gainLife p n (cause := cause)
  | .addPlusOnePlusOneTo targetId n entersWith byPlayer cause =>
    match g.findObject? targetId with
    | some tgt =>
      g.addPlusOnePlusOneTo tgt n (entersWith := entersWith) (byPlayer := byPlayer)
        (cause := cause)
    | none => g
  | .addCounters targetId kind n entersWith byPlayer cause =>
    match g.findObject? targetId with
    | some tgt =>
      g.addCounters tgt kind n (entersWith := entersWith) (byPlayer := byPlayer)
        (cause := cause)
    | none => g
  | .recordPutCounters targetId kind n byPlayer cause =>
    g.recordPutCounters targetId kind n byPlayer (cause := cause)
  | .putCountersDeferredLog targetId kind n byPlayer logKind cause =>
    g.putCountersDeferredLog targetId kind n byPlayer logKind (cause := cause)
  | .logPutCounterDelta targetId kind before logKind =>
    g.logPutCounterDelta targetId kind before logKind
  | .move id dest controller verb actor faceDown? tapped
      attacking attackingTarget transformed returnedAsArtifact onlyFoodArtifact
      extraEntersWith libraryPosition fromStackTime applyHope preBattlefield
      isCopy overridePrinted adventurerCard summoningSick attachedTo enterMods cause
      lkiController? skipUnattachIds =>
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
      (lkiController? := lkiController?) (skipUnattachIds := skipUnattachIds)).1
  | .moveSimultaneousToGraveyard ids preBattlefield cause =>
    g.moveSimultaneousToGraveyard ids (preBattlefield := preBattlefield) (cause := cause)
  | .destroyPermanent targetId cause preBattlefield reason =>
    match g.findObject? targetId with
    | some tgt =>
      g.destroyPermanent tgt (preBattlefield := preBattlefield) (cause := cause) (reason := reason)
    | none => g
  | .createToken controller card tapped attacking attackingTarget applyFoodBonus extraCounters recordRecent cause count =>
    (g.createToken controller card (tapped := tapped) (attacking := attacking)
      (attackingTarget := attackingTarget) (applyFoodBonus := applyFoodBonus)
      (extraCounters := extraCounters) (recordRecent := recordRecent)
      (cause := cause) (count := count)).1
  | .createTokenBatches batches attacking attackingTarget extraCounters recordRecent cause =>
    (g.createTokenBatches batches (attacking := attacking) (attackingTarget := attackingTarget)
      (extraCounters := extraCounters) (recordRecent := recordRecent) (cause := cause)).1
  | .createTreasureTokens controller n tapped cause =>
    g.createTreasureTokens controller n (tapped := tapped) (cause := cause)
  | .createKindTokens controller kind n tapped attacking attackingTarget resetRecent cause copyEnv =>
    g.createKindTokens controller kind n (tapped := tapped) (attacking := attacking)
      (attackingTarget := attackingTarget) (resetRecent := resetRecent) (cause := cause)
      (copyEnv := copyEnv)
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
  | .afterLastPermanentEnters fromId isPlayLand attachedToHost =>
    match fromId.bind (fun id => g.followMovedToZone? id (· == .battlefield)) with
    | some entered =>
      if isPlayLand then
        let g := if entered.status.tapped then g.logMsg s!"{g.name entered} enters tapped" else g
        g.afterLandEnters entered
      else
        let g :=
          match (attachedToHost <|> entered.attachedTo).bind g.findObject? with
          | some host => g.logMsg s!"{g.name entered} enters the battlefield attached to {g.name host}"
          | none => g.logMsg s!"{g.name entered} enters the battlefield"
        g.afterPermanentEnters entered
    | none => g
  | .addExtraCombatDamageStep =>
    g.record (GameEvent.extraStepAdded g.turnNumber .combatDamage .afterCurrent
      (cause := .gameRule .stepAdvance))
  | .draw p n cause =>
    g.draw p n (cause := cause)
  | .drawOne p applied drawStepFirst cause =>
    g.drawOneWithReplacements p (applied := applied)
      (firstOfYourDrawStep? := some drawStepFirst) (cause := cause)
  | .drawSubDraws p remaining applied cause =>
    g.drawSubDraws p remaining applied (cause := cause)
  | .connive controller sourceId =>
    g.applyConnive controller sourceId
  | .finishSbaSweep moves preBattlefield stage pwMoves sagaMoves tokensOutsideBf copiesOutside illegalAuras illegalEquips illegalCreatureAtts legendGroups =>
    (g.finishSbaSweep moves preBattlefield stage pwMoves sagaMoves tokensOutsideBf
      copiesOutside illegalAuras illegalEquips illegalCreatureAtts legendGroups).1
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
  | .moveCardsToGraveyardLoop ids cause =>
    g.moveCardsToGraveyardLoop ids cause
  | .placeSearchedGraveyardLoop ids cause pendingLog =>
    g.placeSearchedGraveyardLoop ids cause pendingLog
  | .addLoreCounters sagaId n cause =>
    match g.findObject? sagaId with
    | some saga => g.addLoreCounters saga n (cause := cause)
    | none => g
  | .addLoreAfterDrawStep sagaIds =>
    g.addLoreAfterDrawStepIds sagaIds
  | .copyNontokenCreatures controller snapshots cause =>
    g.copyNontokenCreaturesStep controller snapshots cause
  | .finishArtifactCopyToken =>
    g.finishArtifactCopyTokens
  | .finishManaAbilityMountainTrigger player sourceId =>
    g.finishManaAbilityMountainTrigger player sourceId
  | .restorePending p promptLog departed rewindProposal =>
    g.stepRestorePending p promptLog departed rewindProposal
  | .closeBatch batchId startIdx =>
    g.finishOpenBatchAndLinkedExile batchId startIdx
  | .restorePausedBatch batchId startIdx wasDiscard cause snapshot closeIfOrphaned queuedLinkedExile =>
    g.restorePausedBatch batchId startIdx wasDiscard cause snapshot closeIfOrphaned queuedLinkedExile
  | .completeActivation =>
    match g.proposedSpell with
    | none => g
    | some prop =>
      match g.completeActivation prop with
      | .ok g' => g'
      | .error _ => g.reverseProposedSpell (resumeContinuation := true)
  | .finishBecomeActivated caster srcName srcId act abId srcSnap srcOrig =>
    g.becomeActivated caster srcName srcId act
      (abilityId := abId) (sourceSnapshot := srcSnap) (sourceOriginal := srcOrig)
  | .finishBecomeCast caster spellId grantPriority =>
    if g.sbaPaused then
      (g.change (.consecutivePasses 0)).chainWork (.finishBecomeCast caster spellId grantPriority)
    else if !g.over && g.stillInGame caster && (g.findObject? spellId).any (fun sp =>
        sp.zone == .stack &&
          !g.proposedSpell.any (fun prop =>
            prop.spellId == spellId &&
              prop.maxCastManaValue?.any (fun mx => g.objectManaValue sp > mx))) then
      g.becomeCast caster (g.object! spellId) (grantPriority := grantPriority)
    else if g.proposedSpell.isSome && g.hasProposalScope then
      g.reverseProposedSpell (resumeContinuation := true)
    else
      let clearChanges : Array EngineChange :=
        (if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]) ++
        (if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[])
      let g := if clearChanges.isEmpty then g else g.changes clearChanges
      if g.over || g.pending != .none then g
      else if grantPriority then g.ensureControlOwner caster
      else g
  | .finishPostCast caster grantPriority =>
    g.finishPostCast caster (grantPriority := grantPriority)
  | .finishProposedSpellCosts stage grantPriority =>
    match g.finishProposedSpellCosts stage grantPriority with
    | .ok g' => g'
    | .error _ => g.reverseProposedSpell (resumeContinuation := true)
  | .finishTurnFaceUp caster spellId =>
    g.completeTurnFaceUp caster spellId
  | .endProposalAction clearScope =>
    let g := if clearScope && g.hasProposalScope then g.change .clearProposalScope else g
    if g.hasProposalScope then g.change .endProposalAction else g
  | .payCostPickItems p abilityId sourceId pick remainingIds counterKinds =>
    g.payCostPickItems p abilityId sourceId pick remainingIds (counterKinds := counterKinds)
  | .finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource stage sinceIdx removeIndestructible removePlusOnes? loyaltyDelta? putStun =>
    g.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource stage
      (sinceIdx := sinceIdx)
      (removeIndestructible := removeIndestructible)
      (removePlusOnes := removePlusOnes?)
      (loyaltyDelta := loyaltyDelta?)
      (putStun := putStun)
  | .finishPostLoyaltyActivated caster srcName srcId act abId srcSnap srcOrig =>
    g.finishPostLoyaltyActivated caster srcName srcId act abId srcSnap srcOrig
  | .finishActivateManaAbilityPicks p id oname mana remainingPicks remainingCostIds tap sacrificeSelf activatedIdx restriction damageYou isMountain prevPending exileSelf powerUp exhaust riders exileFromZone? discardSelf exileSymIds extraEffect? removeIndestructible removePlusOnesCount crewIds putStunOnSource crewPower? =>
    g.finishActivateManaAbilityPicks p id oname mana remainingPicks remainingCostIds tap sacrificeSelf activatedIdx restriction damageYou isMountain prevPending
      (exileSelf := exileSelf) (powerUp := powerUp) (exhaust := exhaust) (riders := riders)
      (exileFromZone? := exileFromZone?) (discardSelf := discardSelf) (exileSymIds := exileSymIds)
      (extraEffect? := extraEffect?) (removeIndestructible := removeIndestructible)
      (removePlusOnesCount := removePlusOnesCount) (crewIds := crewIds)
      (putStunOnSource := putStunOnSource) (crewPower? := crewPower?)
  | .finishActivateManaAbilityPostSac p id oname srcSnap mana tap activatedIdx restriction damageYou isMountain prevPending powerUp exhaust riders extraEffect? =>
    g.finishActivateManaAbilityPostSac p id oname srcSnap mana tap activatedIdx restriction damageYou isMountain prevPending
      (powerUp := powerUp) (exhaust := exhaust) (riders := riders) (extraEffect? := extraEffect?)
  | .runModalManaEffect p sourceId eff =>
    g.applyUnifiedAbility p eff #[] (some sourceId)
  | .finishBeginRecruit p =>
    g.finishBeginRecruit p
  | .finishDrawThenBeginDiscard p discardRounds =>
    g.beginDiscardCards #[p] discardRounds
  | .finishConniveDraws controller extraDraws conniveDrawCause stage =>
    g.finishConniveDraws controller extraDraws conniveDrawCause stage
  | .amass controller subtype n attach cause =>
    g.amass controller subtype n (attach := attach) (cause := cause)
  | .finishAmassOn controller armyId subtype n attach stage cause =>
    g.finishAmassOn controller armyId subtype n (attach := attach) (stage := stage) (cause := cause)
  | .finishFreshAmass controller subtype n attach cause startEventIdx =>
    g.finishFreshAmass controller subtype n attach (cause := cause) (startEventIdx := startEventIdx)
  | .finishPlaceSearched p fromId name tapped _ =>
    g.finishPlaceSearched p fromId name tapped
  | .placeSearchedBatch p remainingIds tapped cause entered preBattlefield extraEntersWith =>
    g.placeSearchedBatch p remainingIds tapped (cause := cause)
      (entered := entered) (preBattlefield := preBattlefield)
      (extraEntersWith := extraEntersWith)
  | .finishSearchAfterPlace p fromId dest after fromLibrary handRest cause =>
    g.finishSearchAfterPlace p fromId dest after fromLibrary handRest cause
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
  | .finishDiscardForDrawMay p n =>
    g.finishDiscardForDrawMay p n
  | .finishSacArtifactOrDiscardDraw p n =>
    g.finishSacArtifactOrDiscardDraw p n
  | .finishChooseDiscardCard p card remaining =>
    g.finishChooseDiscardCard p card remaining
  | .finishRecruitDiscard p isLand =>
    g.finishRecruitDiscard p isLand
  | .finishPutLandFromHand fromId =>
    g.finishPutLandFromHand fromId
  | .finishBeginOnBattlefield fromId remainingIds =>
    g.finishBeginOnBattlefield fromId remainingIds
  | .loseLifeAfterDraw p life cause =>
    g.loseLife p life (cause := cause)
  | .continueSpellModes controller modeEffects remainingTargets castFromGraveyard kicked giftPromised chosenX sourceId skippedOptionalSlots lastKnownPower lastKnownToughness =>
    g.runSpellModesAndEmpower controller modeEffects remainingTargets castFromGraveyard kicked giftPromised chosenX sourceId skippedOptionalSlots lastKnownPower lastKnownToughness
  | .empowerJace controller n stage targetId cause =>
    g.empowerJaceStep controller n stage targetId cause
  | .destroyPermanentsLoop remainingIds allCandidates countNote obGainLifeFor logMsgAfter preBattlefield cause =>
    g.destroyPermanentsLoop remainingIds
      (allCandidates := allCandidates) (countNote := countNote)
      (obGainLifeFor := obGainLifeFor) (logMsgAfter := logMsgAfter)
      (preBattlefield := preBattlefield) (cause := cause)
  | .sacrificePermanentsLoop remaining preBattlefield cause createBeastFor passiveLog =>
    g.sacrificePermanentsLoop remaining
      (preBattlefield := preBattlefield) (cause := cause)
      (createBeastFor := createBeastFor) (passiveLog := passiveLog)
  | .putToBattlefieldLoop controller remainingIds enteredFromIds useCardOwner haste tapped isLandEnters onlyFoodArtifact entryLog cause preBattlefield =>
    g.putToBattlefieldLoop controller remainingIds
      (enteredFromIds := enteredFromIds) (useCardOwner := useCardOwner)
      (haste := haste) (tapped := tapped) (isLandEnters := isLandEnters)
      (onlyFoodArtifact := onlyFoodArtifact) (entryLog := entryLog) (cause := cause)
      (preBattlefield := preBattlefield)
  | .returnLinkedExileLoop remainingIds cause enteredFromIds preBattlefield pendingLog =>
    g.returnLinkedExileLoop remainingIds (cause := cause)
      (enteredFromIds := enteredFromIds) (preBattlefield := preBattlefield)
      (pendingLog := pendingLog)
  | .putShadowCounter targetId =>
    match g.findObject? targetId with
    | some o => g.putShadowCounter o
    | none => g
  | .finishShadowCounter targetId before =>
    g.finishShadowCounter targetId before
  | .finishLinkedExileMove remainingIds preBattlefield pendingLog enteredFromIds =>
    if preBattlefield.isSome || pendingLog.isSome || !enteredFromIds.isEmpty then
      g.runLinkedExileBatch remainingIds preBattlefield pendingLog enteredFromIds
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
    if allMatches then
      let pred : GameObject → Bool :=
        if types.isEmpty then (g.isPermanentCard ·)
        else (fun o => types.any (g.hasType o ·))
      g.finishMillThenPutFromPublic p preIds pred maxPut cause
    else
      let pred : ObjectId → GameObject → Bool :=
        if !types.isEmpty then (fun _ o => types.any (g.hasType o ·))
        else (fun preId _ => matchedPreIds.contains preId)
      g.finishMillChooseForHand p preIds pred max mustOne (cause := cause)
  | .finishPostStep step =>
    g.stepPostStep step
  | .setLife p life msg cause =>
    g.setLife p life msg (cause := cause)
  | .logMessage msg =>
    g.logMsg msg
  | .counterStackSpell spellId exilePermanent grantFreeCast ctrl cause postMove name =>
    if postMove then
      g.finishCounterStackSpell spellId grantFreeCast ctrl (cause.getD (.gameRule .spellCast)) name
    else
      g.counterStackSpell spellId exilePermanent grantFreeCast ctrl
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
      let preTasks := g.tasks
      let preEvIdx := g.events.size
      let base := g.tasks.size
      let g := (g.change (.postCastCleanup (some cleanup))).runPostCastCleanup
      let stop := Game.adjustStopDepth preTasks g.events preEvIdx base
      let g := g.runUntilIdleOrPromptFwd stop
      if g.pending == .none && g.afterRandom == .none then g.popEmptyTopContinuationFrames else g
  | .continueCheckpointReplay st =>
    let quiet := st.suppressInteractive || g.over || g.suppressInteractiveReplay
    let g := g.replayKeptStreamCore { st with suppressInteractive := quiet }
      (runBatch := if quiet then
        (fun g0 f =>
          (g0.withBatchCore none f (suppressInteractive := true)).flushQueuedLinkedExile
            (suppressInteractive := true))
      else
        (fun g0 f => g0.withBatch none f))
    let hasMoreReplay := g.tasks.any fun
      | .work (.continueCheckpointReplay _) => true
      | _ => false
    if g.players.any (·.leftTheGame) && !g.sbaPaused && !hasMoreReplay then
      g.reconcilePostReplayDepartures (suppressInteractive := quiet)
    else g
  | .phaseOutPermanentsLoop remainingIds cause preSnaps preCtrls reconcile =>
    g.phaseOutPermanentsLoop remainingIds (cause := cause) (preSnaps := preSnaps)
      (preCtrls := preCtrls) (reconcile := reconcile)
  | .phaseInControlled p includeTeammates =>
    g.phaseInControlled p (includeTeammates := includeTeammates)
  | .phaseInControlledLoop remainingIds cause preCtrls reconcile allowDirectSingle =>
    g.phaseInControlledLoop remainingIds (cause := cause) (preCtrls := preCtrls)
      (reconcile := reconcile) (allowDirectSingle := allowDirectSingle)

end Game
end Mtg.Engine
