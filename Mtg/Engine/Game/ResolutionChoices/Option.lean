import Mtg.Engine.Card.PrintOracle
import Mtg.Engine.Game.ResolutionChoices.Common

/-!
# Option-Selection Choice Handler (`Game.ResolutionChoices.Option`)

`answerChooseOption`, compiling in parallel with `CastAndProposal` and
`BoolAndObjects`.
-/

namespace Mtg.Engine
namespace Game

private def patchMeldLibOrderTask (tasks : Array TaskFrame) (permId : ObjectId)
    (aCloserToTop : Bool) : Array TaskFrame :=
  let rec go (i : Nat) (hi : i ≤ tasks.size) : Array TaskFrame :=
    match i with
    | 0 => tasks
    | i' + 1 =>
      match tasks[i']'(by omega) with
      | .work (.move mid dest ctrl verb actor fd tapped atk atkTgt tr retArt onlyFood extra lpos fst ah preBf isC op adv ss att em c lki sk co etb attP mc none) =>
        if mid == permId then
          tasks.set i' (.work (.move mid dest ctrl verb actor fd tapped atk atkTgt tr retArt onlyFood extra lpos fst ah preBf isC op adv ss att em c lki sk co etb attP mc (some aCloserToTop))) (by omega)
        else go i' (by omega)
      | _ => go i' (by omega)
  go tasks.size (Nat.le_refl _)

@[noinline] private def answerChooseOptionMode (g : Game) (p : PlayerId)
    (target : ModeChoiceTarget) (available : Array Nat) (answer : ChoiceAnswer) :
    Except String Game := do
  match target with
  | .interp isLibrary topLabel cardId? recordDilemma _ _ =>
    let idx? : Option Nat :=
      match answer with
      | .mode i => some i
      | .accept => if isLibrary then some 0 else none
      | .decline =>
        if isLibrary then some 1
        else if topLabel == "forage" || topLabel == "optionalExtraVote" then some 2
        else none
      | _ => none
    match idx? with
    | none =>
      if answer == .decline && available.isEmpty then
        return g.deliverInterpDecline.finishResolutionChoice
      throw (if isLibrary then "Choose top or bottom" else "Choose a mode")
    | some idx =>
      if !available.isEmpty && !available.contains idx then
        throw "That mode cannot be chosen"
      let g := if recordDilemma then g.record (GameEvent.facedDilemma g.turnNumber p) else g
      let hasBranch := g.topInterp?.any fun st =>
        match st.stack.back? with
        | some (.chooseBranch ..) | some (.afterLibraryTopBottom ..)
        | some (.councilsDilemmaVote ..) | some (.afterFaceDownFaceUpPileChoice ..)
        | some (.afterLilianaChoosePile ..) | some (.ext (.changeRoomDoorChoice ..))
        | some (.ext (.auraSwapAttachAny ..)) => true
        | _ => false
      if hasBranch then
        return (g.deliverModeChoice idx).finishResolutionChoice
      else if isLibrary then
        match cardId?.bind g.findObject? with
        | some o =>
          if o.isOnBattlefield then
            let pos : LibraryPosition := if idx == 0 then .top else .bottom
            let side := if idx == 0 then "top" else "the bottom"
            let (g, _) := g.move o.id (.library o.owner) none (libraryPosition := some pos)
            let g :=
              if (g.followMovedToZone? o.id (· == .library o.owner)).isSome then
                g.logMsg s!"{g.playerName o.owner} puts {g.name o} on {side} of their library"
              else g
            return g.finishResolutionChoice
          else return g.finishResolutionChoice
        | none => return g.finishResolutionChoice
      else
        return g.finishResolutionChoice
  | .stackTrigger objId minTotal maxTotal chosen =>
    let commitModes (g : Game) (obj : GameObject) (modes : Array Effect) (picked : Array Nat) : Game :=
      if picked.isEmpty then
        let noop : Effect := { body := .noop }
        let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := #[]))
        let g := g.changes #[
          .object obj.id (.abilityEffect (some noop)),
          .stackEntry obj.id (.targetsAnnounced true)]
        g.finishResolutionChoice
      else
        let sorted := picked.qsort (· < ·)
        let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
        let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := some obj.id))
        let distinctTgts :=
          (obj.triggeredAbility.bind (·.modalSpec?) |>.orElse (fun _ => obj.abilityEffect.bind (·.modalSpec?))).any
            (·.distinctTargetsAcrossModes)
        match combineTriggerModes (modes.map (fun m => g.expandEachOpponentEffect p m (some obj.id) (sourceId := obj.sourceId))) sorted (distinctTargets := distinctTgts) with
        | none => g.finishResolutionChoice
        | some eff =>
          let g := g.changeObject obj.id (.abilityEffect (some eff))
          let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
          g.finishResolutionChoice
    match answer with
    | .mode idx =>
      let some obj := g.findObject? objId | return g.finishResolutionChoice
      let modes := g.triggerModesOf obj
      let some e := modes[idx]? |
        throw "No such mode (CR 700.2)"
      if chosen.contains idx then throw "That mode was already chosen (CR 700.2d)"
      if !g.triggerModeChoosable p obj e then
        throw "That mode has no legal target (CR 603.3c / 700.2b)"
      let g := g.logMsg s!"{g.playerName p} chooses mode {idx + 1} ({e.toNotation})"
      let chosen := chosen.push idx
      let maxEff := Nat.min maxTotal modes.size
      let choosableLeft :=
        ((List.range modes.size).filter fun i =>
          !chosen.contains i && modes[i]?.any (g.triggerModeChoosable p obj)).length
      let stillNeeded := minTotal - chosen.size
      if stillNeeded > choosableLeft then
        let g := g.ceaseToExist objId (cause := some (.gameRule .noLegalMode))
        let g := g.logMsg
          s!"{g.name obj} has fewer than {minTotal} modes that can be chosen and is removed from the stack (CR 603.3c / 700.2b)"
        return g.finishResolutionChoice
      else if chosen.size < maxEff && choosableLeft > 0 then
        return g.change (.pending (.resolutionChoice p (.chooseOption (.mode
          (.stackTrigger objId minTotal maxEff chosen) #[]
          (ModeChoiceTarget.triggerModePrompt minTotal maxEff chosen.size)))))
      else
        return commitModes g obj modes chosen
    | .decline =>
      let some obj := g.findObject? objId | return g.finishResolutionChoice
      let modes := g.triggerModesOf obj
      let isOptModal :=
        (obj.triggeredAbility.bind (·.modalSpec?) |>.orElse (fun _ => obj.abilityEffect.bind (·.modalSpec?))).any
          (·.optional)
      if chosen.size ≥ minTotal || (chosen.isEmpty && isOptModal) then
        return commitModes g obj modes chosen
      else
        let choosableLeft :=
          ((List.range modes.size).filter fun i =>
            !chosen.contains i && modes[i]?.any (g.triggerModeChoosable p obj)).length
        if choosableLeft ≥ minTotal - chosen.size then
          throw "Choose a mode"
        let g := g.ceaseToExist objId (cause := some (.gameRule .noLegalMode))
        let g := g.logMsg
          s!"{g.name obj} has no remaining choosable modes and is removed from the stack (CR 603.3c / 700.2b)"
        return g.finishResolutionChoice
    | _ =>
      throw (if chosen.size ≥ minTotal then "Choose a mode, or decline to finish" else "Choose a mode")
  | .stackTriggerUnused objId srcIdOpt lifetime =>
    match answer with
    | .mode idx =>
      if !available.contains idx then
        throw (if lifetime then "That mode has already been chosen"
          else "That mode has already been chosen this turn")
      let g :=
        match srcIdOpt with
        | some sid => g.record (GameEvent.triggerModeChosen g.turnNumber sid idx (lifetime := lifetime))
        | none => g
      let g :=
        match g.findObject? objId with
        | some obj =>
          let g := g.record (GameEvent.announced g.turnNumber objId (modes := #[idx]))
          match (g.triggerModesOf obj)[idx]? with
          | some m =>
            if m.requiresTarget then
              let eff := g.expandEachOpponentEffect p m (some obj.id) (sourceId := obj.sourceId)
              g.changeObject obj.id (.abilityEffect (some eff))
            else g
          | none => g
        | none => g
      let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := some objId))
      let g := g.logMsg s!"{g.playerName p} chooses mode {idx + 1}"
      return g.finishResolutionChoice
    | .decline =>
      if available.isEmpty then return g.finishResolutionChoice
      else throw "Choose an unused mode"
    | _ => throw "Choose an unused mode"
  | .replaceDraw optional applied firstOfYourDrawStep origCause replCause =>
    match answer with
    | .mode 0 => return (g.applyReplaceDrawRevealUntil p true replCause).finishResolutionChoice
    | .mode 1 => return (g.applyReplaceDrawRevealUntil p false replCause).finishResolutionChoice
    | .decline =>
      if optional then
        return (g.drawOneWithReplacements p (applied := applied)
          (firstOfYourDrawStep? := some firstOfYourDrawStep) (cause := origCause)).finishResolutionChoice
      else throw "Choose land (mode 0) or nonland (mode 1)"
    | _ => throw "Choose land (mode 0), nonland (mode 1), or decline"
  | .meldLibraryOrder permId cardAName cardBName =>
    let aCloserToTop? : Option Bool :=
      match answer with
      | .mode 0 | .accept => some true
      | .mode 1 | .decline => some false
      | _ => none
    match aCloserToTop? with
    | none =>
      throw s!"Choose 0 ({cardAName} closer to top) or 1 ({cardBName} closer to top)"
    | some aCloserToTop =>
      -- CR 401.4: The owner puts the cards into their library in their chosen relative order
      -- without revealing that order to other players.
      let g := g.logMsg s!"{g.playerName p} orders the melded cards in their library"
      let nextTasks := patchMeldLibOrderTask g.tasks permId aCloserToTop
      let g := if nextTasks != g.tasks then g.change (.setTasks nextTasks) else g
      return g.finishResolutionChoice

@[noinline] def answerChooseOptionBasic (g : Game) (p : PlayerId)
    (kind : OptionChoiceKind) (answer : ChoiceAnswer) : Except String Game := do
  match kind with
  | .subtype types mustBeInList _ writeToBuddyList secretOnSource? noteOnSource? setChosenOnSource? =>
    let applySubtype (g : Game) (sub : CardSubtype) : Game :=
      match setChosenOnSource? with
      | some sid =>
        let srcName := ((g.findObject? sid).map g.name).getD "source"
        let g :=
          if (g.findObject? sid).isSome then g.changeObject sid (.chosenCreatureType (some sub))
          else g
        (g.logMsg s!"{g.playerName p} chooses {sub.englishName} for {srcName}").finishResolutionChoice
      | none =>
      match secretOnSource? with
      | some (sid, chooser) =>
        let g :=
          if (g.findObject? sid).isSome then
            (g.changeObject sid (.chosenCreatureType (some sub)))
              |>.changeObject sid (.secretChooser (some chooser))
          else g
        (g.logMsg s!"{g.playerName p} secretly chooses a creature type").finishResolutionChoice
      | none =>
      let g :=
        match noteOnSource? with
        | some sid => g.changeObject sid (.addNotedCreatureType sub)
        | none => g
      if writeToBuddyList then
        ((g.changePlayer p (.addBuddyListType sub)).logMsg
          s!"{g.playerName p} writes {sub.englishName} on their buddy list").finishResolutionChoice
      else
        let g := g.logMsg s!"{g.playerName p} chooses {sub}"
        match g.deliverStepOutcomeToInterp? { chosenSubtype? := some sub, succeeded := true } with
        | some g' => g'.finishResolutionChoice
        | none =>
          if mustBeInList then (g.returnCreaturesNotOfType sub).finishResolutionChoice
          else
            let n := ((g.creaturesControlledBy p).filter (fun o => g.hasSubtype o sub)).size
            (g.createTreasureTokens p n).finishResolutionChoice
    match answer with
    | .mode idx =>
      let some sub := types[idx]? | throw "No such subtype"
      return applySubtype g sub
    | .name t =>
      let some sub := CardSubtype.ofOracle? t |
        throw (if mustBeInList then "Choose a valid listed subtype" else "Choose a creature type")
      if mustBeInList then
        if !types.contains sub then throw "Choose a valid listed subtype"
      else
        if !sub.isCreatureType then throw "Choose an existing creature type"
      return applySubtype g sub
    | .decline =>
      if types.isEmpty then return g.finishResolutionChoice
      else throw "Choose a creature type"
    | _ => throw "Choose a creature type"
  | .cardType opts prompt =>
    let applyCardType (g : Game) (ct : CardType) : Game :=
      let g := g.logMsg s!"{g.playerName p} chooses {ct.oracleWord}"
      match g.deliverStepOutcomeToInterp? { chosenCardType? := some ct, succeeded := true } with
      | some g' => g'.finishResolutionChoice
      | none => g.finishResolutionChoice
    match answer with
    | .mode idx =>
      let some ct := opts[idx]? | throw s!"Choose a valid card type ({prompt})"
      return applyCardType g ct
    | .name nm =>
      let key := nm.trimAscii.toString.toLower
      let some ct := opts.find? (fun c => c.oracleWord.toLower == key)
        | throw s!"{nm} is not a valid choice ({prompt})"
      return applyCardType g ct
    | .decline =>
      if opts.isEmpty then return g.finishResolutionChoice
      else throw s!"Choose a card type ({prompt})"
    | _ => throw s!"Choose a card type ({prompt})"
  | .parity _ =>
    match answer with
    | .mode m =>
      if m > 1 then throw "Choose 0 for even or 1 for odd"
      let g := g.logMsg s!"{g.playerName p} chooses {if m == 0 then "even" else "odd"}"
      match g.deliverStepOutcomeToInterp? { chosenParity? := some (m == 1), succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none => return g.finishResolutionChoice
    | _ => throw "Choose even (0) or odd (1)"
  | .landOrNonland _ =>
    let isLand? : Option Bool :=
      match answer with
      | .mode 0 => some true
      | .mode 1 => some false
      | .name s =>
        match s.trimAscii.toString.toLower with
        | "land" => some true
        | "nonland" => some false
        | _ => none
      | _ => none
    match isLand? with
    | some wantLand =>
      let g := g.logMsg s!"{g.playerName p} chooses {if wantLand then "land" else "nonland"}"
      match g.deliverStepOutcomeToInterp? { chosenLandOrNonland? := some wantLand, succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none => return g.finishResolutionChoice
    | none => throw "Choose land (0) or nonland (1)"
  | .leftOrRight _ =>
    let isRight? : Option Bool :=
      match answer with
      | .mode 0 => some false
      | .mode 1 => some true
      | .name s =>
        match s.trimAscii.toString.toLower with
        | "left" => some false
        | "right" => some true
        | _ => none
      | _ => none
    match isRight? with
    | some dirRight =>
      let g := g.logMsg s!"{g.playerName p} chooses {if dirRight then "right" else "left"}"
      match g.deliverStepOutcomeToInterp? { chosenDirectionRight? := some dirRight, succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none => return g.finishResolutionChoice
    | none => throw "Choose left (0) or right (1)"
  | .keyword id options _ =>
    match answer with
    | .mode idx =>
      let some kw := options[idx]? | throw "No such choice"
      match g.findObject? id with
      | some o =>
        if o.isOnBattlefield then
          let g := g.logMsg s!"{g.playerName p} chooses {ToOracle.toOracle {} kw}"
          return (g.grantKeywordsUntilEot o #[kw]).finishResolutionChoice
        else return g.finishResolutionChoice
      | none => return g.finishResolutionChoice
    | .decline =>
      if options.isEmpty then return g.finishResolutionChoice
      else throw "Choose one of the keywords"
    | _ => throw "Choose one of the keywords"
  | .player players requiredLiveObject? _ =>
    match answer with
    | .mode idx =>
      let some pid := players[idx]? | throw "No such player"
      match g.deliverStepOutcomeToInterp? { players := #[pid], succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none =>
        match requiredLiveObject? with
        | some cid => return (g.applyBlackGateUnblockable cid pid).finishResolutionChoice
        | none => return g.finishResolutionChoice
    | .decline =>
      if players.isEmpty then return g.deliverInterpDecline.finishResolutionChoice
      else throw "Choose a player"
    | _ => throw "Choose a player"
  | .chooseTransformOpponent permId opponents =>
    match answer with
    | .mode idx =>
      let some pid := opponents[idx]? | throw "No such opponent"
      let g :=
        match g.findObject? permId with
        | some o =>
          if o.isOnBattlefield then
            (g.changeObject permId (.chosenPlayer (some pid))).logMsg
              s!"{g.playerName p} chooses {g.playerName pid} for {g.name o}"
          else g
        | none => g
      return g.finishResolutionChoice
    | .decline =>
      if opponents.isEmpty then return g.finishResolutionChoice
      else throw "Choose an opponent"
    | _ => throw "Choose an opponent"
  | .color manaLeft restriction? prompt addSpec =>
    if manaLeft > 0 then
      if answer == .decline && addSpec.options.isEmpty then
        return g.finishResolutionChoice
      let chosenType? : Option ManaType :=
        match answer with
        | .mode idx => addSpec.options[idx]?
        | .name s =>
          let low := s.trimAscii.toString.toLower
          addSpec.options.find? fun
            | .colored c => c.englishName.toLower == low
            | .colorless => low == "colorless"
        | _ => none
      let some mt := chosenType? | throw s!"Choose a color for the mana ({prompt})"
      let perPick := max 1 addSpec.perPick
      let src? := addSpec.sourceId <|> (g.currentResolvingContext?.bind Prod.fst)
      let srcObj? := src?.bind g.findObject?
      let isTreasure := srcObj?.any (g.hasSubtype · .treasure)
      let isArtifact := srcObj?.any (g.hasType · .artifact)
      let isCreature := srcObj?.any (g.isCreature ·)
      let isSnow := srcObj?.any (g.hasSupertype · .snow)
      let isLegendary := srcObj?.any (g.hasSupertype · .legendary)
      let units : Array ManaUnit := Array.replicate perPick
        { mana := mt, source := src?, restriction := restriction?,
          fromTreasure := isTreasure, fromArtifact := isArtifact, fromCreature := isCreature,
          fromSnow := isSnow, fromLegendary := isLegendary,
          riders := addSpec.riders, keepUntilEndOfTurn := addSpec.dontLoseUntilEot,
          keepUntilEndOfCombat := addSpec.dontLoseUntilEndOfCombat }
      let g := g.addManaUnits p units (cause := addSpec.cause?)
      let suffix := match restriction? with | some u => s!" ({u.label})" | none => ""
      let manaSym := String.intercalate "" (List.replicate perPick (toString mt))
      let g := g.logMsg s!"{g.playerName p} adds {manaSym}{suffix}"
      let g :=
        if manaLeft == 1 && addSpec.damageYou > 0 then
          g.dealDamageToPlayer p addSpec.damageYou
            (source := src?.bind g.damageSourceById?) (cause := addSpec.cause?)
        else g
      if manaLeft > 1 then
        let nextSpec :=
          if addSpec.distinctColors then
            { addSpec with options := addSpec.options.filter (· != mt) }
          else addSpec
        let nextPrompt :=
          if addSpec.distinctColors then
            let parts := nextSpec.options.mapIdx fun i t =>
              let label := match t with | .colored c => c.englishName | .colorless => "colorless"
              s!"{i} {label}"
            s!"choose a different color: {String.intercalate ", " parts.toList}"
          else prompt
        return g.change (.pending (.resolutionChoice p
          (.chooseOption (.color (manaLeft - 1) restriction? nextPrompt nextSpec))))
      let g :=
        match mt with
        | .colored col =>
          (g.deliverStepOutcomeToInterp? { chosenColor? := some col, succeeded := true }).getD g
        | .colorless => g
      return g.finishResolutionChoice
    else
      match answer with
      | .mode idx =>
        if idx == 5 && addSpec.allowColorless then
          let g := g.logMsg s!"{g.playerName p} chooses colorless"
          match g.deliverStepOutcomeToInterp? { chosenColor? := none, succeeded := true } with
          | some g' => return g'.finishResolutionChoice
          | none => return g.finishResolutionChoice
        let some col := Color.all[idx]?
          | throw (if addSpec.allowColorless then "Choose white, blue, black, red, green (0-4), or colorless (5 / decline)"
              else "Choose white, blue, black, red, or green (0-4)")
        let g := g.logMsg s!"{g.playerName p} chooses {col.englishName}"
        match g.deliverStepOutcomeToInterp? { chosenColor? := some col, succeeded := true } with
        | some g' => return g'.finishResolutionChoice
        | none => return g.finishResolutionChoice
      | .decline =>
        if addSpec.allowColorless then
          let g := g.logMsg s!"{g.playerName p} chooses colorless"
          match g.deliverStepOutcomeToInterp? { chosenColor? := none, succeeded := true } with
          | some g' => return g'.finishResolutionChoice
          | none => return g.finishResolutionChoice
        else
          throw "Choose a color (mode 0-4 or color name)"
      | .name s =>
        let low := s.trimAscii.toString.toLower
        if low == "colorless" && addSpec.allowColorless then
          let g := g.logMsg s!"{g.playerName p} chooses colorless"
          match g.deliverStepOutcomeToInterp? { chosenColor? := none, succeeded := true } with
          | some g' => return g'.finishResolutionChoice
          | none => return g.finishResolutionChoice
        let some col := Color.all.find? (fun c => c.englishName.toLower == low) | throw "Choose a color"
        let g := g.logMsg s!"{g.playerName p} chooses {col.englishName}"
        match g.deliverStepOutcomeToInterp? { chosenColor? := some col, succeeded := true } with
        | some g' => return g'.finishResolutionChoice
        | none => return g.finishResolutionChoice
      | _ => throw (if addSpec.allowColorless then "Choose a color (0-4) or decline for colorless"
          else "Choose a color (mode 0-4 or color name)")
  | .chooseCommanderColor cmdId rem =>
    let chosenColor? : Option Color :=
      match answer with
      | .mode idx => Color.all[idx]?
      | .name s =>
        let low := s.trimAscii.toString.toLower
        Color.all.find? (fun c => c.englishName.toLower == low)
      | _ => none
    match chosenColor? with
    | none =>
      match answer with
      | .mode _ => throw "Choose white, blue, black, red, or green (0-4)"
      | .name _ => throw "Choose a color"
      | _ => throw "Choose a color (mode 0-4 or color name)"
    | some col =>
      let cmdName := ((g.findObject? cmdId).map g.name).getD "commander"
      let g := g.changePlayer p (.addCommanderColorIdentity col)
      let g := g.createEffect
        (.layered (.chooseColorCommander p) (.colors .set (ColorSet.singleton col) ColorSet.empty) .indefinite)
        (cause := some (.gameRule .staticAbility)) (reconcileControl := false)
      let g := g.logMsg s!"{g.playerName p} chooses {col.englishName} for {cmdName}"
      return g.continuePregameCommanderColors rem
  | .gollumChooseKind owner opps =>
    let chosenIsLand? : Option Bool :=
      match answer with
      | .mode 0 => some true
      | .mode 1 => some false
      | .name s =>
        let sl := s.trimAscii.copy.toLower
        if sl == "land" then some true
        else if sl == "nonland" then some false
        else none
      | _ => none
    match chosenIsLand? with
    | none => throw "Choose land (mode 0) or nonland (mode 1)"
    | some chosenIsLand =>
      let kindWord := if chosenIsLand then "land" else "nonland"
      let g := g.logMsg s!"{g.playerName p} chooses {kindWord}"
      let liveOpps := opps.filter g.stillInGame
      match liveOpps.toList with
      | [] =>
        let g := (g.deliverStepOutcomeToInterp? { succeeded := false }).getD g
        return g.finishResolutionChoice
      | [opp] =>
        return g.beginResolutionChoice opp
          (.chooseOption (.gollumOppGuess owner chosenIsLand))
          s!"{g.playerName opp} guesses whether the top card of {g.playerName owner}'s library is {kindWord} (0 yes, 1 no)"
      | _ =>
        return g.beginResolutionChoice p
          (.chooseOption (.gollumChooseOpponent owner chosenIsLand liveOpps))
          s!"{g.playerName p} chooses an opponent to guess whether the top card of {g.playerName owner}'s library is {kindWord}"
  | .gollumChooseOpponent owner chosenIsLand opps =>
    let kindWord := if chosenIsLand then "land" else "nonland"
    match answer with
    | .decline =>
      if opps.isEmpty then
        let g := (g.deliverStepOutcomeToInterp? { succeeded := false }).getD g
        return g.finishResolutionChoice
      else throw "Choose an opponent to guess"
    | _ =>
      let chosenOpp? : Option PlayerId :=
        match answer with
        | .mode idx => opps[idx]?
        | .name s => opps.find? (fun pid => (g.playerName pid).toLower == s.trimAscii.copy.toLower)
        | _ => none
      match chosenOpp? with
      | none => throw "Choose an opponent to guess"
      | some opp =>
        if !g.stillInGame opp then throw "That opponent is no longer in the game"
        let g := g.logMsg s!"{g.playerName p} chooses {g.playerName opp}"
        return g.beginResolutionChoice opp
          (.chooseOption (.gollumOppGuess owner chosenIsLand))
          s!"{g.playerName opp} guesses whether the top card of {g.playerName owner}'s library is {kindWord} (0 yes, 1 no)"
  | .gollumOppGuess owner chosenIsLand =>
    let oppGuessedYes? : Option Bool :=
      match answer with
      | .mode 0 | .accept => some true
      | .mode 1 | .decline => some false
      | .name s =>
        let sl := s.trimAscii.copy.toLower
        if sl == "yes" || sl == "true" then some true
        else if sl == "no" || sl == "false" then some false
        else none
      | _ => none
    match oppGuessedYes? with
    | none => throw "Guess yes (mode 0 / accept) or no (mode 1 / decline)"
    | some oppGuessedYes =>
      let topCard? := (g.findPlayer? owner).bind (·.library.back?) |>.bind g.findObject?
      let (g, guessedRight) : Game × Bool :=
        match topCard? with
        | none =>
          -- LTR ruling 12919: if owner's library is empty, opponent's guess is never right.
          (g.logMsg s!"{g.playerName owner}'s library is empty; {g.playerName p}'s guess is wrong", false)
        | some top =>
          let topIsLand := g.isLand top
          let matchesKind := topIsLand == chosenIsLand
          let right := oppGuessedYes == matchesKind
          -- LTR ruling 13021: reveal the top card even if the opponent guessed right.
          let g := g.record (GameEvent.revealed g.turnNumber owner #[top.id])
          let g := g.logMsg s!"{g.playerName owner} reveals {g.name top} from the top of their library ({if right then "guessed right" else "guessed wrong"})"
          (g, right)
      let g := (g.deliverStepOutcomeToInterp? { succeeded := guessedRight }).getD g
      return g.finishResolutionChoice
  | _ => return g

@[noinline] private def answerChooseOptionCounters (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (kind : OptionChoiceKind)
    (answer : ChoiceAnswer) : Except String Game := do
  match kind with
  | .counterKind tid kinds remIds chosen pick sourceId? nextInstr? restPicks paidTimes canDecline =>
    match answer with
    | .mode idx =>
      let some k := kinds[idx]? | throw "Choose a counter kind to remove"
      let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
      let some o := g.findObject? tid | throw "no such object"
      if o.status.counterCount k ≤ usedK then
        throw s!"{g.name o} doesn't have {k.countersPhrase (usedK + 1)} to remove"
      let allowedKinds : Array CounterKind :=
        match pick with
        | .custom (.removeCounters _ _ _ _ aks) => aks
        | _ => #[]
      let chosen' := chosen.push (tid, k)
      match resolveCostCounterKinds g remIds chosen' allowedKinds with
      | .inl (nextTid, nextKinds, nextRemIds, nextAcc) =>
        return g.change (.pending (.resolutionChoice p
          (.chooseOption (.counterKind nextTid nextKinds nextRemIds nextAcc pick sourceId? nextInstr? restPicks paidTimes canDecline))))
      | .inr finalChosen =>
        let abId := resolvingForObj <|> sourceId?
        finishPayPickThen g p abId sourceId? pick
          (finalChosen.map Prod.fst) (finalChosen.map Prod.snd)
          (nextInstr?.getD .noop) restPicks paidTimes
    | .decline =>
      let hasCounter := kinds.any fun k =>
        let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
        (g.findObject? tid).any (fun o => o.status.counterCount k > usedK)
      if !canDecline && hasCounter then
        throw "Choose a counter kind to remove"
      let g := g.deliverBoolChoice false 0
      return g.finishResolutionChoice
    | _ =>
      throw (if canDecline then "Choose a counter kind to remove, or decline"
        else "Choose a counter kind to remove")
  | .counterModify targetId kinds mode =>
    match mode with
    | .removeCounters lo hi chosen cause =>
      let commitRemovals (g : Game) (picks : Array CounterKind) : Game :=
        if picks.isEmpty then g
        else
          let removals : Array (CounterKind × Nat) :=
            picks.foldl (fun acc k =>
              match acc.findIdx? (fun (k', _) => k' == k) with
              | some idx => acc.modify idx fun (_, c) => (k, c + 1)
              | none => acc.push (k, 1)) #[]
          g.withBatch (some cause) fun g =>
            if h1 : removals.size = 1 then
              let (rk, rc) := removals[0]'(by omega)
              g.recordRemoveCounters targetId rk rc
                (byPlayer := some p) (cause := some cause)
            else
              g.recordRemoveCountersMulti targetId removals (byPlayer := some p) (cause := some cause)
      let some o := g.findObject? targetId | return g.finishResolutionChoice
      if !o.isOnBattlefield && o.zone != .exile then return g.finishResolutionChoice
      let remCount (picks : Array CounterKind) (k : CounterKind) : Nat :=
        o.status.counterCount k - (picks.filter (· == k)).size
      let remTotal := kinds.foldl (fun acc k => acc + remCount chosen k) 0
      match answer with
      | .decline =>
        if chosen.size ≥ lo || remTotal == 0 then
          return (commitRemovals g chosen).finishResolutionChoice
        else
          throw s!"Choose at least {lo} counter(s) to remove from {g.name o}"
      | .mode idx =>
        let some k := kinds[idx]? | throw "Choose a counter kind to remove"
        if remCount chosen k == 0 then
          throw s!"{g.name o} doesn't have another {k.oracleName} counter to remove"
        let chosen' := chosen.push k
        let remKinds' := kinds.filter fun k' => remCount chosen' k' > 0
        let remTotal' := remKinds'.foldl (fun acc k' => acc + remCount chosen' k') 0
        if chosen'.size ≥ hi || remTotal' == 0 then
          return (commitRemovals g chosen').finishResolutionChoice
        else if lo == hi && (remKinds'.size == 1 || remTotal' ≤ lo - chosen'.size) then
          let autoFill : Array CounterKind :=
            if h1 : remKinds'.size = 1 then
              let k0 := remKinds'[0]'(by omega)
              Array.replicate (min (lo - chosen'.size) (remCount chosen' k0)) k0
            else
              remKinds'.foldl (fun acc k' => acc ++ Array.replicate (remCount chosen' k') k') #[]
          return (commitRemovals g (chosen' ++ autoFill)).finishResolutionChoice
        else
          return g.change (.pending (.resolutionChoice p
            (.chooseOption (.counterModify targetId remKinds' (.removeCounters lo hi chosen' cause)))))
      | _ => throw "Choose a counter kind to remove, or decline"
    | .putAnother cause =>
      let some o := g.findObject? targetId | return g.finishResolutionChoice
      if !o.isOnBattlefield then return g.finishResolutionChoice
      match answer with
      | .mode idx =>
        let some k := kinds[idx]? | throw "Choose a counter kind"
        if o.status.counterCount k == 0 then
          throw s!"{g.name o} doesn't have a {k.oracleName} counter"
        let g :=
          if k == .plusOnePlusOne then
            g.addPlusOnePlusOneTo o 1 (byPlayer := some p) (cause := some cause)
          else
            g.putCountersDeferredLog o.id k 1 (some p) .isPutOn (cause := some cause)
        return g.finishResolutionChoice
      | .decline =>
        if kinds.all (fun k => o.status.counterCount k == 0) then return g.finishResolutionChoice
        else throw "Choose a counter kind"
      | _ => throw "Choose a counter kind"
    | .putChoice cause =>
      let some o := g.findObject? targetId | return g.finishResolutionChoice
      if !o.isOnBattlefield then return g.finishResolutionChoice
      match answer with
      | .mode idx =>
        let some k := kinds[idx]? | throw "Choose a counter kind"
        let g :=
          if k == .plusOnePlusOne then
            g.addPlusOnePlusOneTo o 1 (byPlayer := some p) (cause := some cause)
          else
            g.putCountersDeferredLog o.id k 1 (some p) .isPutOn (cause := some cause)
        return g.finishResolutionChoice
      | .decline =>
        if kinds.isEmpty then return g.finishResolutionChoice
        else throw "Choose a counter kind"
      | _ => throw "Choose a counter kind"
    | .moveCountersTo destId kind maxCount cause remKinds remSources srcKindFilter? minTotal movedSoFar =>
      let some src := g.findObject? targetId | return g.finishResolutionChoice
      let some dst := g.findObject? destId | return g.finishResolutionChoice
      if !src.isOnBattlefield || !dst.isOnBattlefield then return g.finishResolutionChoice
      let findNextChoice (g : Game) : Option (ObjectId × CounterKind × Nat × Array CounterKind × Array ObjectId) :=
        let nextOnSame? : Option (ObjectId × CounterKind × Nat × Array CounterKind × Array ObjectId) := Id.run do
          for i in [0:remKinds.size] do
            if let some rk := remKinds[i]? then
              if let (some sCur, some dCur) := (g.findObject? targetId, g.findObject? destId) then
                if sCur.isOnBattlefield && dCur.isOnBattlefield &&
                    !g.cantRemoveCounterFrom sCur rk && !g.cantHaveCountersPutOn dCur rk then
                  let baseAv := sCur.status.counterCount rk
                  let av := match g.maxCountersHeadroom dCur rk with
                    | some room => min baseAv room
                    | none => baseAv
                  if av > 0 then
                    return some (targetId, rk, av, remKinds.extract (i + 1) remKinds.size, remSources)
          return none
        nextOnSame?.orElse fun _ => Id.run do
          for j in [0:remSources.size] do
            if let some nextSrcId := remSources[j]? then
              if let (some sCur, some dCur) := (g.findObject? nextSrcId, g.findObject? destId) then
                if sCur.id != dCur.id && sCur.isOnBattlefield && dCur.isOnBattlefield then
                  let restS := remSources.extract (j + 1) remSources.size
                  match srcKindFilter? with
                  | some fk =>
                    if !g.cantRemoveCounterFrom sCur fk && !g.cantHaveCountersPutOn dCur fk then
                      let baseAv := sCur.status.counterCount fk
                      let av := match g.maxCountersHeadroom dCur fk with
                        | some room => min baseAv room
                        | none => baseAv
                      if av > 0 then
                        return some (sCur.id, fk, av, #[], restS)
                  | none =>
                    let bag := movableCounterBag g sCur dCur none
                    if let some (k0, av0) := bag[0]? then
                      return some (sCur.id, k0, av0, (bag.extract 1 bag.size).map Prod.fst, restS)
          return none
      let advanceNext (g : Game) (totalMoved : Nat) : Game :=
        match findNextChoice g with
        | some (nsrcId, nk, nav, nrestKinds, nrestSrcs) =>
          let nextChoice :=
            ResolutionChoice.chooseOption (.counterModify nsrcId #[nk]
              (.moveCountersTo destId nk nav cause nrestKinds nrestSrcs srcKindFilter? minTotal totalMoved))
          let replPaused := match g.pending with | .chooseReplacement .. => true | _ => false
          if g.sbaPaused || replPaused then
            g.chainWork (.restorePending (.resolutionChoice p nextChoice) none #[])
          else
            let sNm := (g.findObject? nsrcId).map g.name |>.getD "permanent"
            let dNm := (g.findObject? destId).map g.name |>.getD "permanent"
            let loP := if nrestKinds.isEmpty && nrestSrcs.isEmpty && totalMoved < minTotal then minTotal - totalMoved else 0
            g.beginResolutionChoice p nextChoice
              s!"{g.playerName p} may move {loP} to {nav} {nk.oracleName} counter(s) from {sNm} onto {dNm}"
        | none =>
          let g := (g.deliverStepOutcomeToInterp? { movedCount := totalMoved, succeeded := totalMoved > 0 }).getD g
          g.finishResolutionChoice
      let avail :=
        if g.cantRemoveCounterFrom src kind || g.cantHaveCountersPutOn dst kind then 0
        else
          let baseAvail := min maxCount (src.status.counterCount kind)
          match g.maxCountersHeadroom dst kind with
          | some room => min baseAvail room
          | none => baseAvail
      let hasMoreAfter := (findNextChoice g).isSome
      let minHere := if !hasMoreAfter && movedSoFar < minTotal then min (minTotal - movedSoFar) avail else 0
      match answer with
      | .decline =>
        if minHere > 0 then
          throw s!"Must move at least {minHere} {kind.oracleName} counter(s)"
        return advanceNext g movedSoFar
      | .mode n =>
        if n > avail then
          throw s!"Cannot move more than {avail} {kind.oracleName} counter(s)"
        if n < minHere then
          throw s!"Must move at least {minHere} {kind.oracleName} counter(s)"
        if n == 0 then
          return advanceNext g movedSoFar
        let beforeCnt := src.status.counterCount kind
        let g := g.recordRemoveCounters src.id kind n (byPlayer := some p) (cause := some cause)
        let afterCnt := (g.findObject? src.id).map (·.status.counterCount kind) |>.getD beforeCnt
        let actualRemoved := beforeCnt - afterCnt
        let g :=
          if actualRemoved == 0 then g
          else if g.sbaPaused then
            g.chainTask (.interp {
              ctx := { controller := p }, queue := #[],
              stack := #[.afterMoveCountersPut dst.id #[(kind, actualRemoved)] cause] })
          else if kind == .plusOnePlusOne then
            g.addPlusOnePlusOneTo dst actualRemoved (byPlayer := some p) (cause := some cause)
          else
            g.putCountersDeferredLog dst.id kind actualRemoved (some p) .isPutOn (cause := some cause)
        return advanceNext g (movedSoFar + actualRemoved)
      | _ => throw s!"Choose {minHere} to {avail} {kind.oracleName} counter(s) to move"
    | .moveOneAnyTo destId cause =>
      let some src := g.findObject? targetId | return g.finishResolutionChoice
      let some dst := g.findObject? destId | return g.finishResolutionChoice
      if !src.isOnBattlefield || !dst.isOnBattlefield || src.id == dst.id then
        return g.finishResolutionChoice
      match answer with
      | .mode idx =>
        let some k := kinds[idx]? | throw "Choose a counter kind to move"
        if src.status.counterCount k == 0 then
          throw s!"{g.name src} doesn't have a {k.oracleName} counter"
        if g.cantRemoveCounterFrom src k then
          throw s!"{k.oracleName} counters can't be removed from {g.name src} (CR 122.5)"
        if g.cantPutCountersOn dst k 1 then
          throw s!"{g.name dst} can't have {k.oracleName} counters put on it (CR 122.4 / 122.5)"
        let beforeCnt := src.status.counterCount k
        let g := g.recordRemoveCounters src.id k 1 (byPlayer := some p) (cause := some cause)
        let afterCnt := (g.findObject? src.id).map (·.status.counterCount k) |>.getD beforeCnt
        let actualRemoved := beforeCnt - afterCnt
        let g :=
          if actualRemoved == 0 then g
          else if g.sbaPaused then
            g.chainTask (.interp {
              ctx := { controller := p }, queue := #[],
              stack := #[.afterMoveCountersPut dst.id #[(k, actualRemoved)] cause] })
          else if k == .plusOnePlusOne then
            g.addPlusOnePlusOneTo dst actualRemoved (byPlayer := some p) (cause := some cause)
          else
            g.putCountersDeferredLog dst.id k actualRemoved (some p) .isPutOn (cause := some cause)
        return g.finishResolutionChoice
      | .decline =>
        if kinds.all (fun k => src.status.counterCount k == 0 || g.cantRemoveCounterFrom src k || g.cantPutCountersOn dst k 1) then
          return g.finishResolutionChoice
        else throw "Choose a counter kind to move"
      | _ => throw "Choose a counter kind to move"
    | .putUpTo kind maxCount cause =>
      let some o := g.findObject? targetId | return g.finishResolutionChoice
      if !o.isOnBattlefield && o.zone != .exile then return g.finishResolutionChoice
      match answer with
      | .decline =>
        return g.finishResolutionChoice
      | .mode n =>
        if n > maxCount then
          throw s!"Cannot put more than {maxCount} {kind.oracleName} counter(s)"
        if n == 0 then
          return g.finishResolutionChoice
        let g :=
          if kind == .plusOnePlusOne then
            g.addPlusOnePlusOneTo o n (byPlayer := some p) (cause := some cause)
          else
            g.putCountersDeferredLog o.id kind n (some p) .isPutOn (cause := some cause)
        return g.finishResolutionChoice
      | _ => throw s!"Choose 0 to {maxCount} {kind.oracleName} counter(s) to put, or decline"
  | _ => return g

@[noinline] def answerChooseOptionCombatAssist (g : Game) (p : PlayerId)
    (kind : OptionChoiceKind) (answer : ChoiceAnswer) : Except String Game := do
  match kind with
  | .attackTarget remaining optional cause =>
    let nextChoice (g : Game) (rest : Array ObjectId) : Game :=
      let liveRest := rest.filter fun id =>
        (g.findObject? id).any (fun o => o.isOnBattlefield && o.status.attacking && !(g.legalReselectAttackTargets o).isEmpty)
      match liveRest[0]? with
      | some nextId =>
        let nm := ((g.findObject? nextId).map g.name).getD "the attacking creature"
        (g.change (.pending (.resolutionChoice p (.chooseOption (.attackTarget liveRest optional cause))))).logMsg
          s!"{g.playerName p} may reselect what {nm} is attacking"
      | none => g.finishResolutionChoice
    let some oid := remaining[0]? | return g.finishResolutionChoice
    let rest := remaining.extract 1 remaining.size
    match g.findObject? oid with
    | none => return nextChoice g rest
    | some o =>
      if !o.isOnBattlefield || !o.status.attacking then
        return nextChoice g rest
      let opts := g.legalReselectAttackTargets o
      match answer with
      | .decline =>
        if optional || opts.isEmpty then return nextChoice g rest
        else throw "Choose a player, planeswalker, or battle for the creature to attack"
      | _ =>
        let chosen? : Option AttackTarget :=
          match answer with
          | .mode idx => opts[idx]?
          | .objects #[tid] =>
            opts.find? fun
              | .planeswalker pid | .battle pid => pid == tid
              | .player _ => false
          | _ => none
        let some tgt := chosen?
          | throw "Choose a legal player, planeswalker, or battle to attack (a creature can't attack its controller)"
        let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
        let who :=
          match tgt with
          | .player pid => (g.playerName pid)
          | .planeswalker pid | .battle pid => ((g.findObject? pid).map g.name).getD "that permanent"
        let snap := { g.snapshot o with attacking := true, attackingTarget := some tgt }
        let g := g.record (GameEvent.becameAttacking g.turnNumber snap tgt (cause := effCause))
          |>.logMsg s!"{g.name o} is now attacking {who}"
        return nextChoice g rest
  | .targetChooser candidates =>
    match answer with
    | .mode idx =>
      let some chooser := candidates[idx]? | throw "Choose a player to choose a target (mode)"
      if !g.stillInGame chooser then
        throw "That player has left the game"
      let g :=
        if g.proposedSpell.isSome then g.changeProposal (.chosenTargetChooser (some chooser))
        else g
      let g := g.change (.pending (.chooseTargets chooser))
      return g.logMsg
        s!"{g.playerName p} chooses {g.playerName chooser}; {g.playerName chooser} must choose a target (CR 601.2c)"
    | _ => throw "Choose a player to choose a target (mode)"
  | .assistPlayer candidates =>
    match answer with
    | .decline =>
      let g := g.changes #[
        .pending .none,
        .proposal (.assistAnnounced true),
        .proposal (.assistedBy none),
        .proposal (.assistPaymentDone true)]
      let g := g.logMsg s!"{g.playerName p} does not choose a player to assist"
      return g.advanceProposalWindow .afterPhyrexian
    | .mode idx =>
      let some helper := candidates[idx]? | throw "Choose another player to assist, or decline"
      if !g.stillInGame helper || helper == p then
        throw "Choose another player to assist"
      let g := g.changes #[
        .proposal (.assistAnnounced true),
        .proposal (.assistedBy (some helper)),
        .proposal (.assistPaymentDone false),
        .pending (.resolutionChoice helper (.chooseOption .assistManaWindow))]
      return g.logMsg
        s!"{g.playerName p} chooses {g.playerName helper} to assist (CR 702.132a); {g.playerName helper} may activate mana abilities"
    | _ => throw "Choose another player to assist (mode), or decline"
  | .assistManaWindow =>
    match answer with
    | .accept | .decline =>
      let g := (g.change (.pending .none)).logMsg
        s!"{g.playerName p} finishes activating mana abilities (CR 702.132a)"
      return g.advanceProposalWindow .afterPhyrexian
    | _ => throw "Activate mana abilities, or pay/decline when done (CR 702.132a)"
  | .payBlockTax declarer assignments tax remTaxes restQueue =>
    match answer with
    | .accept => g.payBlockTaxForPlayer p declarer assignments tax remTaxes restQueue
    | .decline => g.cancelBlockTax p
    | _ => throw s!"Activate mana abilities and pay/accept \{{tax}} to block, or decline to cancel (CR 509.1e–f)"
  | .assistPay maxGeneric =>
    let amt? : Option Nat :=
      match answer with
      | .decline => some 0
      | .mode k => some k
      | _ => none
    let some k := amt? | throw s!"Choose 0 to {maxGeneric} generic mana to pay (chooseX/mode), or decline"
    if k > maxGeneric then
      throw s!"You can pay at most {maxGeneric} generic mana with assist (CR 702.132a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let mut g := g
    if k > 0 then
      let spend := g.proposedManaSpend prop
      g ← g.withProposalActionM .costAction fun g0 =>
        g0.payCost p (ManaCost.ofGeneric k) (spend := spend) (forObject := some prop.spellId)
          (isSpellCast := prop.kind == .spell)
      g := g.logMsg s!"{g.playerName p} pays \{{k}} to assist casting (CR 702.132a)"
    else
      g := g.logMsg s!"{g.playerName p} pays 0 mana to assist"
    let newCost := if k > 0 then prop.cost.reduceGeneric k else prop.cost
    g := g.changes #[
      .pending .none,
      .proposal (.cost newCost),
      .proposal (.assistPaymentDone true),
      .proposal (.assistPaidGeneric k)]
    let some prop' := g.proposedSpell | return g
    g.payAndFinishProposedSpell prop'
  | _ => return g

@[noinline] private def answerChooseOptionBidDemoAura (g : Game) (p : PlayerId)
    (kind : OptionChoiceKind) (answer : ChoiceAnswer) : Except String Game := do
  match kind with
  | .secretBid remaining bids controller trackAllExtremes =>
    let bid? : Option Nat :=
      match answer with
      | .mode n => some n
      | .decline => some 0
      | _ => none
    let some bid := bid? | throw "Choose a number 0 or greater (chooseX or mode)"
    let bids' := bids.push (p, bid)
    let rem' := remaining.filter g.stillInGame
    if let some nextBidder := rem'[0]? then
      let rest := rem'.extract 1 rem'.size
      return (g.change (.pending (.resolutionChoice nextBidder
        (.chooseOption (.secretBid rest bids' controller trackAllExtremes))))).logMsg
        s!"{g.playerName nextBidder} secretly chooses a number"
    else
      let liveBids := bids'.filter (fun (bp, _) => g.stillInGame bp)
      let revealStr := String.intercalate ", "
        (liveBids.toList.map fun (bp, b) => s!"{g.playerName bp}: {b}")
      let g := g.logMsg s!"Secret numbers revealed ({revealStr})"
      if liveBids.isEmpty then
        return g.deliverInterpDecline.finishResolutionChoice
      let maxBid := liveBids.foldl (fun m (_, b) => max m b) 0
      let winners := (liveBids.filter (fun (_, b) => b == maxBid)).map Prod.fst
      if trackAllExtremes then
        let minBid := liveBids.foldl (fun m (_, b) => min m b) maxBid
        let nonLowest := (liveBids.filter (fun (_, b) => b > minBid)).map Prod.fst
        let g := g.logMsg s!"Highest number: {maxBid}; lowest number: {minBid}"
        match g.deliverStepOutcomeToInterp? {
          players := winners
          secondaryPlayers := nonLowest
          chosenNumber := Int.ofNat maxBid
          succeeded := true } with
        | some g' => return g'.finishResolutionChoice
        | none => return g.finishResolutionChoice
      else if h1 : winners.size = 1 then
        let w := winners[0]'(by omega)
        let g := g.logMsg s!"{g.playerName w} has the highest number ({maxBid})"
        match g.deliverStepOutcomeToInterp? { players := #[w], chosenNumber := Int.ofNat maxBid, succeeded := true } with
        | some g' => return g'.finishResolutionChoice
        | none => return g.finishResolutionChoice
      else
        return (g.change (.pending (.resolutionChoice controller
          (.chooseOption (.secretBidWinner winners maxBid))))).logMsg
          s!"{g.playerName controller} chooses an opponent tied for the highest number ({maxBid})"
  | .secretBidWinner tied winningBid =>
    match answer with
    | .mode idx =>
      let some w := tied[idx]? | throw "Choose one of the tied opponents"
      let g := g.logMsg s!"{g.playerName p} chooses {g.playerName w} (highest number {winningBid})"
      match g.deliverStepOutcomeToInterp? { players := #[w], chosenNumber := Int.ofNat winningBid, succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none => return g.finishResolutionChoice
    | .decline =>
      if tied.isEmpty then return g.deliverInterpDecline.finishResolutionChoice
      else throw "Choose one of the tied opponents"
    | _ => throw "Choose one of the tied opponents"
  | .demonstrateOpponent spellId opponents =>
    match answer with
    | .mode idx =>
      let some opp := opponents[idx]? | throw "Choose an opponent to copy the spell"
      let some spell := g.findObject? spellId | return g.finishResolutionChoice
      if spell.zone != .stack then return g.finishResolutionChoice
      let cause := some (g.resolvingOrRuleCause p)
      let (g, oppCopy?) := g.copyStackSpellWithId spell opp (cause := cause)
      let g := g.logMsg s!"{g.playerName p} chooses {g.playerName opp} to copy {g.name spell} (demonstrate)"
      let targeted := oppCopy?.any fun cid =>
        ((g.stackEntry? cid).map (!·.targets.isEmpty)).getD false
      if targeted then
        if let some cid := oppCopy? then
          return g.beginResolutionChoice opp (.retargetStackObjects #[cid] 0 #[] true)
            s!"{g.playerName opp} may choose new targets for the copy"
      return g.finishResolutionChoice
    | .decline =>
      if opponents.isEmpty then return g.finishResolutionChoice
      else throw "Choose an opponent to copy the spell"
    | _ => throw "Choose an opponent to copy the spell"
  | .attachAuraToPlayer auraId opponents remainingAuras candidatePool =>
    match answer with
    | .mode idx =>
      let some opp := opponents[idx]? | throw "Choose an opponent to attach the Aura to"
      let cause := some (g.resolvingOrRuleCause p)
      let mut g := g
      if let some aura := g.findObject? auraId then
        if aura.isOnBattlefield then
          if !g.auraObjCanEnchantPlayer opp aura then
            throw s!"{g.name aura} can't legally enchant {g.playerName opp}"
          g := g.attachAuraToPlayer aura opp (cause := cause)
      for h : i in [0:remainingAuras.size] do
        let nextId := remainingAuras[i]'h.upper
        if let some nextAura := g.findObject? nextId then
          if nextAura.isOnBattlefield then
            let legal := candidatePool.filter (fun q => g.stillInGame q && g.auraObjCanEnchantPlayer q nextAura)
            if h1 : legal.size = 1 then
              g := g.attachAuraToPlayer nextAura (legal[0]'(by omega)) (cause := cause)
            else if legal.size > 1 then
              let rest := remainingAuras.extract (i + 1) remainingAuras.size
              return g.beginResolutionChoice p (.chooseOption (.attachAuraToPlayer nextId legal rest candidatePool))
                s!"{g.playerName p} chooses a player to attach {g.name nextAura} to"
      return g.finishResolutionChoice
    | .decline =>
      if opponents.isEmpty then return g.finishResolutionChoice
      else throw "Choose an opponent to attach the Aura to"
    | _ => throw "Choose an opponent to attach the Aura to"
  | _ => return g

@[noinline] private def answerChooseOptionFlashbackCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some chosen := options[idx]? | throw "Choose a flashback cost (CR 702.34a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let needsDisc := Game.flashbackRequiresDiscard chosen
    if needsDisc && (g.discardableHandIds p).isEmpty then
      throw s!"{g.name spell}'s flashback cost requires discarding a card"
    let fbBehold? := chosen.items.findSome? fun | .behold s c ex => some (s, c, ex) | _ => none
    let prop' : ProposedSpell :=
      { prop with
        flashbackCostAnnounced := true
        flashbackCostSpec? := some chosen
        needsDiscardCard := needsDisc
        needsBehold := fbBehold?.map (·.1) <|> prop.needsBehold
        needsBeholdCount := (fbBehold?.map (·.2.1)).getD prop.needsBeholdCount
        needsBeholdExile := (fbBehold?.map (·.2.2)).getD prop.needsBeholdExile }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell
    let beholdChanges : Array ProposalChange :=
      match fbBehold? with
      | some (s, c, ex) =>
        #[.needsBehold (some s), .needsBeholdCount c, .needsBeholdExile ex, .needsBeholdChosen #[]]
      | none => #[]
    let g := g.changes (#[
      .pending .none,
      .proposal (.flashbackCostAnnounced true),
      .proposal (.flashbackCostSpec (some chosen)),
      .proposal (.needsDiscardCard needsDisc),
      .proposal (.cost newCost)] ++ beholdChanges.map .proposal)
    let g := g.logMsg s!"{g.playerName p} chooses flashback cost {chosen.toNotation} (CR 702.34a)"
    return g.advanceProposalWindow .entry
  | _ => throw "Choose a flashback cost (mode)"

@[noinline] private def answerChooseOptionSneakCost (g : Game) (p : PlayerId)
    (options : Array ManaCost) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some chosen := options[idx]? | throw "Choose a sneak cost (CR 702.190a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let prop' : ProposedSpell :=
      { prop with
        sneakCostAnnounced := true
        sneakCost? := some chosen }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell
    let g := g.changes #[
      .pending .none,
      .proposal (.sneakCostAnnounced true),
      .proposal (.sneakCost (some chosen)),
      .proposal (.cost newCost)]
    let g := g.logMsg s!"{g.playerName p} chooses sneak cost {chosen.toNotation} (CR 702.190a)"
    return g.advanceProposalWindow .entry
  | _ => throw "Choose a sneak cost (mode)"

@[noinline] private def answerChooseOptionHarmonizeCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some chosen := options[idx]? | throw "Choose a harmonize cost (CR 702.180a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    if !g.canPayLife p chosen.payLife then
      throw s!"{g.playerName p} cannot pay {chosen.toNotation}"
    let hBehold? := chosen.items.findSome? fun | .behold s c ex => some (s, c, ex) | _ => none
    let prop' : ProposedSpell :=
      { prop with
        harmonizeCostAnnounced := true
        harmonizeCostSpec? := some chosen
        needsBehold := hBehold?.map (·.1) <|> prop.needsBehold
        needsBeholdCount := (hBehold?.map (·.2.1)).getD prop.needsBeholdCount
        needsBeholdExile := (hBehold?.map (·.2.2)).getD prop.needsBeholdExile
        payLife := chosen.payLife }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell
    let beholdChanges : Array ProposalChange :=
      match hBehold? with
      | some (s, c, ex) =>
        #[.needsBehold (some s), .needsBeholdCount c, .needsBeholdExile ex, .needsBeholdChosen #[]]
      | none => #[]
    let g := g.changes (#[
      .pending .none,
      .proposal (.harmonizeCostAnnounced true),
      .proposal (.harmonizeCostSpec (some chosen)),
      .proposal (.payLife chosen.payLife),
      .proposal (.cost newCost)] ++ beholdChanges.map .proposal)
    let g := g.logMsg s!"{g.playerName p} chooses harmonize cost {chosen.toNotation} (CR 702.180a)"
    return g.advanceProposalWindow .entry
  | _ => throw "Choose a harmonize cost (mode)"

@[noinline] private def applyGyCastNormalStatic (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) : Except String Game := do
  let checkGyObj0 :=
    if spell.isAdventureSpell || spell.isOmenSpell || spell.adventurerCard.any CardDef.isSplitCard then
      { prop.original with printed := g.baseCard spell }
    else prop.original
  let checkGyObj :=
    if !spell.isAdventureSpell && !spell.isOmenSpell && !spell.adventurerCard.any CardDef.isSplitCard &&
        !g.controlsNonOneShotStaticPlayFromZone p checkGyObj0 .graveyard &&
        (g.staticPlayFromZoneExtraCost? p checkGyObj0 .graveyard).isNone &&
        !g.hasSelfStaticPlayFromZone p prop.original (g.baseCard spell) .graveyard &&
        g.canPlayFaceDownFromOrigin p prop.original then
      g.morphFaceDownProbe prop.original
    else checkGyObj0
  let staticGyExtraPair? := g.staticPlayFromZoneExtraCost? p checkGyObj .graveyard
  let (onceSrc?, grantDie?, enterCtr?) :
      Option ObjectId × Option Nat × Option CounterKind :=
    match g.staticPlayFromZoneGrants? p checkGyObj .graveyard with
    | some (onceId?, gd?, ctr?) => (onceId?, gd?, ctr?)
    | none => (staticGyExtraPair?.bind Prod.snd, none, none)
  let effOrigPerm : Option PlayPermission :=
    prop.origPerm.orElse fun _ =>
      staticGyExtraPair?.map fun (ec, _) =>
        { player := p, landsAllowed := false, extraCost? := some ec }
  let muldrothaSlots : Array (ObjectId × CardType) :=
    if (g.staticPlayFromZoneGrants? p checkGyObj .graveyard).isNone &&
        staticGyExtraPair?.isNone &&
        !g.hasSelfStaticPlayFromZone p prop.original (g.baseCard spell) .graveyard then
      g.availableMuldrothaSlotsFor p checkGyObj (g.types checkGyObj)
    else #[]
  let hasBestow := (g.currentKeywords spell).any fun | .bestow _ => true | _ => false
  let (mSlot?, mAnnounced, mCands) :
      Option (ObjectId × CardType) × Bool × Array (ObjectId × CardType) :=
    if muldrothaSlots.isEmpty then (none, true, #[])
    else if muldrothaSlots.size == 1 && !hasBestow then (muldrothaSlots[0]?, true, #[])
    else (none, false, muldrothaSlots)
  let hasExplicitGyPerm :=
    let perms := g.playPermissionsFor p prop.original
    if spell.isAdventureSpell then perms.any (!·.fromAdventure) else perms.any (!·.asAdventureOnly)
  let permEntTap :=
    (!hasExplicitGyPerm && g.staticPlayFromZoneEntersTapped p checkGyObj .graveyard) ||
      effOrigPerm.any (·.entersTapped)
  let statGrantHaste :=
    !hasExplicitGyPerm && g.staticPlayFromZoneGrantsHaste p checkGyObj .graveyard
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      origPerm := effOrigPerm
      staticGyOnceSourceId? := onceSrc?
      grantDieExileGainLife? := grantDie?
      staticEnterCounter? := enterCtr?
      staticEnterAddSubtype? := none
      consumedGyRuleEffectId? := none
      gyCastChoseNormalStatic := true
      permEntersTapped := permEntTap
      staticGrantHaste := statGrantHaste
      muldrothaSlot? := mSlot?
      muldrothaSlotAnnounced := mAnnounced
      muldrothaCandidates := mCands }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.origPerm effOrigPerm),
    .proposal (.staticGyOnceSourceId onceSrc?),
    .proposal (.grantDieExileGainLife grantDie?),
    .proposal (.staticEnterCounter enterCtr?),
    .proposal (.staticEnterAddSubtype none),
    .proposal (.consumedGyRuleEffectId none),
    .proposal (.gyCastChoseNormalStatic true),
    .proposal (.permEntersTapped permEntTap),
    .proposal (.staticGrantHaste statGrantHaste),
    .proposal (.muldrothaSlot mSlot?),
    .proposal (.muldrothaSlotAnnounced mAnnounced),
    .proposal (.muldrothaCandidates mCands),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} chooses to cast {g.name spell} from their graveyard (CR 601.2b)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastOneShotStatic (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (eid : EffectId)
    (enterCtr? : Option CounterKind) (enterAddSub? : Option CardSubtype) : Except String Game := do
  let permEntTap := prop.origPerm.any (·.entersTapped)
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      staticGyOnceSourceId? := none
      grantDieExileGainLife? := none
      staticEnterCounter? := enterCtr?
      staticEnterAddSubtype? := enterAddSub?
      consumedGyRuleEffectId? := some eid
      gyCastChoseNormalStatic := false
      permEntersTapped := permEntTap
      staticGrantHaste := false
      muldrothaSlot? := none
      muldrothaSlotAnnounced := true
      muldrothaCandidates := #[] }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.staticGyOnceSourceId none),
    .proposal (.grantDieExileGainLife none),
    .proposal (.staticEnterCounter enterCtr?),
    .proposal (.staticEnterAddSubtype enterAddSub?),
    .proposal (.consumedGyRuleEffectId (some eid)),
    .proposal (.gyCastChoseNormalStatic false),
    .proposal (.permEntersTapped permEntTap),
    .proposal (.staticGrantHaste false),
    .proposal (.muldrothaSlot none),
    .proposal (.muldrothaSlotAnnounced true),
    .proposal (.muldrothaCandidates #[]),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} chooses to cast {g.name spell} from their graveyard using a one-shot permission (CR 601.2b)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastFlashback (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  let needsDisc := Game.flashbackRequiresDiscard cs
  if needsDisc && (g.discardableHandIds p).isEmpty then
    throw s!"{g.name spell}'s flashback cost requires discarding a card"
  if !g.canPayLife p cs.payLife then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.flashback]))
  let g :=
    if prop.hadFlashbackPerm then
      g.createEffect (.flashbackUntilEot prop.spellId (some cs)) (cause := some (.gameRule .spellCast))
    else g
  let spell' := (g.findObject? prop.spellId).getD spell
  let fbBehold? := cs.items.findSome? fun | .behold s c ex => some (s, c, ex) | _ => none
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      flashbackCostAnnounced := true
      flashbackCostSpec? := some cs
      needsDiscardCard := prop.needsDiscardCard || needsDisc
      needsBehold := fbBehold?.map (·.1) <|> prop.needsBehold
      needsBeholdCount := (fbBehold?.map (·.2.1)).getD prop.needsBeholdCount
      needsBeholdExile := (fbBehold?.map (·.2.2)).getD prop.needsBeholdExile
      payLife := cs.payLife
      alternativeCost := true
      altCostAnnounced := true }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let beholdChanges : Array ProposalChange :=
    match fbBehold? with
    | some (s, c, ex) =>
      #[.needsBehold (some s), .needsBeholdCount c, .needsBeholdExile ex, .needsBeholdChosen #[]]
    | none => #[]
  let g := g.changes (#[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.flashbackCostAnnounced true),
    .proposal (.flashbackCostSpec (some cs)),
    .proposal (.needsDiscardCard (prop.needsDiscardCard || needsDisc)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.altCostAnnounced true),
    .proposal (.cost newCost)] ++ beholdChanges.map .proposal)
  let g := g.logMsg s!"{g.playerName p} chooses flashback ({cs.toNotation}) (CR 601.2b / 702.34a)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastHarmonize (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  if !g.canPayLife p cs.payLife then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.harmonize]))
  let g :=
    if prop.hadHarmonizePerm then
      g.createEffect (.harmonizeUntilEot prop.spellId) (cause := some (.gameRule .spellCast))
    else g
  let spell' := (g.findObject? prop.spellId).getD spell
  let hBehold? := cs.items.findSome? fun | .behold s c ex => some (s, c, ex) | _ => none
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      harmonizeCostAnnounced := true
      harmonizeCostSpec? := some cs
      needsBehold := hBehold?.map (·.1) <|> prop.needsBehold
      needsBeholdCount := (hBehold?.map (·.2.1)).getD prop.needsBeholdCount
      needsBeholdExile := (hBehold?.map (·.2.2)).getD prop.needsBeholdExile
      payLife := cs.payLife
      alternativeCost := true
      altCostAnnounced := true }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let beholdChanges : Array ProposalChange :=
    match hBehold? with
    | some (s, c, ex) =>
      #[.needsBehold (some s), .needsBeholdCount c, .needsBeholdExile ex, .needsBeholdChosen #[]]
    | none => #[]
  let g := g.changes (#[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.harmonizeCostAnnounced true),
    .proposal (.harmonizeCostSpec (some cs)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.altCostAnnounced true),
    .proposal (.cost newCost)] ++ beholdChanges.map .proposal)
  let g := g.logMsg s!"{g.playerName p} chooses harmonize ({cs.toNotation}) (CR 601.2b / 702.180a)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastEscape (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (rawFace : CardDef) (cs : CostSpec) :
    Except String Game := do
  if !g.escapeCostPayable p prop.spellId rawFace cs then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.escape]))
  let spell' := (g.findObject? prop.spellId).getD spell
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      chosenAltCast := some .escape
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := cs.payLife
      alternativeCost := true }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.chosenAltCast (some .escape)),
    .proposal (.altCostAnnounced true),
    .proposal (.altCostSpec (some cs)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} chooses escape ({cs.toNotation}) (CR 601.2b / 702.138a)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastMayhem (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  if !g.canPayLife p cs.payLife then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let spell' := (g.findObject? prop.spellId).getD spell
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      chosenAltCast := some .mayhem
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := cs.payLife
      alternativeCost := true }
  let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.mayhem]))
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.chosenAltCast (some .mayhem)),
    .proposal (.altCostAnnounced true),
    .proposal (.altCostSpec (some cs)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} chooses mayhem ({cs.toNotation}) (CR 601.2b / 702.187b)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastSelfExtra (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  if !g.canPayLife p cs.payLife then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  if isSimpleSelfGyExtraCost cs then
    let needsDisc := cs.items.any fun | .discard .. => true | _ => false
    let discPred? := discardPredOfCostSpec? cs
    if needsDisc && (g.discardableHandIdsMatching p discPred?).isEmpty then
      throw s!"{g.name spell} requires discarding a matching card"
    let prop' : ProposedSpell :=
      { prop with
        gyCastAnnounced := true
        gyCastOptions := #[]
        needsDiscardCard := prop.needsDiscardCard || needsDisc
        discardCardPred? := discPred? <|> prop.discardCardPred?
        payLife := cs.payLife }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell
    let g := g.changes #[
      .pending .none,
      .proposal (.gyCastAnnounced true),
      .proposal (.needsDiscardCard (prop.needsDiscardCard || needsDisc)),
      .proposal (.discardCardPred (discPred? <|> prop.discardCardPred?)),
      .proposal (.payLife cs.payLife),
      .proposal (.cost newCost)]
    let g := g.logMsg s!"{g.playerName p} casts {g.name spell} from their graveyard (CR 601.2b)"
    return g.advanceProposalWindow .entry
  else
    if !g.costPicksPayable p (some spell.id) (costPicksOfCostSpec cs) then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let effOrigPerm : Option PlayPermission :=
      prop.origPerm.orElse fun _ =>
        some { player := p, landsAllowed := false, extraCost? := some cs }
    let prop' : ProposedSpell :=
      { prop with
        gyCastAnnounced := true
        gyCastOptions := #[]
        origPerm := effOrigPerm
        payLife := cs.payLife }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell
    let g := g.changes #[
      .pending .none,
      .proposal (.gyCastAnnounced true),
      .proposal (.origPerm effOrigPerm),
      .proposal (.payLife cs.payLife),
      .proposal (.cost newCost)]
    let g := g.logMsg s!"{g.playerName p} casts {g.name spell} from their graveyard (CR 601.2b)"
    return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastJumpStart (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) : Except String Game := do
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      needsJumpStartDiscard := true }
  if !g.proposalDiscardPayable p prop' then
    throw s!"{g.name spell}'s jump-start ability requires discarding a card (CR 702.133a)"
  let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.jumpStart]))
  let (_, newCost) := prop'.effectiveFaceAndCost g spell
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.needsJumpStartDiscard true),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} casts {g.name spell} using jump-start (CR 601.2b / 702.133a)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastSelfAlt (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  if !g.canPayStaticAltCostNonMana p prop.spellId cs then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let spell' := (g.findObject? prop.spellId).getD spell
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      chosenAltCast := some .costSpec
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := cs.payLife
      alternativeCost := true }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.chosenAltCast (some .costSpec)),
    .proposal (.altCostAnnounced true),
    .proposal (.altCostSpec (some cs)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} casts {g.name spell} from their graveyard for {cs.toNotation} (CR 601.2b)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastWarp (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  if !g.canPayStaticAltCostNonMana p prop.spellId cs then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.warp]))
  let spell' := (g.findObject? prop.spellId).getD spell
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      chosenAltCast := some .warp
      warpAnnounced := true
      warpCost? := some cs
      warpCostOptions := #[]
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := cs.payLife
      alternativeCost := true }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.chosenAltCast (some .warp)),
    .proposal (.warpAnnounced true),
    .proposal (.warpCost (some cs)),
    .proposal (.warpCostOptions #[]),
    .proposal (.altCostAnnounced true),
    .proposal (.altCostSpec (some cs)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} casts {g.name spell} from their graveyard for its warp cost ({cs.toNotation}) (CR 702.185a / 601.2b)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastBlitz (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  if !g.canPayStaticAltCostNonMana p prop.spellId cs then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.blitz]))
  let spell' := (g.findObject? prop.spellId).getD spell
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      chosenAltCast := some .blitz
      blitzAnnounced := true
      blitzCost? := some cs
      blitzCostOptions := #[]
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := cs.payLife
      alternativeCost := true }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.chosenAltCast (some .blitz)),
    .proposal (.blitzAnnounced true),
    .proposal (.blitzCost (some cs)),
    .proposal (.blitzCostOptions #[]),
    .proposal (.altCostAnnounced true),
    .proposal (.altCostSpec (some cs)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} casts {g.name spell} from their graveyard for its blitz cost ({cs.toNotation}) (CR 702.152a / 601.2b)"
  return g.advanceProposalWindow .entry

@[noinline] private def applyGyCastBestow (g : Game) (p : PlayerId)
    (prop : ProposedSpell) (spell : GameObject) (cs : CostSpec) : Except String Game := do
  let bestowProbe := { spell with status := { spell.status with bestowed := true } }
  if (g.legalAuraTargetsOf p bestowProbe).isEmpty then
    throw "No legal creature target for bestow (CR 702.103b)"
  if !g.canPayStaticAltCostNonMana p prop.spellId cs then
    throw s!"{g.playerName p} cannot pay {cs.toNotation}"
  let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.bestow]))
  let g := g.changeObject prop.spellId (.bestowed true)
  let spell' := (g.findObject? prop.spellId).getD bestowProbe
  let prop' : ProposedSpell :=
    { prop with
      gyCastAnnounced := true
      gyCastOptions := #[]
      chosenAltCast := some .bestow
      bestowAnnounced := true
      altCostAnnounced := true
      altCostSpec? := some cs
      payLife := cs.payLife
      alternativeCost := true }
  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
  let g := g.changes #[
    .pending .none,
    .proposal (.gyCastAnnounced true),
    .proposal (.chosenAltCast (some .bestow)),
    .proposal (.bestowAnnounced true),
    .proposal (.altCostAnnounced true),
    .proposal (.altCostSpec (some cs)),
    .proposal (.payLife cs.payLife),
    .proposal (.alternativeCost true),
    .proposal (.cost newCost)]
  let g := g.logMsg s!"{g.playerName p} casts {g.name spell} from their graveyard for its bestow cost ({cs.toNotation}) (CR 702.103a / 601.2b)"
  return g.advanceProposalWindow .entry

@[noinline] private def answerChooseOptionMoreThanMeetsTheEyeCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a More Than Meets the Eye cost (CR 702.162a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let backFace := g.baseCard spell
    let altFace : CardDef := { backFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{backFace.name} can't be cast converted for that More Than Meets the Eye cost (CR 702.162a)"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell backFace cs.containsX
    let extraLife := (altPerm.bind (·.extraCost?) |>.map (·.payLife)).getD 0
    let newPayLife := cs.payLife + extraLife + entLife + escLife + bbLife
    let needsSac := (g.mandatorySacrificeFilterFor? spell' backFace).isSome
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .moreThanMeetsTheEye
        moreThanMeetsTheEyeAnnounced := true
        moreThanMeetsTheEyeCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm
        needsSacrificeOther := needsSac
        sacrificeOtherPred? := none
        additionalChoiceCostSpec? := none
        needsDiscardCard := false }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .moreThanMeetsTheEye)),
      .proposal (.moreThanMeetsTheEyeAnnounced true),
      .proposal (.moreThanMeetsTheEyeCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.needsSacrificeOther needsSac),
      .proposal (.sacrificeOtherPred none),
      .proposal (.additionalChoiceCostSpec none),
      .proposal (.needsDiscardCard false),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal)
    let g := g.logMsg s!"{g.playerName p} chooses More Than Meets the Eye cost {cs.toNotation} (CR 702.162a)"
    return g.advanceProposalWindow .afterMorph
  | _ => throw "Choose a More Than Meets the Eye cost (mode)"

@[noinline] private def answerChooseOptionDashCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a dash cost (CR 702.109a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that dash cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .dash
        dashAnnounced := true
        dashCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .dash)),
      .proposal (.dashAnnounced true),
      .proposal (.dashCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal)
    let g := g.logMsg s!"{g.playerName p} chooses dash cost {cs.toNotation} (CR 702.109a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose a dash cost (mode)"

@[noinline] private def answerChooseOptionSpectacleCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a spectacle cost (CR 702.137a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that spectacle cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .spectacle
        spectacleAnnounced := true
        spectacleCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .spectacle)),
      .proposal (.spectacleAnnounced true),
      .proposal (.spectacleCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal)
    let g := g.logMsg s!"{g.playerName p} chooses spectacle cost {cs.toNotation} (CR 702.137a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose a spectacle cost (mode)"

@[noinline] private def answerChooseOptionFreerunningCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a freerunning cost (CR 702.173a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that freerunning cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .freerunning
        freerunningAnnounced := true
        freerunningCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array EngineChange :=
      if altWb > 0 then
        #[.proposal (.waterbendActive true), .proposal (.waterbendGenericCap newWbCap)]
      else #[]
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .freerunning)),
      .proposal (.freerunningAnnounced true),
      .proposal (.freerunningCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal ++ wbChanges)
    let g := g.logMsg s!"{g.playerName p} chooses freerunning cost {cs.toNotation} (CR 702.173a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose a freerunning cost (mode)"

@[noinline] private def answerChooseOptionSurgeCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a surge cost (CR 702.117a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that surge cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .surge
        surgeAnnounced := true
        surgeCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array EngineChange :=
      if altWb > 0 then
        #[.proposal (.waterbendActive true), .proposal (.waterbendGenericCap newWbCap)]
      else #[]
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .surge)),
      .proposal (.surgeAnnounced true),
      .proposal (.surgeCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal ++ wbChanges)
    let g := g.logMsg s!"{g.playerName p} chooses surge cost {cs.toNotation} (CR 702.117a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose a surge cost (mode)"

@[noinline] private def answerChooseOptionProwlCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a prowl cost (CR 702.76a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that prowl cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .prowl
        prowlAnnounced := true
        prowlCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array EngineChange :=
      if altWb > 0 then
        #[.proposal (.waterbendActive true), .proposal (.waterbendGenericCap newWbCap)]
      else #[]
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .prowl)),
      .proposal (.prowlAnnounced true),
      .proposal (.prowlCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal ++ wbChanges)
    let g := g.logMsg s!"{g.playerName p} chooses prowl cost {cs.toNotation} (CR 702.76a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose a prowl cost (mode)"

@[noinline] private def answerChooseOptionEmergeCost (g : Game) (p : PlayerId)
    (options : Array EmergeOption) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some opt := options[idx]? | throw "Choose an emerge cost (CR 702.119)"
    let some prop := g.proposedSpell | throw "No spell is waiting for an emerge cost"
    let some spell := g.findObject? prop.spellId | throw "The spell left the stack"
    let cs := opt.cost
    let rawFace := g.baseCard spell
    let extraHasX := prop.additionalCostPreservesX rawFace
    let nextChosenX? :=
      if !cs.containsX && !extraHasX && (spell.chosenX.isSome || rawFace.manaCost.containsX) then some 0 else spell.chosenX
    let altMana := g.entwineExtraMana prop cs (chosenX? := nextChosenX?)
    let altFace : CardDef := { rawFace with manaCost := altMana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that emerge cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let altLife := g.entwineLifeCost prop cs (chosenX? := spell'.chosenX)
    let altWb := g.entwineWaterbendCap prop cs (chosenX? := spell'.chosenX)
    let newPayLife := altLife + entLife + escLife + bbLife
    let newWbCap := baseWbCap + altWb
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .emerge
        emergeAnnounced := true
        emergeCost? := some opt
        emergeCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendActive := prop.waterbendActive || altWb > 0
        waterbendGenericCap := newWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let wbChanges : Array EngineChange :=
      if altWb > 0 then
        #[.proposal (.waterbendActive true), .proposal (.waterbendGenericCap newWbCap)]
      else #[]
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .emerge)),
      .proposal (.emergeAnnounced true),
      .proposal (.emergeCost (some opt)),
      .proposal (.emergeCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal ++ wbChanges)
    let cite := if opt.fromQuality?.isSome then "CR 702.119b" else "CR 702.119a"
    let g := g.logMsg s!"{g.playerName p} chooses emerge cost {cs.toNotation} ({cite})"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose an emerge cost (mode <n>)"

@[noinline] private def answerChooseOptionBlitzCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a blitz cost (CR 702.152a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that blitz cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .blitz
        blitzAnnounced := true
        blitzCost? := some cs
        blitzCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .blitz)),
      .proposal (.blitzAnnounced true),
      .proposal (.blitzCost (some cs)),
      .proposal (.blitzCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal)
    let g := g.logMsg s!"{g.playerName p} chooses blitz cost {cs.toNotation} (CR 702.152a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose a blitz cost (mode)"

@[noinline] private def answerChooseOptionStaticAltCost (g : Game) (p : PlayerId)
    (options : Array StaticAltCostOption) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some opt := options[idx]? | throw "Choose an alternative cost (CR 118.9a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let cs := opt.cost
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that alternative cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let g :=
      if opt.isSelfAlt then g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.selfAltCost]))
      else g
    let g :=
      match opt.onceSourceId? with
      | some srcId => g.record (GameEvent.optionalOnceActed g.turnNumber p srcId)
      | none => g
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .costSpec
        altCostAnnounced := true
        altCostSpec? := some cs
        altCostSourceId? := opt.onceSourceId?
        staticAltCostOptions := #[]
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .costSpec)),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.altCostSourceId opt.onceSourceId?),
      .proposal (.staticAltCostOptions #[]),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal)
    let g := g.logMsg s!"{g.playerName p} chooses alternative cost {cs.toNotation} (CR 118.9a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose an alternative cost (mode)"

@[noinline] private def answerChooseOptionEquipFreeAlt (g : Game) (p : PlayerId)
    (normalCost freeCost : ManaCost) (printedCost : CostSpec) (answer : ChoiceAnswer) :
    Except String Game := do
  let printedStr := OptionChoiceKind.formatEquipCost normalCost printedCost
  let useFree? : Option Bool :=
    match answer with
    | .mode 0 | .accept => some true
    | .mode 1 | .decline => some false
    | _ => none
  match useFree? with
  | none => throw s!"Choose {freeCost} (mode 0 / accept) or {printedStr} (mode 1 / decline)"
  | some useFree =>
    let some _ := g.proposedSpell | return g.change (.pending .none)
    let chosenCost := if useFree then freeCost else normalCost
    let baseChanges : Array EngineChange := #[
      .pending .none,
      .proposal (.altCostAnnounced true),
      .proposal (.alternativeCost useFree),
      .proposal (.cost chosenCost)]
    let changes :=
      if useFree then baseChanges.push (.proposal .clearActivationNonManaCosts)
      else baseChanges
    let g := g.changes changes
    let g :=
      if useFree then
        g.logMsg s!"{g.playerName p} chooses alternative equip cost {freeCost} (CR 118.9a)"
      else
        g.logMsg s!"{g.playerName p} chooses printed equip cost {printedStr}"
    return g.advanceProposalWindow .afterMorph

@[noinline] private def answerChooseOptionWarpCost (g : Game) (p : PlayerId)
    (options : Array CostSpec) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some cs := options[idx]? | throw "Choose a warp cost (CR 702.185a)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    let altFace : CardDef := { rawFace with manaCost := cs.mana }
    let some altPerm := g.proposalAltCleanPerm? prop altFace
      | throw s!"{rawFace.name} can't be cast for that warp cost"
    if !g.canPayStaticAltCostNonMana p prop.spellId cs then
      throw s!"{g.playerName p} cannot pay {cs.toNotation}"
    let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
      g.applyAltCostZeroXReset prop spell rawFace cs.containsX
    let newPayLife := cs.payLife + entLife + escLife + bbLife
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .warp
        warpAnnounced := true
        warpCost? := some cs
        warpCostOptions := #[]
        altCostAnnounced := true
        altCostSpec? := some cs
        payLife := newPayLife
        entwinePayLife := entLife
        escalatePayLife := escLife
        buybackPayLife := bbLife
        waterbendGenericCap := baseWbCap
        alternativeCost := true
        origPerm := altPerm }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell'
    let g := g.changes (#[
      .pending .none,
      .proposal (.chosenAltCast (some .warp)),
      .proposal (.warpAnnounced true),
      .proposal (.warpCost (some cs)),
      .proposal (.warpCostOptions #[]),
      .proposal (.altCostAnnounced true),
      .proposal (.altCostSpec (some cs)),
      .proposal (.payLife newPayLife),
      .proposal (.alternativeCost true),
      .proposal (.origPerm altPerm),
      .proposal (.cost newCost)] ++ xResetChgs.map EngineChange.proposal)
    let g := g.logMsg s!"{g.playerName p} chooses warp cost {cs.toNotation} (CR 702.185a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => throw "Choose a warp cost (mode)"

@[noinline] private def answerChooseOptionGyCast (g : Game) (p : PlayerId)
    (options : Array GyCastOption) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .mode idx =>
    let some chosen := options[idx]? | throw "Choose how to cast the spell from your graveyard (CR 601.2b)"
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let rawFace := g.baseCard spell
    match chosen with
    | .normalStatic => applyGyCastNormalStatic g p prop spell
    | .oneShotStatic eid ck? sub? => applyGyCastOneShotStatic g p prop spell eid ck? sub?
    | .flashback cs => applyGyCastFlashback g p prop spell cs
    | .harmonize cs => applyGyCastHarmonize g p prop spell cs
    | .escape cs => applyGyCastEscape g p prop spell rawFace cs
    | .mayhem cs => applyGyCastMayhem g p prop spell cs
    | .selfGraveyardExtra cs => applyGyCastSelfExtra g p prop spell cs
    | .selfGraveyardAlt cs => applyGyCastSelfAlt g p prop spell cs
    | .warp cs => applyGyCastWarp g p prop spell cs
    | .blitz cs => applyGyCastBlitz g p prop spell cs
    | .bestow cs => applyGyCastBestow g p prop spell cs
    | .jumpStart => applyGyCastJumpStart g p prop spell
    | .disturb cs =>
      match g.transformedBackFaceCardDef? spell with
      | none => throw s!"{rawFace.name} has no castable back face for disturb (CR 702.146a)"
      | some backFace =>
        let g := g.record (GameEvent.transformed g.turnNumber (g.snapshot spell) true
          (cause := .gameRule .spellCast))
        let g := g.change (.object spell.id (.disturbedCast true))
        let spell' := (g.findObject? spell.id).getD { spell with printed := backFace, status := { spell.status with transformed := true }, disturbedCast := true }
        let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.disturb]))
        let prop' : ProposedSpell :=
          { prop with
            gyCastAnnounced := true
            gyCastOptions := #[]
            chosenAltCast := some .disturb
            altCostAnnounced := true
            altCostSpec? := some cs
            disturbCost? := some cs
            castingDisturb := true
            payLife := cs.payLife + prop.additionalPayLife
            alternativeCost := true }
        let (_, cost) := prop'.effectiveFaceAndCost g spell'
        let g := g.changes #[
          .pending .none,
          .proposal (.gyCastAnnounced true),
          .proposal (.chosenAltCast (some .disturb)),
          .proposal (.altCostAnnounced true),
          .proposal (.altCostSpec (some cs)),
          .proposal (.disturbCost (some cs)),
          .proposal (.castingDisturb true),
          .proposal (.cost cost),
          .proposal (.payLife (cs.payLife + prop.additionalPayLife)),
          .proposal (.alternativeCost true)]
        let g := g.logMsg s!"{g.playerName p} casts {backFace.name} transformed via disturb ({cs.toNotation}) (CR 702.146a)"
        return g.advanceProposalWindow .afterMorph
  | _ => throw "Choose how to cast the spell from your graveyard (mode)"

/-- Handle `ResolutionChoice.chooseOption`. -/
def answerChooseOption (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId)
    (kind : OptionChoiceKind) (answer : ChoiceAnswer) : Except String Game :=
  match kind with
  | .mode target available _ => answerChooseOptionMode g p target available answer
  | .subtype .. | .cardType .. | .parity .. | .landOrNonland .. | .leftOrRight .. | .keyword .. | .player .. | .chooseTransformOpponent .. | .color ..
  | .chooseCommanderColor ..
  | .gollumChooseKind .. | .gollumChooseOpponent .. | .gollumOppGuess .. =>
    answerChooseOptionBasic g p kind answer
  | .counterKind .. | .counterModify .. =>
    answerChooseOptionCounters g p resolvingForObj kind answer
  | .attackTarget .. | .targetChooser .. | .assistPlayer .. | .assistManaWindow | .payBlockTax .. | .assistPay .. =>
    answerChooseOptionCombatAssist g p kind answer
  | .secretBid .. | .secretBidWinner .. | .demonstrateOpponent .. | .attachAuraToPlayer .. =>
    answerChooseOptionBidDemoAura g p kind answer
  | .flashbackCost options =>
    answerChooseOptionFlashbackCost g p options answer
  | .harmonizeCost options =>
    answerChooseOptionHarmonizeCost g p options answer
  | .sneakCost options =>
    answerChooseOptionSneakCost g p options answer
  | .warpCost options =>
    answerChooseOptionWarpCost g p options answer
  | .staticAltCost options =>
    answerChooseOptionStaticAltCost g p options answer
  | .equipFreeAlt normalCost freeCost printedCost =>
    answerChooseOptionEquipFreeAlt g p normalCost freeCost printedCost answer
  | .blitzCost options =>
    answerChooseOptionBlitzCost g p options answer
  | .dashCost options =>
    answerChooseOptionDashCost g p options answer
  | .spectacleCost options =>
    answerChooseOptionSpectacleCost g p options answer
  | .freerunningCost options =>
    answerChooseOptionFreerunningCost g p options answer
  | .surgeCost options =>
    answerChooseOptionSurgeCost g p options answer
  | .prowlCost options =>
    answerChooseOptionProwlCost g p options answer
  | .moreThanMeetsTheEyeCost options =>
    answerChooseOptionMoreThanMeetsTheEyeCost g p options answer
  | .plotCost cardId options =>
    match answer with
    | .mode idx =>
      match options[idx]? with
      | none => .error "Choose a plot cost (CR 702.170a)"
      | some (mc, lc) => (g.change (.pending .none)).completePlotCard p cardId mc lc
    | .decline =>
      .ok ((g.change (.pending .none)).logMsg s!"{g.playerName p} declines to plot")
    | _ => .error "Choose a plot cost (mode) or decline"
  | .graveyardCastPermission options =>
    answerChooseOptionGyCast g p options answer
  | .payLifeAmount maxLife _ =>
    let amt? : Option Nat :=
      match answer with
      | .decline => some 0
      | .mode n => some n
      | _ => none
    match amt? with
    | none => .error s!"Choose an amount of life to pay (0 to {maxLife}), or decline"
    | some n =>
      if n > maxLife then
        .error s!"You can pay at most {maxLife} life (CR 119.4)"
      else
        .ok ((g.deliverPayLifeAmount n).finishResolutionChoice)
  | .payPlayerCounters kind minAmt maxAmt _ =>
    let amt? : Option Nat :=
      match answer with
      | .decline => some 0
      | .mode n => some n
      | _ => none
    match amt? with
    | none => .error s!"Choose how many {kind.oracleName} counters to pay ({minAmt} to {maxAmt}), or decline"
    | some n =>
      if n == 0 then
        .ok ((g.deliverPayPlayerCountersAmount 0).finishResolutionChoice)
      else if n < minAmt || n > maxAmt then
        .error s!"Choose between {minAmt} and {maxAmt} {kind.oracleName} counters to pay, or decline"
      else
        .ok ((g.deliverPayPlayerCountersAmount n).finishResolutionChoice)
  | .payManaX mc _ anyManaColor? maxX? =>
    match answer with
    | .decline =>
      .ok ((g.deliverPayManaX none).finishResolutionChoice)
    | .mode x =>
      if maxX?.any (fun cap => x > cap) then
        .error s!"Choose a value for X between 0 and {maxX?.getD 0} to pay {mc}, or decline"
      else
      let paidCost : ManaCost :=
        match anyManaColor? with
        | some col => { symbols := Array.replicate x (.colored col) }
        | none => mc.substituteX x
      if !(g.findPlayer? p).any (fun pl => pl.manaPool.canPay paidCost (g.withSpendAsAnyColor p {})) then
        .error s!"{g.playerName p} cannot pay {paidCost}; add mana first"
      else do
        let forObj := g.resolvingSpell <|> g.resolvingAbility
        let g ← if paidCost.includesManaPayment then g.payCost p paidCost (forObject := forObj) else pure g
        let g := g.logMsg (if paidCost.includesManaPayment then s!"{g.playerName p} pays {paidCost}" else s!"{g.playerName p} pays 0")
        return (g.deliverPayManaX (some x)).finishResolutionChoice
    | _ => .error s!"Choose a value for X to pay {mc}, or decline"
  | .collectEvidenceX maxMv _ =>
    match answer with
    | .decline =>
      .ok ((g.deliverCollectEvidenceX none).finishResolutionChoice)
    | .mode x =>
      if x > maxMv then
        .error s!"Choose a value for X between 0 and {maxMv} to collect evidence, or decline"
      else
        .ok ((g.deliverCollectEvidenceX (some x)).finishResolutionChoice)
    | _ => .error s!"Choose a value for X between 0 and {maxMv} to collect evidence, or decline"
  | .numberRange lo hi _ =>
    match answer with
    | .mode n =>
      if lo ≤ n && n ≤ hi then
        let g := g.logMsg s!"{g.playerName p} chooses {n}"
        let g := (g.deliverStepOutcomeToInterp? { chosenNumber := Int.ofNat n, succeeded := true }).getD g
        .ok g.finishResolutionChoice
      else
        .error s!"Choose a number between {lo} and {hi}"
    | _ => .error s!"Choose a number between {lo} and {hi}"
  | .chooseNamedCopyCard sourceId options =>
    match answer with
    | .mode idx =>
      match options[idx]? with
      | none => .error "Choose one of the available card names"
      | some chosen =>
        let cause := g.resolvingOrRuleCause p
        let srcEo : EventObject :=
          match g.findObject? sourceId with
          | some o => g.snapshot o
          | none => { id := some sourceId }
        let g := g.record (GameEvent.rules g.turnNumber (.permanent (.chosenCopyName srcEo chosen)) cause)
        let copyId : ObjectId := ⟨g.nextObjectId⟩
        let copyObj : GameObject := {
          id := copyId
          printed := chosen.toCardDef
          owner := p
          controller := some p
          zone := .outside p
          timestamp := g.timestamp + 1
          isCopy := true
        }
        let g := g.record (GameEvent.created g.turnNumber p (g.snapshot copyObj) (cause := cause))
        let g := g.logMsg s!"{g.playerName p} chooses {chosen.name} and creates a copy of it"
        .ok (g.change (.pending (.resolutionChoice p (.castDuringResolution {
          eligible := #[copyId]
          withoutPaying := false
          acceptSingle := true
          defaultTryCast := false
          agentTryCast := true
          cleanup := .ceaseCopy
          prompt := s!"may cast the copy of {chosen.name} (accept/cast), or decline"
        }))))
    | .decline =>
      if options.isEmpty then .ok g.finishResolutionChoice
      else .error "Choose one of the available card names"
    | _ => .error "Choose one of the available card names (mode)"
  | .cardName sourceId? _ landsOnly creaturesOnly appendChosenName thenChooseCreatureType =>
    match answer with
    | .name nm =>
      let trimmed := nm.trimAscii.toString
      if trimmed.isEmpty then
        .error (if landsOnly then "Choose a land card name" else if creaturesOnly then "Choose a creature card name" else "Choose a card name")
      else
        let invalidLandName : Bool :=
          if !landsOnly then false
          else
            let knownLandInGame := g.objects.any fun o =>
              !o.printed.isToken && o.printed.name == trimmed && o.printed.types.contains .land
            let knownNonlandInGame := g.objects.any fun o =>
              o.printed.name == trimmed && !o.printed.types.contains .land
            let obviousToken := #[
              "Treasure", "Food", "Clue", "Blood", "Inkling", "Pest", "Spirit", "Fractal",
              "Elemental", "Soldier", "Goblin", "Zombie", "Saproling", "Beast", "Angel", "Human"
            ].contains trimmed
            (!knownLandInGame) && (knownNonlandInGame || obviousToken)
        let invalidCreatureName : Bool :=
          if !creaturesOnly then false
          else
            let knownCreatureInGame := g.objects.any fun o =>
              !o.printed.isToken && o.printed.name == trimmed && o.printed.types.contains .creature
            let knownNoncreatureInGame := g.objects.any fun o =>
              !o.printed.isToken && o.printed.name == trimmed && !o.printed.types.contains .creature
            let obviousNoncreatureToken := #[
              "Treasure", "Food", "Clue", "Blood", "Map", "Powerstone", "Junk", "Lander"
            ].contains trimmed
            (!knownCreatureInGame) && (knownNoncreatureInGame || obviousNoncreatureToken)
        if invalidLandName then
          .error s!"\"{trimmed}\" is not a land card name (CR 201.4)"
        else if invalidCreatureName then
          .error s!"\"{trimmed}\" is not a creature card name (CR 201.4)"
        else
          let g :=
            match sourceId? with
            | some sid =>
              if (g.findObject? sid).isSome then
                if appendChosenName then g.changeObject sid (.addChosenName trimmed)
                else g.changeObject sid (.chosenName (some trimmed))
              else g
            | none => g
          let g := g.logMsg s!"{g.playerName p} chooses {trimmed}"
          if thenChooseCreatureType then
            match sourceId? with
            | some sid =>
              let srcName := ((g.findObject? sid).map g.name).getD "source"
              let baseTypes := g.battlefieldCreatureTypes
              let fallbacks : Array CardSubtype :=
                #[.doctor, .human, CardSubtype.ofName "Dalek", CardSubtype.ofName "Cyberman", .wizard, .elf, .goblin]
              let types := fallbacks.foldl (fun acc t => if acc.contains t then acc else acc.push t) baseTypes
              .ok (g.beginResolutionChoice p
                (.chooseOption (.subtype types (mustBeInList := false)
                  s!"choose a creature type for {srcName}"
                  (setChosenOnSource? := some sid)))
                s!"{g.playerName p} chooses a creature type for {srcName}")
            | none => .ok g.finishResolutionChoice
          else
            match g.deliverStepOutcomeToInterp? { chosenName? := some trimmed, succeeded := true } with
            | some g' => .ok g'.finishResolutionChoice
            | none => .ok g.finishResolutionChoice
    | _ => .error (if landsOnly then "Choose a land card name" else if creaturesOnly then "Choose a creature card name" else "Choose a card name")
  | .tapOrUntap objectIds cause _ =>
    match answer with
    | .mode 0 =>
      let g := g.withBatch (some cause) fun g =>
        objectIds.foldl (fun g oid =>
          match g.findObject? oid with
          | some o => if o.isOnBattlefield && !o.status.tapped then g.becomeTapped o (cause := some cause) else g
          | none => g) g
      .ok g.finishResolutionChoice
    | .mode 1 =>
      let g := g.withBatch (some cause) fun g =>
        g.untapPermanentsLoop objectIds (cause := some cause) (logged := true)
      .ok g.finishResolutionChoice
    | _ => .error "Choose tap (0) or untap (1)"
  | .searchHandOrGraveyard cardIds libOwner shufflesLibrary after cause =>
    match answer with
    | .mode 0 =>
      let g := g.withBatch (some cause) fun g => g.placeSearchedHandLoop p cardIds (cause := some cause)
      let g :=
        if g.pending != .none then
          g.chainWork (.finishSearchAfterPlace p none .hand after shufflesLibrary cardIds (some cause) (some libOwner))
        else
          g.finishSearchAfterPlace p none .hand after shufflesLibrary cardIds (some cause) (some libOwner)
      .ok g.finishResolutionChoice
    | .mode 1 =>
      let g := g.withBatch (some cause) fun g => g.placeSearchedGraveyardLoop cardIds (cause := some cause)
      let g :=
        if g.pending != .none then
          g.chainWork (.finishSearchAfterPlace p none .graveyard after shufflesLibrary #[] (some cause) (some libOwner))
        else
          g.finishSearchAfterPlace p none .graveyard after shufflesLibrary #[] (some cause) (some libOwner)
      .ok g.finishResolutionChoice
    | _ => .error "Choose hand (0) or graveyard (1)"
  | .searchHandOrBattlefield cardIds tapped libOwner shufflesLibrary after cause =>
    match answer with
    | .mode 0 =>
      let g := g.withBatch (some cause) fun g => g.placeSearchedHandLoop p cardIds (cause := some cause)
      let g :=
        if g.pending != .none then
          g.chainWork (.finishSearchAfterPlace p none .hand after shufflesLibrary cardIds (some cause) (some libOwner))
        else
          g.finishSearchAfterPlace p none .hand after shufflesLibrary cardIds (some cause) (some libOwner)
      .ok g.finishResolutionChoice
    | .mode 1 =>
      let g := g.placeSearchedBatch p cardIds tapped (cause := some cause)
      let g :=
        if g.pending != .none then
          g.chainWork (.finishSearchAfterPlace p none (.battlefield tapped) after shufflesLibrary #[] (some cause) (some libOwner))
        else
          g.finishSearchAfterPlace p none (.battlefield tapped) after shufflesLibrary #[] (some cause) (some libOwner)
      .ok g.finishResolutionChoice
    | _ => .error "Choose hand (0) or battlefield (1)"
  | .eachMayDiscardHandAndDraw drawCount rem choseYes cause shuffleGy =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .decline | .mode 1 => some false
      | _ => none
    match chosenYes? with
    | none =>
      if shuffleGy then
        .error "Choose whether to shuffle your hand and graveyard into your library (accept/mode 0, or decline/mode 1)"
      else
        .error "Choose whether to discard your hand (accept/mode 0, or decline/mode 1)"
    | some yes =>
      let actDesc := if shuffleGy then "shuffle their hand and graveyard into their library" else "discard their hand"
      let g := g.logMsg
        (if yes then s!"{g.playerName p} chooses to {actDesc}"
         else s!"{g.playerName p} declines to {actDesc}")
      let choseYes' := if yes then choseYes.push p else choseYes
      let (g1, out?) := g.stepEachMayDiscardHandAndDraw drawCount rem choseYes' cause shuffleGy
      let g2 := match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      .ok g2.finishResolutionChoice
  | .drawUpTo maxCards remaining cause prompt =>
    let amt? : Option Nat :=
      match answer with
      | .decline => some 0
      | .mode n => some n
      | _ => none
    match amt? with
    | none => .error s!"Choose how many cards to draw (0 to {maxCards}), or decline"
    | some n =>
      if n > maxCards then .error s!"You may draw at most {maxCards} card(s)"
      else
        let g := if n > 0 then g.draw p n (cause := some cause) else g
        if g.over then
          .ok g.finishResolutionChoice
        else
          let livingRem := remaining.filter g.stillInGame
          if g.drawPaused || g.pending != .none then
            let g :=
              if livingRem.isEmpty then g
              else g.chainWork (.finishPostStep (.continueDrawUpTo maxCards livingRem cause prompt))
            .ok g.finishResolutionChoice
          else
            match livingRem[0]? with
            | some nextP =>
              .ok (g.change (.pending (.resolutionChoice nextP
                (.chooseOption (.drawUpTo maxCards (livingRem.extract 1 livingRem.size) cause prompt)))))
            | none => .ok g.finishResolutionChoice
  | .optionalBehold quality =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error s!"Choose whether to behold a {quality} (accept/mode 0, or decline/mode 1)"
    | some true =>
      if (g.beholdQualityCandidates p quality).isEmpty then
        .error s!"{g.playerName p} has no {quality} to behold"
      else
        let g := g.changes #[
          .pending .none,
          .proposal (.optionalBeholdAnnounced true),
          .proposal (.needsBehold (some quality))]
        let g := g.logMsg s!"{g.playerName p} chooses to behold a {quality} as an additional cost (CR 601.2b)"
        .ok (g.advanceProposalWindow .afterAdditionalCost)
    | some false =>
      let g := g.changes #[
        .pending .none,
        .proposal (.optionalBeholdAnnounced true),
        .proposal (.needsBehold none)]
      .ok (g.advanceProposalWindow .afterAdditionalCost)
  | .optionalBlight amount =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error s!"Choose whether to blight {amount} (accept/mode 0, or decline/mode 1)"
    | some true =>
      let exclId := g.proposedSpell.map (·.spellId)
      if amount > 0 && (g.blightCandidates p exclId amount).isEmpty then
        .error s!"{g.playerName p} controls no creature to blight"
      else
        let g := g.changes #[
          .pending .none,
          .proposal (.optionalBlightAnnounced true),
          .proposal (.needsBlight amount)]
        let g := g.logMsg s!"{g.playerName p} chooses to blight {amount} as an additional cost (CR 601.2b / 701.68)"
        .ok (g.advanceProposalWindow .afterX)
    | some false =>
      let g := g.changes #[
        .pending .none,
        .proposal (.optionalBlightAnnounced true),
        .proposal (.needsBlight 0)]
      .ok (g.advanceProposalWindow .afterX)
  | .optionalCollectEvidence amount =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error s!"Choose whether to collect evidence {amount} (accept/mode 0, or decline/mode 1)"
    | some true =>
      let pick : CostPick :=
        .custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat amount)))
          .yourGraveyard (.filter (.isKind .card)) true)
      let sid? := g.proposedSpell.map (·.spellId)
      if amount > 0 && !g.costPicksPayable p sid? #[pick] then
        .error s!"{g.playerName p} cannot collect evidence {amount}"
      else
        let g :=
          match g.proposedSpell with
          | some prop =>
            let g0 := g.changes #[
              .pending .none,
              .proposal (.optionalCollectEvidenceAnnounced true),
              .proposal (.needsCollectEvidence (some amount))]
            let g0 := g0.record (GameEvent.announced g0.turnNumber prop.spellId
              (costs := #[.collectEvidence amount]))
            match g0.findObject? prop.spellId with
            | some spell =>
              let prop' := g0.proposedSpell.getD
                { prop with optionalCollectEvidenceAnnounced := true, needsCollectEvidence := some amount }
              let (_, newCost) := prop'.effectiveFaceAndCost g0 spell
              g0.changeProposal (.cost newCost)
            | none => g0
          | none =>
            g.changes #[
              .pending .none,
              .proposal (.optionalCollectEvidenceAnnounced true),
              .proposal (.needsCollectEvidence (some amount))]
        let g := g.logMsg s!"{g.playerName p} chooses to collect evidence {amount} as an additional cost (CR 601.2b / 701.59)"
        .ok (g.advanceProposalWindow .afterAdditionalCost)
    | some false =>
      let g := g.changes #[
        .pending .none,
        .proposal (.optionalCollectEvidenceAnnounced true),
        .proposal (.needsCollectEvidence none)]
      .ok (g.advanceProposalWindow .afterAdditionalCost)
  | .optionalChooseTypeBehold count =>
    match answer with
    | .decline =>
      let g := g.changes #[
        .pending .none,
        .proposal (.optionalChooseTypeBeholdAnnounced true)]
      .ok (g.advanceProposalWindow .afterAdditionalCost)
    | .name raw =>
      match CardSubtype.ofOracle? raw.trimAscii.toString with
      | some sub =>
        if !sub.isCreatureType then
          .error s!"\"{raw}\" is not a creature type (CR 205.3m)"
        else
          let excl := (g.proposedSpell.map fun pr => #[pr.spellId]).getD #[]
          if (g.beholdQualityCandidates p sub excl (creaturesOnly := true)).size < count then
            .error s!"{g.playerName p} does not have {count} {sub}(s) to behold"
          else
            let g :=
              match g.proposedSpell with
              | some pr => g.changeObject pr.spellId (.chosenCreatureType (some sub))
              | none => g
            let g := g.changes #[
              .pending .none,
              .proposal (.optionalChooseTypeBeholdAnnounced true),
              .proposal (.needsChooseTypeBehold count),
              .proposal (.needsBehold (some sub)),
              .proposal (.needsBeholdCount count),
              .proposal (.needsBeholdExile false),
              .proposal (.needsBeholdChosen #[])]
            let g := g.logMsg s!"{g.playerName p} chooses {sub} and chooses to behold {count} {sub}(s) as an additional cost (CR 601.2b)"
            .ok (g.advanceProposalWindow .afterAdditionalCost)
      | none => .error s!"\"{raw}\" is not a creature type (CR 205.3m)"
    | _ => .error s!"Choose a creature type (name <type>) to behold {count} creatures of that type, or decline"
  | .entwine entCost =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error "Choose whether to entwine the spell (accept/mode 0, or decline/mode 1)"
    | some true =>
      match g.proposedSpell with
      | none => .error "No spell is waiting for entwine (CR 702.42a)"
      | some prop =>
        match g.findObject? prop.spellId with
        | none => .error "The spell left the stack"
        | some spell =>
          let entOpts := g.proposalEntwineCosts prop spell
          let nextIdx := prop.entwineNextIdx + 1
          let hasMore := nextIdx < entOpts.size
          let newSpecs := prop.entwineCostSpecs.push entCost
          let newPending : CostSpec :=
            { items := (prop.entwinePendingCostSpec?.map (·.items)).getD #[] ++ entCost.items }
          let chosenX? := g.chosenXOf? prop.spellId
          let entLife := g.entwineLifeCost prop entCost (chosenX? := chosenX?)
          let entWbCap := g.entwineWaterbendCap prop entCost (chosenX? := chosenX?)
          let hasEntWb := entWbCap > 0 || entCost.waterbendExpr?.isSome
          let chgs : Array EngineChange :=
            #[.pending .none,
              .proposal (.entwineNextIdx nextIdx),
              .proposal (.entwined true),
              .proposal (.entwineCostSpecs newSpecs),
              .proposal (.entwinePendingCostSpec (some newPending))] ++
            (if hasMore then #[] else #[.proposal (.entwineAnnounced true)]) ++
            (if entLife > 0 then
              #[.proposal (.payLife (prop.payLife + entLife)),
                .proposal (.entwinePayLife (prop.entwinePayLife + entLife))]
             else #[]) ++
            (if hasEntWb then
              #[.proposal (.waterbendActive true),
                .proposal (.waterbendGenericCap (prop.waterbendGenericCap + entWbCap))]
             else #[])
          let g := g.changes chgs
          if hasMore then
            let g := g.logMsg s!"{g.playerName p} chooses to pay entwine ({entCost.toNotation}) for {g.name spell} (CR 702.42a)"
            .ok (g.advanceProposalWindow .afterX)
          else
            let effModes := g.evalSpellModes p spell
            let allIdxs := (List.range effModes.size).toArray
            let g := g.record (GameEvent.announced g.turnNumber prop.spellId (modes := allIdxs) (costs := #[.entwine]))
            let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := some spell.id))
            let g := g.logMsg s!"{g.playerName p} entwines {g.name spell} (CR 702.42a)"
            .ok (g.afterModesChosen p)
    | some false =>
      match g.proposedSpell with
      | none => .ok (g.change (.pending .none))
      | some prop =>
        match g.findObject? prop.spellId with
        | none => .ok (g.change (.pending .none))
        | some spell =>
          let entOpts := g.proposalEntwineCosts prop spell
          let nextIdx := prop.entwineNextIdx + 1
          let hasMore := nextIdx < entOpts.size
          let chgs : Array EngineChange :=
            #[.pending .none,
              .proposal (.entwineNextIdx nextIdx)] ++
            (if hasMore then #[] else #[.proposal (.entwineAnnounced true)])
          let g := g.changes chgs
          if hasMore then
            .ok (g.advanceProposalWindow .afterX)
          else if prop.entwined then
            let effModes := g.evalSpellModes p spell
            let allIdxs := (List.range effModes.size).toArray
            let g := g.record (GameEvent.announced g.turnNumber prop.spellId (modes := allIdxs) (costs := #[.entwine]))
            let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := some spell.id))
            let g := g.logMsg s!"{g.playerName p} entwines {g.name spell} (CR 702.42a)"
            .ok (g.afterModesChosen p)
          else
            .ok (g.advanceProposalWindow .afterX)
  | .offspring instIdx offOrigin offCost =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error "Choose whether to pay offspring (accept/mode 0, or decline/mode 1)"
    | some true =>
      match g.proposedSpell with
      | none => .error "No spell is waiting for offspring (CR 702.175a)"
      | some prop =>
        match g.findObject? prop.spellId with
        | none => .error "The spell left the stack"
        | some spell =>
          let offInsts := g.proposedSpellOffspringInstances prop spell
          let nextIdx := instIdx + 1
          let doneAll := nextIdx >= offInsts.size
          let newTimes := prop.timesOffspring + 1
          let newSpecs := prop.offspringPaidSpecs.push offCost
          let g := g.record (GameEvent.announced g.turnNumber spell.id
            (costs := #[.offspring 1 offOrigin]))
          let prop' : ProposedSpell :=
            { prop with
              timesOffspring := newTimes
              offspringPendingIdx := nextIdx
              offspringAnnounced := doneAll
              offspringPaidSpecs := newSpecs }
          let (_, newCost) := prop'.effectiveFaceAndCost g spell
          let g := g.changes #[
            .pending .none,
            .proposal (.timesOffspring newTimes),
            .proposal (.offspringPendingIdx nextIdx),
            .proposal (.offspringAnnounced doneAll),
            .proposal (.offspringPaidSpecs newSpecs),
            .proposal (.cost newCost)]
          let g := g.logMsg s!"{g.playerName p} chooses to pay offspring ({offCost.toNotation}) for {g.name spell} (CR 702.175a)"
          .ok (g.advanceProposalWindow .afterAdditionalCost)
    | some false =>
      match g.proposedSpell with
      | none => .ok (g.change (.pending .none))
      | some prop =>
        match g.findObject? prop.spellId with
        | none => .ok (g.change (.pending .none))
        | some spell =>
          let offInsts := g.proposedSpellOffspringInstances prop spell
          let nextIdx := instIdx + 1
          let doneAll := nextIdx >= offInsts.size
          let g := g.changes #[
            .pending .none,
            .proposal (.offspringPendingIdx nextIdx),
            .proposal (.offspringAnnounced doneAll)]
          .ok (g.advanceProposalWindow .afterAdditionalCost)
  | .buyback bbCost =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error "Choose whether to pay buyback (accept/mode 0, or decline/mode 1)"
    | some true =>
      match g.proposedSpell with
      | none => .error "No spell is waiting for buyback (CR 702.27a)"
      | some prop =>
        match g.findObject? prop.spellId with
        | none => .error "The spell left the stack"
        | some spell =>
          let bbOpts := g.proposalBuybackCosts prop spell
          let bbCost := bbOpts[prop.buybackNextIdx]?.getD bbCost
          let nextIdx := prop.buybackNextIdx + 1
          let hasMore := nextIdx < bbOpts.size
          let newSpecs := prop.buybackCostSpecs.push bbCost
          let newPending? := pendingNonManaCostSpec? newSpecs
          let chosenX? := g.chosenXOf? prop.spellId
          let bbLife := g.entwineLifeCost prop bbCost (chosenX? := chosenX?)
          let bbWbCap := g.entwineWaterbendCap prop bbCost (chosenX? := chosenX?)
          let hasBbWb := bbWbCap > 0 || bbCost.waterbendExpr?.isSome
          let prop' : ProposedSpell :=
            { prop with
              buybackNextIdx := nextIdx
              buybackPaid := true
              buybackAnnounced := !hasMore
              buybackCostSpecs := newSpecs
              buybackPendingCostSpec? := newPending?
              payLife := prop.payLife + bbLife
              buybackPayLife := prop.buybackPayLife + bbLife
              waterbendActive := prop.waterbendActive || hasBbWb
              waterbendGenericCap := prop.waterbendGenericCap + bbWbCap }
          let (_, newCost) := prop'.effectiveFaceAndCost g spell
          let chgs : Array EngineChange :=
            #[.pending .none,
              .proposal (.buybackNextIdx nextIdx),
              .proposal (.buybackPaid true),
              .proposal (.buybackCostSpecs newSpecs),
              .proposal (.buybackPendingCostSpec newPending?),
              .proposal (.cost newCost)] ++
            (if hasMore then #[] else #[.proposal (.buybackAnnounced true)]) ++
            (if bbLife > 0 then
              #[.proposal (.payLife (prop.payLife + bbLife)),
                .proposal (.buybackPayLife (prop.buybackPayLife + bbLife))]
             else #[]) ++
            (if hasBbWb then
              #[.proposal (.waterbendActive true),
                .proposal (.waterbendGenericCap (prop.waterbendGenericCap + bbWbCap))]
             else #[])
          let g := g.changes chgs
          let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.buyback]))
          let g := g.logMsg s!"{g.playerName p} chooses to pay buyback ({bbCost.toNotation}) for {g.name spell} (CR 702.27a)"
          .ok (g.advanceProposalWindow .afterAdditionalCost)
    | some false =>
      match g.proposedSpell with
      | none => .ok (g.change (.pending .none))
      | some prop =>
        match g.findObject? prop.spellId with
        | none => .ok (g.change (.pending .none))
        | some spell =>
          let bbOpts := g.proposalBuybackCosts prop spell
          let nextIdx := prop.buybackNextIdx + 1
          let hasMore := nextIdx < bbOpts.size
          let chgs : Array EngineChange :=
            #[.pending .none,
              .proposal (.buybackNextIdx nextIdx)] ++
            (if hasMore then #[] else #[.proposal (.buybackAnnounced true)])
          let g := g.changes chgs
          .ok (g.advanceProposalWindow .afterAdditionalCost)
  | .miracleReveal cardId cost =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error "Choose whether to reveal for miracle (accept/mode 0, or decline/mode 1)"
    | some false => .ok g.finishResolutionChoice
    | some true =>
      match g.findObject? cardId with
      | some card =>
        if card.zone == .hand p then
          let cause := EventCause.gameRule .triggeredAbility
          let g := g.record (GameEvent.revealed g.turnNumber p #[cardId] (cause := some cause))
          let g := g.logMsg s!"{g.playerName p} reveals {g.name card} for its miracle trigger (CR 702.94a)"
          let wt : WaitingTrigger := {
            controller := p
            source := card
            ability := {
              word := .when
              pattern := .drawCard .you
              effect := default
            }
            pattern := .drawCard .you
            checked := true
            delayedTrigger := some (.miracleCast cardId cost, cause)
            eventCause := cause
          }
          let g := g.change (.waitingTriggers (g.waitingTriggers.push wt))
          .ok g.finishResolutionChoice
        else .ok g.finishResolutionChoice
      | none => .ok g.finishResolutionChoice
  | .removeCountersAmong options chosen cause maxCount? exactCount =>
    let commitAmong (g0 : Game) (picks : Array (ObjectId × CounterKind)) : Game :=
      if picks.isEmpty then g0
      else
        let byObj : Array (ObjectId × Array (CounterKind × Nat)) :=
          picks.foldl (fun acc (oid, k) =>
            match acc.findIdx? (·.1 == oid) with
            | some oi =>
              acc.modify oi fun (id', ks) =>
                match ks.findIdx? (·.1 == k) with
                | some ki => (id', ks.modify ki fun (k', c) => (k', c + 1))
                | none => (id', ks.push (k, 1))
            | none => acc.push (oid, #[(k, 1)])) #[]
        g0.withBatch (some cause) fun g1 =>
          byObj.foldl (fun gAcc (oid, ks) =>
            if (gAcc.findObject? oid).any (·.isOnBattlefield) then
              if h1 : ks.size = 1 then
                let (rk, rc) := ks[0]'(by omega)
                gAcc.recordRemoveCounters oid rk rc (byPlayer := some p) (cause := some cause)
              else
                gAcc.recordRemoveCountersMulti oid ks (byPlayer := some p) (cause := some cause)
            else gAcc) g1
    let remCount (picks : Array (ObjectId × CounterKind)) (oid : ObjectId) (k : CounterKind) : Nat :=
      let haveCnt := (g.findObject? oid).filter (·.isOnBattlefield) |>.map (·.status.counterCount k) |>.getD 0
      let usedCnt := (picks.filter fun (o', k') => o' == oid && k' == k).size
      haveCnt - usedCnt
    match answer with
    | .decline =>
      if exactCount && maxCount?.any (fun m => chosen.size < m) then
        .error s!"Choose a counter to remove ({chosen.size}/{maxCount?.getD 0} chosen)"
      else
        .ok ((commitAmong g chosen).finishResolutionChoice)
    | .mode idx =>
      match options[idx]? with
      | none => .error "Choose a permanent and counter kind to remove, or decline"
      | some (oid, k) =>
        if remCount chosen oid k == 0 then
          .error "No more counters of that kind remain on that permanent"
        else
          let chosen' := chosen.push (oid, k)
          let hitMax := maxCount?.any (fun m => chosen'.size >= m)
          let remOpts := options.filter fun (o', k') => remCount chosen' o' k' > 0
          if hitMax || remOpts.isEmpty then
            .ok ((commitAmong g chosen').finishResolutionChoice)
          else
            .ok (g.change (.pending (.resolutionChoice p
              (.chooseOption (.removeCountersAmong remOpts chosen' cause maxCount? exactCount)))))
    | _ => .error "Choose a permanent and counter kind to remove (mode <n>), or decline"
  | .clashOpponent actor opponents cause =>
    match answer with
    | .mode idx =>
      match opponents[idx]? with
      | none => .error "Choose an opponent to clash with"
      | some opp =>
        let (g1, out?) := g.startClashWithOpponent actor opp cause
        match out? with
        | some out =>
          let g2 := (g1.deliverStepOutcomeToInterp? out).getD g1
          .ok g2.finishResolutionChoice
        | none => .ok g1
    | .decline =>
      if opponents.isEmpty then
        let g1 := (g.deliverStepOutcomeToInterp? { clashWon := false, succeeded := false }).getD g
        .ok g1.finishResolutionChoice
      else .error "Choose an opponent to clash with"
    | _ => .error "Choose an opponent to clash with (mode <n>)"
  | .fatesealOpponent actor opponents amount =>
    match answer with
    | .mode idx =>
      match opponents[idx]? with
      | none => .error "Choose an opponent to fateseal"
      | some opp =>
        if !g.stillInGame opp || opp == actor || g.areTeammates actor opp then
          .error "Choose an opponent to fateseal"
        else
          let g1 := g.beginFatesealWithOpponent actor opp amount
          if g1.pending == .none then .ok g1.finishResolutionChoice
          else .ok g1
    | .decline =>
      if opponents.isEmpty then .ok g.finishResolutionChoice
      else .error "Choose an opponent to fateseal"
    | _ => .error "Choose an opponent to fateseal (mode <n>)"
  | .clashPlacement remaining chosenBottom actor actorWon cause winner? =>
    let putOnBottom? : Option Bool :=
      match answer with
      | .mode 0 | .decline => some false
      | .mode 1 | .accept => some true
      | _ => none
    match putOnBottom? with
    | none => .error "Choose whether to leave the card on top (mode 0 / decline) or put it on the bottom (mode 1 / accept)"
    | some toBottom =>
      -- CR 701.30c / 805.6: Collect every clashing player's top/bottom decision in APNAP order
      -- BEFORE moving any card, then move all cards chosen for the bottom simultaneously.
      let (g1, chosenBottom') :=
        match remaining[0]? with
        | some (ownerP, cid) =>
          let nm := ((g.findObject? cid).map g.name).getD "revealed card"
          if toBottom then
            (g, chosenBottom.push (ownerP, cid))
          else
            (g.logMsg s!"{g.playerName ownerP} leaves {nm} on top of their library (CR 701.30c)",
              chosenBottom)
        | none => (g, chosenBottom)
      let rest := remaining.extract 1 remaining.size |>.filter fun (q, cid) =>
        g1.stillInGame q && (g1.findObject? cid).any (·.zone == .library q)
      match rest[0]? with
      | some (nextP, nextCid) =>
        let nm := ((g1.findObject? nextCid).map g.name).getD "revealed card"
        .ok (g1.beginResolutionChoice nextP
          (.chooseOption (.clashPlacement rest chosenBottom' actor actorWon cause winner?))
          s!"{g1.playerName nextP} may put {nm} on the bottom of their library (CR 701.30a)")
      | none =>
        let toMove := chosenBottom'.filter fun (ownerP, cid) =>
          g1.stillInGame ownerP && (g1.findObject? cid).any (·.zone == .library ownerP)
        let g2 :=
          if toMove.isEmpty then g1
          else
            g1.withBatch (some cause) fun gB =>
              toMove.foldl (fun acc (ownerP, cid) =>
                if (acc.findObject? cid).any (·.zone == .library ownerP) then
                  let nm := ((acc.findObject? cid).map acc.name).getD "revealed card"
                  let (acc', _) := acc.move cid (.library ownerP) none
                    (libraryPosition := some .bottom) (cause := some cause)
                  acc'.logMsg s!"{acc'.playerName ownerP} puts {nm} on the bottom of their library (CR 701.30c)"
                else acc) gB
        let g2 :=
          match winner?.orElse (fun _ => if actorWon then some actor else none) with
          | some w =>
            if g2.stillInGame w then
              g2.record (GameEvent.wonClash g2.turnNumber w (cause := some cause))
            else g2
          | none => g2
        let g3 := g2.logMsg (if actorWon then
          s!"{g2.playerName actor} wins the clash (CR 701.30d)"
        else
          s!"{g2.playerName actor} does not win the clash (CR 701.30d)")
        let g4 := (g3.deliverStepOutcomeToInterp? { clashWon := actorWon, succeeded := actorWon }).getD g3
        .ok g4.finishResolutionChoice
  | .muldrothaType options =>
    match answer with
    | .mode idx =>
      match options[idx]? with
      | none => .error "Choose a permanent card type to cast this spell as"
      | some chosen@(_, ct) =>
        let g1 := g.changes #[
          .pending .none,
          .proposal (.muldrothaSlot (some chosen)),
          .proposal (.muldrothaSlotAnnounced true),
          .proposal (.muldrothaCandidates #[])]
        let g2 := g1.logMsg s!"{g1.playerName p} chooses {ct.englishName} as the permanent type (Muldrotha)"
        .ok (g2.advanceProposalWindow .entry)
    | _ => .error "Choose a permanent card type (mode <n>)"
  | .auguryType options =>
    match answer with
    | .mode idx =>
      match options[idx]? with
      | none => .error "Choose a nonland card type to cast this spell as"
      | some (slotId, ct) =>
        let g1 := g.changes #[
          .pending .none,
          .proposal (.augurySlot (some slotId)),
          .proposal (.augurySlotAnnounced true),
          .proposal (.auguryCandidates #[])]
        let g2 := g1.logMsg s!"{g1.playerName p} chooses {ct.englishName} as the card type"
        .ok (g2.advanceProposalWindow .entry)
    | _ => .error "Choose a nonland card type (mode <n>)"
  | .redistributeLife tgtP avail remTgts assigned cause =>
    match answer with
    | .decline =>
      if assigned.isEmpty then
        let g1 := g.logMsg s!"{g.playerName p} declines to redistribute life totals"
        .ok g1.finishResolutionChoice
      else
        .error s!"Choose which remaining life total {g.playerName tgtP} gets (mode <n>)"
    | .mode idx =>
      if h : idx < avail.size then
        let (_, chosenLife) := avail[idx]'h
        let avail' := avail.eraseIdx idx h
        let assigned' := assigned.push (tgtP, chosenLife)
        if hRem : 1 < remTgts.size then
          let nextTgt := remTgts[0]'(by omega)
          let nextRest := remTgts.extract 1 remTgts.size
          let g1 := (g.change (.pending (.resolutionChoice p (.chooseOption (.redistributeLife nextTgt avail' nextRest assigned' cause))))).logMsg
            s!"{g.playerName p} chooses which life total {g.playerName nextTgt} gets"
          .ok g1
        else
          let finalAssigned :=
            match remTgts[0]?, avail'[0]? with
            | some lastT, some (_, lastLife) => assigned'.push (lastT, lastLife)
            | _, _ => assigned'
          let anyChange := finalAssigned.any fun (pid, newLife) =>
            (g.findPlayer? pid).any (fun pl => pl.life != newLife)
          if !anyChange then
            let g1 := g.logMsg "Life totals remain unchanged"
            .ok g1.finishResolutionChoice
          else
            let g1 := g.withBatch (some cause) fun g =>
              finalAssigned.foldl (fun acc (pid, newLife) =>
                match acc.findPlayer? pid with
                | some pl =>
                  if pl.life == newLife then acc
                  else acc.setLife pid newLife s!"{pl.name}'s life total becomes {newLife}" (cause := some cause)
                | none => acc) g
            .ok g1.finishResolutionChoice
      else
        .error s!"Choose a valid life total index (0..{avail.size - 1})"
    | _ => .error s!"Choose which life total {g.playerName tgtP} gets (mode <n>)"
  | .optionalWaterbend wbMc =>
    let chosenYes? : Option Bool :=
      match answer with
      | .accept | .mode 0 => some true
      | .mode 1 | .decline => some false
      | _ => none
    match chosenYes? with
    | none => .error s!"Choose whether to waterbend {wbMc} (accept/mode 0, or decline/mode 1)"
    | some true =>
      match g.proposedSpell with
      | none => .error "No spell is waiting for an optional waterbend cost"
      | some prop =>
        match g.findObject? prop.spellId with
        | none => .error "The spell left the stack"
        | some spell =>
          let newCap := prop.waterbendGenericCap + wbMc.genericCount
          let prop' : ProposedSpell :=
            { prop with
              optionalWaterbendAnnounced := true
              optionalWaterbendPaid := true
              waterbendActive := true
              waterbendGenericCap := newCap }
          let (_, newCost) := prop'.effectiveFaceAndCost g spell
          let g := g.record (GameEvent.announced g.turnNumber prop.spellId
            (costs := #[.waterbend wbMc.genericCount]))
          let g := g.changes #[
            .pending .none,
            .proposal (.optionalWaterbendAnnounced true),
            .proposal (.optionalWaterbendPaid true),
            .proposal (.waterbendActive true),
            .proposal (.waterbendGenericCap newCap),
            .proposal (.cost newCost)]
          let g := g.logMsg s!"{g.playerName p} chooses to waterbend {wbMc} as an additional cost (CR 601.2b / 701.67)"
          .ok (g.advanceProposalWindow .afterX)
    | some false =>
      let g := g.changes #[
        .pending .none,
        .proposal (.optionalWaterbendAnnounced true),
        .proposal (.optionalWaterbendPaid false)]
      .ok (g.advanceProposalWindow .afterX)
  | .distributeCounters kind remaining candidates assigned cause =>
    let addAssigned (arr : Array (ObjectId × Nat)) (oid : ObjectId) : Array (ObjectId × Nat) :=
      match arr.findIdx? (·.1 == oid) with
      | some i => arr.modify i fun (x, c) => (x, c + 1)
      | none => arr.push (oid, 1)
    let commitDist (g0 : Game) (picks : Array (ObjectId × Nat)) : Game :=
      if picks.isEmpty then g0
      else
        g0.withBatch (some cause) fun g1 =>
          (execCounterOpStep g1 { controller := p } (picks.map Prod.fst)
            (.distribute kind (.const 0)) cause (distributeShares? := some (picks.map Prod.snd))).1
    let pickedId? : Option ObjectId :=
      match answer with
      | .mode idx => candidates[idx]?
      | .objects #[oid] => if candidates.contains oid then some oid else none
      | _ => none
    match answer with
    | .decline =>
      if candidates.isEmpty || remaining == 0 then
        .ok ((commitDist g assigned).finishResolutionChoice)
      else .error s!"Choose a permanent to receive a {kind.oracleName} counter"
    | _ =>
      match pickedId? with
      | none => .error s!"Choose a permanent to receive a {kind.oracleName} counter (mode <n> or choose <id>)"
      | some oid =>
        let assigned' := addAssigned assigned oid
        if remaining > 1 then
          .ok (g.change (.pending (.resolutionChoice p
            (.chooseOption (.distributeCounters kind (remaining - 1) candidates assigned' cause)))))
        else
          .ok ((commitDist g assigned').finishResolutionChoice)
  | .divideDamageAtResolution sourceId srcSnap? remaining candidates assigned cause =>
    let addAssigned (arr : Array (ObjectId × Nat)) (oid : ObjectId) : Array (ObjectId × Nat) :=
      match arr.findIdx? (·.1 == oid) with
      | some i => arr.modify i fun (x, c) => (x, c + 1)
      | none => arr.push (oid, 1)
    let commitDmg (g0 : Game) (picks : Array (ObjectId × Nat)) : Game :=
      if picks.isEmpty then g0
      else
        let srcObj? := (g0.findObject? sourceId).orElse (fun _ => g0.damageSourceById? sourceId)
        let effSnap? := srcSnap?.orElse (fun _ => srcObj?.map g0.snapshotDamageSource)
        let srcName := (srcObj?.map g0.name).orElse (fun _ => effSnap?.map (·.name)) |>.getD "The source"
        let hasDt := srcObj?.any g0.hasDeathtouch || effSnap?.any (·.hasDeathtouch)
        let hasLl := srcObj?.any g0.hasLifelink || effSnap?.any (·.hasLifelink)
        let llCtrl? := if hasLl then g0.lifelinkControllerOf (some sourceId) effSnap? else none
        g0.withBatch (some cause) fun g1 =>
          let startIdx := g1.events.size
          let g2 := picks.foldl (fun acc (oid, amt) =>
            if amt == 0 then acc
            else match acc.findObject? oid with
            | some o =>
              if o.isOnBattlefield then
                acc.markDamageOn o (Int.ofNat amt) s!"{srcName} deals {amt} damage to {acc.name o}"
                  (deathtouch := hasDt) (source := effSnap?) (sourceObj := srcObj?) (cause := some cause)
              else acc
            | none => acc) g1
          match llCtrl? with
          | some c =>
            let dealt := g2.dealtDamageAmountSince startIdx (combat := false) (srcId? := some sourceId)
            if dealt > 0 then g2.gainLife c dealt (cause := some cause) else g2
          | none => g2
    let pickedId? : Option ObjectId :=
      match answer with
      | .mode idx => candidates[idx]?
      | .objects #[oid] => if candidates.contains oid then some oid else none
      | _ => none
    match answer with
    | .decline =>
      if candidates.isEmpty || remaining == 0 then
        .ok ((commitDmg g assigned).finishResolutionChoice)
      else .error "Choose a creature to receive 1 damage"
    | _ =>
      match pickedId? with
      | none => .error "Choose a creature to receive 1 damage (mode <n> or choose <id>)"
      | some oid =>
        let assigned' := addAssigned assigned oid
        if remaining > 1 then
          .ok (g.change (.pending (.resolutionChoice p
            (.chooseOption (.divideDamageAtResolution sourceId srcSnap? (remaining - 1) candidates assigned' cause)))))
        else
          .ok ((commitDmg g assigned').finishResolutionChoice)
  | .damageRecipient candidates srcId? srcSnap? amount cause _ =>
    let picked? : Option Target :=
      match answer with
      | .mode idx => candidates[idx]?
      | .objects #[oid] => candidates.find? (· == .permanent oid)
      | _ => none
    match answer with
    | .decline =>
      if candidates.isEmpty then .ok g.finishResolutionChoice
      else .error "Choose a player or planeswalker to be dealt damage"
    | _ =>
      match picked? with
      | none => .error "Choose a legal player or planeswalker (mode <n> or choose <id>)"
      | some tgt =>
        let srcObj? := srcId?.bind g.damageSourceById?
        let srcName := (srcObj?.map g.name).orElse (fun _ => srcSnap?.map (·.name)) |>.getD "The source"
        let g :=
          match tgt with
          | .player pid =>
            if g.stillInGame pid then
              g.dealDamageToPlayers #[pid] (Int.ofNat amount)
                (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
            else g
          | .permanent oid =>
            match g.findObject? oid with
            | some perm =>
              if perm.isOnBattlefield then
                g.dealDamageFrom srcName perm (Int.ofNat amount)
                  (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
              else g
            | none => g
          | .card _ => g
        .ok g.finishResolutionChoice
  | .endure targetId ctrl amt cause =>
    if amt == 0 then
      -- CR 701.63b: Endure 0 does nothing.
      .ok g.finishResolutionChoice
    else
      let choice? : Option Bool :=
        match answer with
        | .mode 0 | .accept => some true
        | .mode 1 | .decline => some false
        | _ => none
      match choice? with
      | none => .error s!"Choose to put {amt} +1/+1 counter(s) on the permanent (mode 0) or create a {amt}/{amt} white Spirit token (mode 1)"
      | some true =>
        match g.findObject? targetId with
        | some cur =>
          if cur.isOnBattlefield && !g.cantPutCountersOn cur .plusOnePlusOne amt then
            let g1 := g.addCounters cur .plusOnePlusOne amt (byPlayer := some ctrl) (cause := some cause)
            .ok g1.finishResolutionChoice
          else
            let g1 := g.makeTokenSpecBatched ctrl (endureSpiritTokenSpec amt) 1 0 #[] (some cause)
            .ok g1.finishResolutionChoice
        | none =>
          let g1 := g.makeTokenSpecBatched ctrl (endureSpiritTokenSpec amt) 1 0 #[] (some cause)
          .ok g1.finishResolutionChoice
      | some false =>
        let g1 := g.makeTokenSpecBatched ctrl (endureSpiritTokenSpec amt) 1 0 #[] (some cause)
        .ok g1.finishResolutionChoice
  | .emergeCost options =>
    answerChooseOptionEmergeCost g p options answer
  | .madnessCost cardId options owner cause =>
    let putToGy (g0 : Game) : Game :=
      match g0.findObject? cardId with
      | some o =>
        if o.zone == .exile then
          let nm := g0.name o
          let (g', _) := g0.move cardId (.graveyard owner) none (cause := some cause)
          g'.logMsg s!"{nm} is put into {g'.playerName owner}'s graveyard (madness declined, CR 702.35a)"
        else g0
      | none => g0
    match answer with
    | .decline => .ok ((putToGy g).finishResolutionChoice)
    | .mode idx =>
      if idx == options.size then
        .ok ((putToGy g).finishResolutionChoice)
      else
        match options[idx]? with
        | none => .error "Choose a madness cost to cast the card, or decline"
        | some cost =>
          match g.findObject? cardId with
          | some o =>
            if o.zone != .exile then .ok g.finishResolutionChoice
            else
              .ok (g.change (.pending (.resolutionChoice p (.castDuringResolution {
                eligible := #[cardId]
                withoutPaying := false
                altCostSpec? := some cost
                acceptSingle := true
                defaultTryCast := false
                madnessFallbackOwner? := some owner
                prompt := s!"cast {g.name o} for its madness cost ({cost.toNotation}) (accept), or decline"
              }))))
          | none => .ok g.finishResolutionChoice
    | _ => .error "Choose a madness cost (mode <n>), or decline"
  | .spliceCards candidates _ =>
    match g.proposedSpell with
    | none => .error "No spell is waiting for splice choices"
    | some prop =>
      match g.findObject? prop.spellId with
      | none => .error "The spell left the stack"
      | some spell =>
        let finishSplice : Game :=
          (g.changes #[.pending .none, .proposal (.spliceAnnounced true)]).advanceProposalWindow .afterAdditionalCost
        match answer with
        | .decline => .ok finishSplice
        | .mode idx =>
          if idx == candidates.size then .ok finishSplice
          else
            match candidates[idx]? with
            | none => .error "Choose a card to splice from your hand, or decline to finish splicing"
            | some (cardId, spliceCost) =>
              match g.findObject? cardId with
              | none => .error "That card is no longer in your hand"
              | some card =>
                if card.zone != .hand p || prop.splicedCardIds.contains cardId then
                  .error "That card cannot be spliced right now (CR 702.47a)"
                else
                  let g := g.record (GameEvent.revealed g.turnNumber p #[cardId]
                    (cause := some (.costPayment .reveal p (some prop.spellId))))
                  let g := g.record (GameEvent.announced g.turnNumber prop.spellId
                    (costs := #[.splice #[cardId]]))
                  let newSplicedIds := prop.splicedCardIds.push cardId
                  let newSplicedCosts := prop.splicedCostSpecs.push spliceCost
                  let addedEffs := (card.printed.spellAbility.map (·.effect)).toArray
                  let newSplicedEffs := spell.splicedEffects ++ addedEffs
                  let g := g.change (.object spell.id (.splicedEffects newSplicedEffs))
                  let spell' := (g.findObject? spell.id).getD { spell with splicedEffects := newSplicedEffs }
                  let prop' : ProposedSpell :=
                    { prop with
                      splicedCardIds := newSplicedIds
                      splicedCostSpecs := newSplicedCosts
                      payLife := prop.payLife + spliceCost.payLife }
                  let (_, newCost) := prop'.effectiveFaceAndCost g spell'
                  let g := g.changes #[
                    .pending .none,
                    .proposal (.splicedCardIds newSplicedIds),
                    .proposal (.splicedCostSpecs newSplicedCosts),
                    .proposal (.cost newCost),
                    .proposal (.payLife (prop.payLife + spliceCost.payLife))]
                  let g := g.logMsg s!"{g.playerName p} reveals and splices {g.name card} ({spliceCost.toNotation}) onto {g.name spell'} (CR 702.47a)"
                  .ok (g.advanceProposalWindow .afterAdditionalCost)
        | _ => .error "Choose a card to splice (mode <n>), or decline to finish splicing"
  | .siegeProtector battleId opponents cause =>
    match answer with
    | .mode idx =>
      match opponents[idx]? with
      | none => .error "Choose an opponent to protect the Siege battle (CR 310.12a)"
      | some prot =>
        if !g.stillInGame prot then
          .error "That player is no longer in the game"
        else
          let g :=
            match g.findObject? battleId with
            | some b =>
              if b.isOnBattlefield then
                (g.record (GameEvent.protectorChanged g.turnNumber (g.snapshot b) (some prot)
                  (cause := cause))).logMsg
                  s!"{g.playerName prot} becomes the protector of {g.name b} (CR 704.5x–y)"
              else g
            | none => g
          .ok g.finishResolutionChoice
    | _ => .error "Choose an opponent to protect the Siege battle (mode <n>)"
  | .mutateCost options =>
    match answer with
    | .mode idx =>
      match options[idx]?, g.proposedSpell with
      | some cs, some prop =>
        match g.findObject? prop.spellId with
        | none => .error "The spell left the stack"
        | some spell =>
          let rawFace := g.baseCard spell
          let altFace : CardDef := { rawFace with manaCost := cs.mana }
          match g.proposalAltCleanPerm? prop altFace with
          | none => .error s!"{rawFace.name} can't be cast for its mutate cost"
          | some altPerm =>
            let g := g.record (GameEvent.announced g.turnNumber spell.id (costs := #[.mutate]))
            let spellM := (g.findObject? prop.spellId).getD spell
            let (g, spell', entLife, escLife, bbLife, baseWbCap, xResetChgs) :=
              g.applyAltCostZeroXReset prop spellM rawFace cs.containsX
            let newPayLife := cs.payLife + entLife + escLife + bbLife
            let prop' : ProposedSpell :=
              { prop with
                chosenAltCast := some .mutate
                mutateAnnounced := true
                mutateCost? := some cs
                mutateCostOptions := #[]
                altCostSpec? := some cs
                payLife := newPayLife
                entwinePayLife := entLife
                escalatePayLife := escLife
                buybackPayLife := bbLife
                waterbendGenericCap := baseWbCap
                alternativeCost := true
                origPerm := altPerm }
            let (_, cost) := prop'.effectiveFaceAndCost g spell'
            let g := g.change (.pending .none)
            let g := g.changeProposals
              (#[.chosenAltCast (some .mutate), .mutateAnnounced true, .mutateCost (some cs),
                .mutateCostOptions #[], .altCostSpec (some cs),
                .cost cost, .payLife newPayLife, .alternativeCost true, .origPerm altPerm] ++ xResetChgs)
            .ok (g.advanceProposalWindow .afterAdditionalCost)
      | _, _ => .error "Choose a mutate cost (CR 702.140a)"
    | .decline =>
      let g := g.change (.pending .none)
      let g := g.changeProposals #[.chosenAltCast none, .mutateAnnounced true, .mutateCostOptions #[]]
      .ok (g.advanceProposalWindow .afterAdditionalCost)
    | _ => .error "Choose a mutate cost (mode <n>), or decline"
  | .mutateOverOrUnder spellId targetId =>
    match answer with
    | .mode idx =>
      if idx > 1 then
        .error "Choose 0 (put on top) or 1 (put under) (CR 702.140c)"
      else
        let onTop := idx == 0
        let g :=
          match g.findObject? spellId, g.findObject? targetId with
          | some spell, some tgt =>
            if tgt.isOnBattlefield && spell.zone == Zone.stack then
              let spellName := g.name spell
              let tgtName := g.name tgt
              -- CR 707.10f / 731.2d: a resolving copy of a mutating creature spell merges as
              -- a token component; if placed on top, the merged permanent becomes a token.
              let spellIsToken := spell.isCopy || spell.printed.isToken
              let spellPrinted : CardDef :=
                if spellIsToken && !spell.printed.isToken then
                  { spell.printed with
                    isToken := true
                    otherFace := spell.printed.otherFace.map fun (f : CardDef) => { f with isToken := true } }
                else spell.printed
              let spellComp : MergedComponent := {
                card := spellPrinted
                owner := spell.owner
                isToken := spellIsToken
                isCommander := spell.isCommander
                faceDown := spell.status.faceDown
              }
              let tgtTopComp : MergedComponent := {
                card := tgt.printed
                owner := tgt.owner
                isToken := tgt.printed.isToken
                isCommander := tgt.isCommander
                faceDown := tgt.status.faceDown
              }
              let g :=
                if onTop then
                  let g := g.changeObject targetId (.printed spellPrinted)
                  let g := g.changeObject targetId (.mergedUnder (#[tgtTopComp] ++ tgt.mergedUnder))
                  -- CR 731.2e: A merged permanent's face-up/face-down status is determined
                  -- by its topmost component, and becoming face up via merge does not count
                  -- as turning face up (so "turned face up" abilities do not trigger).
                  if tgt.status.faceDown && !spell.status.faceDown then
                    g.changeObject targetId .clearFaceDownStatus
                  else g
                else
                  g.changeObject targetId (.mergedUnder (tgt.mergedUnder.push spellComp))
              -- CR 400.7a: carry over characteristic/ability grants placed on a resolving
              -- permanent spell copy on the stack (e.g. Choreographed Sparks haste/sacrifice).
              let g :=
                match spell.spellCopyEnterMods? with
                | none => g
                | some em =>
                  let g :=
                    if !em.grantKeywordsIndefinite.isEmpty then
                      g.createEffect (.layered (.objects #[targetId]) (.abilities { keywords := em.grantKeywordsIndefinite } .none) .indefinite)
                        (cause := some (.gameRule .mutate))
                    else g
                  let g :=
                    if !em.grantKeywordsUntilEot.isEmpty then
                      g.createEffect (.layered (.objects #[targetId]) (.abilities { keywords := em.grantKeywordsUntilEot } .none) .untilEndOfTurn)
                        (cause := some (.gameRule .mutate))
                    else g
                  match em.delayedAction? with
                  | some .sacrificeAtEndStep =>
                    let trig : TriggeredAbility :=
                      { pattern := .stepEachEndStep, effect := { body := .moveZone .this .graveyard .sacrifice {} } }
                    g.createEffect (.layered (.objects #[targetId]) (.abilities { triggeredAbilities := #[trig] } .none) .indefinite)
                      (cause := some (.gameRule .mutate))
                  | some .sacrificeAtYourEndStep =>
                    let trig : TriggeredAbility :=
                      { pattern := .stepYourEndStep, effect := { body := .moveZone .this .graveyard .sacrifice {} } }
                    g.createEffect (.layered (.objects #[targetId]) (.abilities { triggeredAbilities := #[trig] } .none) .indefinite)
                      (cause := some (.gameRule .mutate))
                  | _ => g
              let mergeEff : ContinuousEffectSpec :=
                .gameRule (.mergedPermanent targetId) (.untilSourceLeaves targetId)
              let g :=
                if g.activeEffects.any (fun (_, s) => s == mergeEff) then g
                else g.createEffect mergeEff (cause := some (.gameRule .mutate))
              let g := g.ceaseToExist spellId (cause := some (.gameRule .mutate))
              g.withBatch (some (.gameRule .mutate)) fun g0 =>
                let mergedPerm := (g0.findObject? targetId).getD tgt
                let g1 := g0.record (GameEvent.mutated g0.turnNumber (g0.snapshot mergedPerm) p
                  (cause := EventCause.gameRule .mutate))
                g1.logMsg s!"{spellName} mutates {if onTop then "over" else "under"} {tgtName} (CR 702.140c)"
            else g
          | _, _ => g
        .ok g.finishResolutionChoice
    | _ => .error "Choose 0 (put on top) or 1 (put under) (CR 702.140c)"
  | .secretChooseOpponent sourceId chooser opponents _ =>
    match answer with
    | .mode idx =>
      match opponents[idx]? with
      | none => .error "Choose an opponent secretly (mode <n>)"
      | some opp =>
        let g1 :=
          if (g.findObject? sourceId).isSome then
            (g.changeObject sourceId (.chosenPlayer (some opp))
              |>.changeObject sourceId (.secretChooser (some chooser))).logMsg
              s!"{g.playerName chooser} secretly chooses an opponent"
          else g
        let g2 := (g1.deliverStepOutcomeToInterp? { players := #[opp], succeeded := true }).getD g1
        .ok g2.finishResolutionChoice
    | _ => .error "Choose an opponent secretly (mode <n>)"
  | .secretCouncilVoteOtherPlayer ctrl srcId? dmgPerOpp drawPerYour rem votes cause isOptional =>
    let others := (g.apnapOrder.filter g.stillInGame).filter (· != p)
    match answer with
    | .decline =>
      if isOptional then
        .ok ((g.logMsg s!"{g.playerName p} declines to vote an additional time").stepSecretCouncilVoteOtherPlayer
          ctrl srcId? dmgPerOpp drawPerYour rem votes cause).finishResolutionChoice
      else
        .error "Vote for another player (mode <n>); you cannot abstain"
    | .mode idx =>
      match others[idx]? with
      | none => .error (if isOptional then "Vote for another player (mode <n>), or decline" else "Vote for another player (mode <n>); you cannot abstain")
      | some nominee =>
        .ok (g.stepSecretCouncilVoteOtherPlayer ctrl srcId? dmgPerOpp drawPerYour rem
          (votes.push (p, nominee)) cause).finishResolutionChoice
    | _ => .error (if isOptional then "Vote for another player (mode <n>), or decline" else "Vote for another player (mode <n>); you cannot abstain")
  | .secretCouncilVotePlayer ctrl rem votes cause isOptional =>
    let living := g.apnapOrder.filter g.stillInGame
    match answer with
    | .decline =>
      if isOptional then
        .ok ((g.logMsg s!"{g.playerName p} declines to vote an additional time").stepSecretCouncilVotePlayer
          ctrl rem votes cause).finishResolutionChoice
      else
        .error "Vote for a player (mode <n>); you cannot abstain"
    | .mode idx =>
      match living[idx]? with
      | none => .error (if isOptional then "Vote for a player (mode <n>), or decline" else "Vote for a player (mode <n>); you cannot abstain")
      | some nominee =>
        .ok (g.stepSecretCouncilVotePlayer ctrl rem
          (votes.push (p, nominee)) cause).finishResolutionChoice
    | _ => .error (if isOptional then "Vote for a player (mode <n>), or decline" else "Vote for a player (mode <n>); you cannot abstain")
  | .seventhDoctorGuess ctrl cardId cause =>
    let guessedGreater? : Option Bool :=
      match answer with
      | .mode 0 | .accept => some true
      | .mode 1 | .decline => some false
      | .name s =>
        let sl := s.trimAscii.copy.toLower
        if sl == "greater" || sl == "yes" then some true
        else if sl == "not greater" || sl == "no" then some false
        else none
      | _ => none
    match guessedGreater? with
    | none => .error "Guess whether the chosen card's mana value is greater (mode 0 / accept) or not greater (mode 1 / decline)"
    | some guessedGreater =>
      let guessWord := if guessedGreater then "greater" else "not greater"
      let g := g.logMsg s!"{g.playerName p} guesses {guessWord}"
      let artCount := (g.battlefield.filter fun o => g.controlledBy o ctrl && g.isArtifact o).size
      let doInvestigate (g0 : Game) : Except String Game :=
        let (g1, _) := g0.createToken ctrl clueToken (cause := some cause)
        let g1 := (g1.record (GameEvent.investigated g1.turnNumber ctrl (cause := cause)))
          |>.logMsg s!"{g1.playerName ctrl} investigates"
        let g2 := (g1.deliverStepOutcomeToInterp? { createdCount := 1, succeeded := true }).getD g1
        .ok g2.finishResolutionChoice
      match g.findObject? cardId with
      | none => doInvestigate g
      | some card =>
        let mv := g.objectManaValue card
        let isGreater := mv > artCount
        let guessedWrong := guessedGreater != isGreater
        if !guessedWrong then
          -- Gatherer ruling 10/13/2023 (13467): do not reveal whether the defending player
          -- guessed right or wrong unless casting the card.
          doInvestigate g
        else
          let rawFace := g.playBaseCard card
          let canOfferCast : Bool :=
            card.zone == .hand ctrl && isCastableObject card && !g.isLand card &&
              !g.cantCastSpellsThisTurn ctrl && !g.castSpellsOnlyAsSorcery ctrl &&
              !g.cantCastCardFromZone ctrl card && !g.splitSecondOnStack &&
              !g.opponentsCantCastOnActiveTurn ctrl &&
              !g.spellNameForbidden rawFace.name &&
              (g.spellCastRuleForbiddenError? ctrl card rawFace).isNone &&
              (g.castRestrictionError? ctrl card.id rawFace).isNone
          if !canOfferCast then
            doInvestigate g
          else
            -- Gatherer ruling 10/13/2023 (13467): keep the cast offer private (empty public
            -- log message) so declining to cast reveals neither the card nor the guess result.
            .ok (g.beginResolutionChoice ctrl
              (.castDuringResolution {
                eligible := #[card.id]
                withoutPaying := true
                acceptSingle := true
                defaultTryCast := true
                agentTryCast := true
                cleanup := .investigateOnDecline ctrl cause
                prompt := "may cast the chosen card without paying its mana cost (accept/cast), or decline to investigate"
              })
              "")
  | .toymakerChooseNumber sourceId? avail opps cause =>
    let picked? : Option Nat :=
      match answer with
      | .mode idx => avail[idx]?
      | .name s =>
        match s.trimAscii.toString.toNat? with
        | some n => if avail.contains n then some n else none
        | none => none
      | _ => none
    match picked? with
    | none =>
      let opts := String.intercalate ", " (avail.toList.map toString)
      .error s!"Secretly choose an unused number from [{opts}] (mode <idx> or name <n>)"
    | some chosenNum =>
      let g :=
        match sourceId? with
        | some sid =>
          if (g.findObject? sid).isSome then g.changeObject sid (.addChosenName (toString chosenNum))
          else g
        | none => g
      let g := g.logMsg s!"{g.playerName p} secretly chooses a number for The Toymaker's Trap"
      let liveOpps := opps.filter g.stillInGame
      match liveOpps.toList with
      | [] =>
        let g2 := (g.deliverStepOutcomeToInterp? { chosenNumber := Int.ofNat chosenNum, succeeded := true }).getD g
        .ok g2.finishResolutionChoice
      | [opp] =>
        .ok (g.beginResolutionChoice opp
          (.chooseOption (.toymakerOppGuess p sourceId? chosenNum cause))
          s!"{g.playerName opp} guesses which number (1–5) {g.playerName p} chose for The Toymaker's Trap")
      | _ =>
        .ok (g.beginResolutionChoice p
          (.chooseOption (.toymakerChooseOpponent p sourceId? chosenNum liveOpps cause))
          s!"{g.playerName p} chooses an opponent to guess for The Toymaker's Trap")
  | .toymakerChooseOpponent ctrl sourceId? chosenNum opps cause =>
    let chosenOpp? : Option PlayerId :=
      match answer with
      | .mode idx => opps[idx]?
      | .name s => opps.find? (fun o => (g.playerName o).toLower == s.trimAscii.copy.toLower)
      | _ => none
    match chosenOpp? with
    | none => .error "Choose an opponent to guess for The Toymaker's Trap (mode <n>)"
    | some opp =>
      if !g.stillInGame opp then .error "That opponent is no longer in the game"
      else
        let g := g.logMsg s!"{g.playerName ctrl} chooses {g.playerName opp}"
        .ok (g.beginResolutionChoice opp
          (.chooseOption (.toymakerOppGuess ctrl sourceId? chosenNum cause))
          s!"{g.playerName opp} guesses which number (1–5) {g.playerName ctrl} chose for The Toymaker's Trap")
  | .toymakerOppGuess ctrl sourceId? chosenNum cause =>
    let guessed? : Option Nat :=
      match answer with
      | .mode idx => if idx < 5 then some (idx + 1) else none
      | .name s =>
        match s.trimAscii.toString.toNat? with
        | some n => if 1 ≤ n && n ≤ 5 then some n else none
        | none => none
      | _ => none
    match guessed? with
    | none => .error "Guess a number from 1 to 5 (mode 0..4 or name 1..5)"
    | some guessedNum =>
      let g := g.logMsg s!"{g.playerName p} guesses {guessedNum}; {g.playerName ctrl} reveals {chosenNum}"
      if guessedNum == chosenNum then
        let g := g.logMsg s!"{g.playerName p} guessed right!"
        let g1 :=
          match sourceId?.bind g.findObject? with
          | some src =>
            if src.isOnBattlefield && !g.cantSacrificeObject ctrl src then
              (g.move src.id (.graveyard src.owner) none (verb := some .sacrifice)
                (actor := some ctrl) (cause := some cause)).1
            else g
          | none => g
        let g2 := (g1.deliverStepOutcomeToInterp? { chosenNumber := Int.ofNat chosenNum, players := #[p], succeeded := true }).getD g1
        .ok g2.finishResolutionChoice
      else
        let g1 :=
          if !g.lifeCantChange p then
            (g.record (GameEvent.life g.turnNumber p guessedNum (gained := false)
              (cause := cause))).logMsg
              s!"{g.playerName p} guessed wrong and loses {guessedNum} life"
          else
            g.logMsg s!"{g.playerName p} guessed wrong"
        let g2 := if g1.stillInGame ctrl then g1.draw ctrl 1 (cause := some cause) else g1
        let g3 := (g2.deliverStepOutcomeToInterp? { chosenNumber := Int.ofNat chosenNum, players := #[p], succeeded := true }).getD g2
        .ok g3.finishResolutionChoice
  | .chooseNamedAnchor options rem cause =>
    let picked? : Option String :=
      match answer with
      | .mode idx => options[idx]?
      | .name s =>
        let sl := s.trimAscii.copy.toLower
        options.find? fun opt => opt.toLower == sl
      | _ => none
    match picked? with
    | none =>
      let labels := options.toList.mapIdx fun idx nm => s!"{nm} (mode {idx})"
      .error s!"Choose {String.intercalate " or " labels}"
    | some nm =>
      let g1 := (g.change (.player p (.lastChosenAnchor (some nm)))).logMsg
        s!"{g.playerName p} chooses {nm}"
      let (g2, out?) := g1.stepChooseNamedAnchor options rem cause
      let g3 := match out? with
        | some ov => (g2.deliverStepOutcomeToInterp? ov).getD g2
        | none => g2
      .ok g3.finishResolutionChoice
  | .susanPlaneswalkOrder top0 top1 cause fromPlanarDie appliedSources =>
    let nm0 := ((g.findObject? top0).map (fun o => (g.baseCard o).name)).getD ""
    let nm1 := ((g.findObject? top1).map (fun o => (g.baseCard o).name)).getD ""
    let keepFirst? : Option Bool :=
      match answer with
      | .mode 0 | .accept => some true
      | .mode 1 | .decline => some false
      | .name s =>
        let sl := s.trimAscii.copy.toLower
        if !nm0.isEmpty && sl == nm0.toLower then some true
        else if !nm1.isEmpty && sl == nm1.toLower then some false
        else none
      | _ => none
    match keepFirst? with
    | none =>
      .error "Choose which of the top two planar cards to put on top (mode 0 or mode 1)"
    | some keepFirst =>
      let bottomId := if keepFirst then top1 else top0
      let g1 :=
        if (g.findObject? bottomId).isSome then
          g.change (.object bottomId (.faceDown true))
        else g
      let g1 := (g1.change (.pending .none)).logMsg
        s!"{g1.playerName p} puts one card on the bottom of their planar deck and the other on top"
      let (g2, toId?) := g1.planeswalk p (cause := some cause) (fromPlanarDie := fromPlanarDie)
        (appliedLookTopTwo := appliedSources)
      if g2.pending != .none then
        .ok g2
      else
        let g3 := (g2.deliverStepOutcomeToInterp? {
          objects := match toId? with | some id => #[id] | none => #[]
          succeeded := toId?.isSome
        }).getD g2
        .ok g3.finishResolutionChoice
  | .ignorePlanarDieRoll rolls remIgnores cause =>
    let idx? : Option Nat :=
      match answer with
      | .mode idx => if idx < rolls.size then some idx else none
      | .accept => if rolls.size > 0 then some 0 else none
      | _ => none
    match idx? with
    | none => .error s!"Choose a planar die roll index to ignore (mode 0..{rolls.size - 1})"
    | some idx =>
      let ignoredVal := rolls[idx]?.getD 0
      let ignoredNm := if ignoredVal == 1 then "planeswalk" else if ignoredVal == 2 then "chaos" else "blank"
      let rolls' := rolls.eraseIdxIfInBounds idx
      let g1 := (g.change (.pending .none)).logMsg s!"{g.playerName p} ignores a planar die roll ({ignoredNm})"
      if remIgnores > 1 && rolls'.size > 1 then
        .ok (g1.beginResolutionChoice p
          (.chooseOption (.ignorePlanarDieRoll rolls' (remIgnores - 1) cause))
          s!"{g1.playerName p} chooses another planar die roll to ignore")
      else
        let g2 := rolls'.foldl (fun acc r => acc.rollPlanarDie p r (cause := some cause)) g1
        if g2.pending != .none then .ok g2
        else
          let g3 := (g2.deliverStepOutcomeToInterp? { succeeded := true }).getD g2
          .ok g3.finishResolutionChoice
  | .thePitTokenChoice ctrl tokA tokB curP remPs chosen cause =>
    let choseA? : Option Bool :=
      match answer with
      | .mode 0 | .accept => some true
      | .mode 1 | .decline => some false
      | _ => none
    match choseA? with
    | none => .error "Choose option 0 or option 1 for The Pit"
    | some choseA =>
      let chosen' := chosen.push (curP, choseA)
      match remPs[0]? with
      | some nextP =>
        let rest := remPs.extract 1 remPs.size
        .ok (g.beginResolutionChoice nextP
          (.chooseOption (.thePitTokenChoice ctrl tokA tokB nextP rest chosen' cause))
          s!"{g.playerName nextP} chooses which token to create")
      | none =>
        let g1 := g.change (.pending .none)
        let cardA? := g1.resolveTokenPrinted? tokA (controller := ctrl)
        let cardB? := g1.resolveTokenPrinted? tokB (controller := ctrl)
        let g2 := g1.withBatch (some cause) fun gB =>
          chosen'.foldl (fun acc (pl, isA) =>
            if !acc.stillInGame pl then acc
            else
              match if isA then cardA? else cardB? with
              | some tc => (acc.createToken pl tc (cause := some cause)).1
              | none => acc) gB
        let g3 := (g2.deliverStepOutcomeToInterp? { succeeded := true }).getD g2
        .ok g3.finishResolutionChoice
  | .secretBinaryChoiceDamage ctrl srcId? optA optB dmgAllA dmgAllB dmgMixedA rem choices cause =>
    let choseA? : Option Bool :=
      match answer with
      | .mode 0 | .accept => some true
      | .mode 1 | .decline => some false
      | _ => none
    match choseA? with
    | none => .error s!"Choose {optA} (mode 0 / accept) or {optB} (mode 1 / decline)"
    | some choseA =>
      .ok (g.stepSecretBinaryChoiceDamage ctrl srcId? optA optB dmgAllA dmgAllB dmgMixedA rem
        (choices.push (p, choseA)) cause).finishResolutionChoice
  | .extraSurveil player baseN remainingBonuses chosenExtra =>
    let take? : Option Bool :=
      match answer with
      | .mode 1 | .accept => some true
      | .mode 0 | .decline => some false
      | _ => none
    match take? with
    | none => .error "Choose whether to look at additional cards while surveilling (accept/mode 1 or decline/mode 0)"
    | some take =>
      let b0 := remainingBonuses[0]?.getD 0
      let extra' := if take then chosenExtra + b0 else chosenExtra
      let rest := remainingBonuses.extract 1 remainingBonuses.size
      let libSz := ((g.findPlayer? player).map (·.library.size)).getD 0
      if rest.isEmpty || libSz <= baseN + extra' then
        let g1 := g.finishResolutionChoice
        .ok (g1.beginSurveilCore player (baseN + extra'))
      else
        let nextB := rest[0]?.getD 0
        .ok (g.beginResolutionChoice player
          (.chooseOption (.extraSurveil player baseN rest extra'))
          s!"{g.playerName player} may look at an additional {nextB} card(s) while surveilling {baseN + extra'}")

end Game
end Mtg.Engine
