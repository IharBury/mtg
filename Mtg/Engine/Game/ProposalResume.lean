import Mtg.Engine.Game.Casting.Completion
import Mtg.Engine.Game.Interpreter
import Mtg.Engine.Game.ManaAbilities.Defs
import Mtg.Engine.Game.Mulligans
import Mtg.Engine.Game.ProposalReversal.Replay
import Mtg.Engine.Game.SacrificeDiscard

/-!
# Proposal Resumption, Reversal, and Mid-Choice Continuation Helpers

CR 601.2 / 602.2 / 734.1 proposal cost continuation (`continueCostPicks`,
`finishProposedSpellCosts`, `beginActivationPayment`,
`castAsPartOfResolution`), proposal reversal (`reverseProposedSpell?`,
`reverseProposedSpell`, `proposalCostPromptStillPayable`), and post-prompt
continuation helpers (`finishLibraryLook`, `surveilMoveLoop`,
`finishProliferateLoop`, `finishChooseDiscardCard`, `afterTriggerTargetsChosen`,
`finishAfterRandom`).
-/

namespace Mtg.Engine

/-- Format the non-free equip option of `OptionChoiceKind.equipFreeAlt`, combining the
adjusted mana cost `normalCost` (incorporating any cost increases or reductions such as
*Skyseer's Chariot* or *Éowyn, Lady of Rohan*) with any nonmana items from `printedCost`. -/
def OptionChoiceKind.formatEquipCost (normalCost : ManaCost) (printedCost : CostSpec) : String :=
  let nonManaItems := printedCost.items.filter fun | .mana _ => false | _ => true
  if nonManaItems.isEmpty then
    let displayMana := if normalCost.symbols.isEmpty then ManaCost.zero else normalCost
    s!"{displayMana}"
  else
    let items :=
      if normalCost.includesManaPayment || normalCost.containsX then
        #[CostItem.mana normalCost] ++ nonManaItems
      else nonManaItems
    ({ items } : CostSpec).toNotation

namespace Game

/-- Exile each remaining graveyard card in `remainingIds` to pay Baron Helmut
Zemo's boast cost inside the caller's batch via `WorkStep.moveBatch`. -/
def exileZemoBoastCards (g : Game) (p : PlayerId) (abilityId : ObjectId)
    (remainingIds : Array ObjectId) : Game :=
  g.runMoveBatch remainingIds (.exileFromGraveyard p)
    (some (EventCause.costPayment .exile p (some abilityId)))

/-- Fueled total loop for CR 103.3 opening library shuffles. -/
def continueOpeningShufflesFuelWith (g : Game) (drain : TrampolineDrain) (next : Nat) :
    Nat → Game
  | 0 => g
  | fuel + 1 =>
    if next >= g.players.size then
      g.beginPregameCommanderColorsWith drain
    else
      let p : PlayerId := ⟨next⟩
      if !g.stillInGame p then
        continueOpeningShufflesFuelWith g drain (next + 1) fuel
      else
        let g := (g.change (.pregameRandom (.openingShuffles (next + 1)))).shuffleLibrary p
        match g.pendingRandom? with
        | some _ => g
        | none =>
          let g := g.change (.pregameRandom .none)
          continueOpeningShufflesFuelWith g drain (next + 1) fuel

/-- CR 103.3: shuffle remaining libraries, then draw opening hands. -/
def continueOpeningShufflesWith (g : Game) (drain : TrampolineDrain) (next : Nat) : Game :=
  continueOpeningShufflesFuelWith g drain next (g.players.size - next + 1)

def popEmptyContinuationFramesAux (g : Game) : Nat → Game
  | 0 => g
  | fuel + 1 =>
    if g.pending == .none && g.afterRandom == .none &&
        !g.tasks.any (fun | .work _ | .interp _ | .sbaFixpoint _ => true | _ => false) then
      match g.continuations.back? with
      | some f =>
        if f == {} then
          popEmptyContinuationFramesAux (g.change .popContinuationFrame) fuel
        else
          g
      | none => g
    else
      g

/-- Pop any trailing empty `ContinuationFrame` (`f == {}`, such as one pushed by
`promptChooseReplacement` or left after an aborted proposal) when no pending
decision or blocking resolution task is active (CR 800.4a / 800.4i). -/
def popEmptyContinuationFrames (g : Game) : Game :=
  popEmptyContinuationFramesAux g g.continuations.size

def popEmptyTopContinuationFramesAux (interpCount : Nat) (g : Game) : Nat → Game
  | 0 => g
  | fuel + 1 =>
    if g.continuations.back? == some {} && g.continuations.size > interpCount then
      popEmptyTopContinuationFramesAux interpCount (g.change .popContinuationFrame) fuel
    else
      g

/-- Pop any trailing empty `ContinuationFrame {}` on top of `g.continuations`
right before resuming a task frame (CR 616.1 / 800.4a). -/
def popEmptyTopContinuationFrames (g : Game) : Game :=
  let interpCount := (g.tasks.filter (fun | .interp _ => true | _ => false)).size
  popEmptyTopContinuationFramesAux interpCount g g.continuations.size

/-- Whether a proposal-cost `Pending` prompt for `caster` still belongs to an
active `g.proposedSpell` of `caster` and still has enough live candidates to be
payable (CR 601.2f–h / 602.2b / 734.1 / 800.4a). -/
def proposalCostPromptStillPayable (g : Game) (caster : PlayerId) (p : Pending) : Bool :=
  !g.over && g.stillInGame caster &&
    match g.proposedSpell with
    | none => false
    | some prop =>
      prop.caster == caster &&
        (g.findObject? prop.spellId).any (fun o =>
          if prop.kind.isSpecialAction then o.isOnBattlefield else o.zone == .stack) &&
        (prop.kind == .activatedAbility || g.sourceStillPayable prop) &&
        match p with
        | .resolutionChoice q (.payProposalCost sid kind) =>
          let sacSrc :=
            prop.sacrificeSource ||
              prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
          let discSrc :=
            prop.discardSource ||
              prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
          let exileGySrc := prop.activation.any (fun a => a.cost.exileSourceFromGraveyard)
          let untapSrc := prop.untapSource && !prop.untapSourcePaid
          match kind with
          | .costPicks picks _ =>
            let allPicks := costPicksWithSacrificeOther picks prop.needsSacrificeOther
            q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
              (allPicks.isEmpty ||
                g.costPicksPayable caster (some sid) allPicks
                  (tapSource := prop.tapSource)
                  (sacrificeOrExileSource := sacSrc)
                  (discardOrExileHandSource := discSrc)
                  (exileGraveyardSource := exileGySrc)
                  (untapSource := untapSrc))
          | .counterKinds picks _ tid kinds remIds chosen =>
            let allPicks := costPicksWithSacrificeOther picks prop.needsSacrificeOther
            let allIds := (chosen.map Prod.fst).push tid ++ remIds
            let pickOk : Bool :=
              match picks[0]? with
              | some pick =>
                match pick with
                | .custom (.removeCounters _ none _ _ allowedKinds) =>
                  !kinds.isEmpty &&
                    allIds.size == pick.count &&
                    allIds.all (fun id =>
                      (g.findObject? id).any (fun o =>
                        g.costPickAllows caster (some sid) pick o
                          (tapSource := prop.tapSource)
                          (sacrificeOrExileSource := sacSrc)
                          (discardOrExileHandSource := discSrc)
                          (exileGraveyardSource := exileGySrc)
                          (untapSource := untapSrc))) &&
                    allIds.toList.eraseDups.all (fun id =>
                      let needed := (allIds.filter (· == id)).size
                      (g.findObject? id).any (fun o =>
                        o.status.toCounterBag.foldl (fun acc (k, n) =>
                          if allowedKinds.isEmpty || allowedKinds.contains k then acc + n else acc) 0 >= needed)) &&
                    chosen.all (fun (id, k) =>
                      (allowedKinds.isEmpty || allowedKinds.contains k) &&
                      let usedK := (chosen.filter (fun (id', k') => id' == id && k' == k)).size
                      (g.findObject? id).any (fun o => o.status.counterCount k >= usedK)) &&
                    kinds.any (fun k =>
                      (allowedKinds.isEmpty || allowedKinds.contains k) &&
                      let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
                      (g.findObject? tid).any (fun o => o.status.counterCount k > usedK))
                | _ => false
              | none => false
            q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
              pickOk &&
              (allPicks.isEmpty ||
                g.costPicksPayable caster (some sid) allPicks
                  (tapSource := prop.tapSource)
                  (sacrificeOrExileSource := sacSrc)
                  (discardOrExileHandSource := discSrc)
                  (exileGraveyardSource := exileGySrc)
                  (untapSource := untapSrc))
          | .crew _ n =>
            let allPicks :=
              costPicksWithSacrificeOther ((prop.activation.map costPicksOf).getD #[])
                prop.needsSacrificeOther
            let exclSelf :=
              (prop.activation.map (fun a => crewExcludesSelf a.cost)).getD true
            q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
              (g.firstPayableCrewSelection? caster sid n allPicks
                (tapSource := prop.tapSource)
                (sacrificeOrExileSource := sacSrc)
                (discardOrExileHandSource := discSrc)
                (excludeSelf := exclSelf)
                (untapSource := untapSrc)).isSome
          | .zemoBoastExile _ =>
            q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
              let col :=
                match g.findObject? sid <|> some prop.original with
                | some src => TextChange.applyColor (g.evalLayer3 src) .black
                | none => .black
              let allCands := (((g.findPlayer? caster).map (·.graveyard)).getD #[]).filter (fun id =>
                (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))
              g.canPayZemoBoast caster allCands col
          | .teamworkCreatures need =>
            q == caster && g.canPayLife caster prop.payLife &&
              ((g.creaturesControlledBy caster).filter (fun c =>
                !c.status.tapped && g.power c > 0)).foldl
                (fun acc c => acc + g.power c) 0 ≥ (need : Int)
          | .sacrificeArtifactOrCreature =>
            let loyaltyOk :=
              if prop.kind != .activatedAbility then true
              else
                let x := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
                match prop.activation.bind (·.cost.netLoyaltyDelta x) with
                | none => true
                | some k =>
                  prop.loyaltyPaid ||
                    g.sourceCounterCostPaidFor sid (some prop.spellId) .loyalty
                      (some .loyalty) ((g.targetProposalCheckpoint?.map (·.eventsSize)).getD 0) ||
                    (g.findObject? sid).any (fun src =>
                      src.isOnBattlefield && g.controlledBy src caster &&
                        !g.loyaltyActivationLimitReached caster src &&
                        (k ≥ 0 || (src.status.loyaltyCounters : Int) ≥ -k))
            q == caster && loyaltyOk && !(g.sacrificeCreatureOrArtifactChoices caster sid).isEmpty
          | .discardCard filter? =>
            q == caster && !(g.discardableHandIdsMatching caster filter?).isEmpty
          | .beholdQuality quality _ =>
            q == caster && !(g.beholdQualityCandidates caster quality).isEmpty
          | .delve _ | .waterbend _ | .harmonizeTap =>
            q == caster
          | .havePlayerGainLife _ opponents =>
            q == caster && opponents.any (fun opp => g.stillInGame opp && !g.playerCantGainLife opp)
        | _ => false

/-- Resolve a `ReplacementId` for heuristic/idle agents, filling in open-ended
`*Prompt` replacement kinds with a legal creature type or nonland card name. -/
def defaultReplacementId (g : Game) (p : PlayerId) (choices : Array ReplacementId)
    (payLifeIfSafe : Bool := false) : Option ReplacementId :=
  let base? :=
    (if payLifeIfSafe then
      choices.find? (fun c =>
        match c.kind with
        | .entersUntappedPayLife n => (g.findPlayer? p).any (fun pl => pl.life > (n : Int))
        | _ => false)
     else none)
    |>.orElse (fun _ =>
      choices.find? (fun c =>
        match c.kind with
        | .entersTappedDeclinePayLife | .entersTappedDeclineBehold
        | .declineEntersAsCopy | .declineDredgeDraw | .declineMayEnterTappedGetCounters | .devourDone _
        | .unleashDecline _ | .amplifyDone _ | .declineAsEntersBounceForCounters => true
        | .entersRemovingAllCounters ids => ids.isEmpty
        | .entersExilingCardsForCounters ids => ids.isEmpty
        | .entersDiscardingForKeywordCounters ids => ids.isEmpty
        | _ => false))
    |>.orElse (fun _ => choices[0]?)
  base?.bind fun c =>
    match c.kind with
    | .asEntersChooseCreatureTypePrompt =>
      let yours :=
        (g.permanentsOf p).foldl (fun acc o =>
          (g.subtypes o).foldl (fun acc s =>
            if s.isCreatureType && !acc.contains s then acc.push s else acc) acc) #[]
      some { c with kind := .asEntersChooseCreatureType (yours[0]?.getD .human) }
    | .asEntersChoosePlaneswalkerTypePrompt =>
      let yours :=
        (g.permanentsOf p).foldl (fun acc o =>
          (g.subtypes o).foldl (fun acc s =>
            if s.isPlaneswalkerType && !acc.contains s then acc.push s else acc) acc) #[]
      some { c with kind := .asEntersChoosePlaneswalkerType (yours[0]?.getD (CardSubtype.ofName "Chandra")) }
    | .asEntersChooseCardNamePrompt =>
      let opp := g.objects.find? (fun o => o.owner != p && !g.isLand o && g.isNonlandCardName o.name)
      let any := g.knownCardFaces.find? (fun card => !card.isLand)
      let nm := (opp.map (·.name)).getD ((any.map (·.name)).getD "Grizzly Bears")
      some { c with kind := .asEntersChooseCardName nm }
    | .asEntersChooseAnyCardNamePrompt =>
      let opp :=
        (g.objects.find? (fun o => o.owner != p && !o.printed.isToken && g.isCardName o.name)).orElse
          (fun _ => g.objects.find? (fun o => o.owner != p && g.isCardName o.name))
      let any := g.knownCardFaces.find? (fun card => g.isCardName card.name)
      ((opp.map (·.name)).orElse (fun _ => any.map (·.name))).map fun nm =>
        { c with kind := .asEntersChooseCardName nm }
    | .asEntersPayLifePrompt =>
      some { c with kind := .asEntersPayLife 0 }
    | _ => some c

/-- Continue a discard chain. -/
def continueAfterDiscard (g : Game) (players : Array PlayerId)
    (samePlayer : Bool := false) (count : Nat := 1) : Game :=
  g.beginDiscardCards players (count := count) (samePlayer := samePlayer) (resuming := true)

/-- Drain queued tasks on the trampoline once a spell or ability finishes going
onto the stack without opening a new `Pending`. -/
def resumeAfterBecomeCastWith (g : Game) (drain : TrampolineDrain) : Game :=
  if g.pending == .none && g.afterRandom == .none && !g.over then
    drain g g.activeStopDepth
  else g

/-- Finalize a proposed spell or face-up action after optional/alternative non-mana
pick costs have been paid (CR 601.2h). -/
def finalizeSpellProposalCoreWith (g : Game) (drain : TrampolineDrain)
    (prop : ProposedSpell) (grantPriority : Bool) (drainResCast : Bool := true) :
    Except String Game := do
  if prop.kind == .spell &&
      !(g.stillInGame prop.caster && (g.findObject? prop.spellId).any (fun sp =>
        sp.zone == .stack && prop.maxCastManaValue?.all (fun mx => g.objectManaValue sp ≤ mx))) then
    return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
  if prop.needsSacrificeOther then
    let excludeId := prop.sourceId.getD prop.spellId
    if (g.sacrificeCreatureOrArtifactChoices prop.caster excludeId).isEmpty then
      return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
    let g := g.changes #[.pending (.resolutionChoice prop.caster (.payProposalCost excludeId .sacrificeArtifactOrCreature)), .consecutivePasses 0]
    return g.logMsg s!"{g.playerName prop.caster} must sacrifice an artifact or creature"
  else if prop.needsDiscardCard then
    if (g.discardableHandIdsMatching prop.caster prop.discardCardPred?).isEmpty then
      return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
    let g := g.changes #[.pending (.resolutionChoice prop.caster (.payProposalCost prop.spellId (.discardCard prop.discardCardPred?))), .consecutivePasses 0]
    let what :=
      match prop.discardCardPred? with
      | some (.hasType .land) => "a land card"
      | _ => "a card"
    return g.logMsg s!"{g.playerName prop.caster} must discard {what}"
  else if prop.needsJumpStartDiscard then
    if (g.discardableHandIds prop.caster).isEmpty then
      return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
    let g := g.changes #[.pending (.resolutionChoice prop.caster (.payProposalCost prop.spellId (.discardCard none))), .consecutivePasses 0]
    return g.logMsg s!"{g.playerName prop.caster} must discard a card (jump-start)"
  else if prop.kind == .turnFaceUp then
    if !(g.stillInGame prop.caster &&
        (g.findObject? prop.spellId).any (fun o =>
          o.isOnBattlefield && o.status.faceDown && g.controlledBy o prop.caster)) then
      return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
    let g := g.changes #[.pending .none, .consecutivePasses 0]
    return g.completeTurnFaceUpWith drain prop.caster prop.spellId
  else if let .unlockDoor rightDoor := prop.kind then
    if !(g.stillInGame prop.caster &&
        (g.findObject? prop.spellId).any (fun o =>
          o.isOnBattlefield && !o.status.faceDown && g.controlledBy o prop.caster &&
            (g.copiableValues o).isRoomCard &&
            !(if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked))) then
      return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
    let g := g.changes #[.pending .none, .consecutivePasses 0]
    return g.completeUnlockDoorWith drain prop.caster prop.spellId rightDoor
  else
    if !(g.stillInGame prop.caster && (g.findObject? prop.spellId).any (fun sp =>
        sp.zone == .stack && prop.maxCastManaValue?.all (fun mx => g.objectManaValue sp ≤ mx))) then
      return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
    let isResCast := prop.resolutionCast
    let pausedPreCast := match g.pending with | .chooseReplacement .. => true | _ => false
    let g :=
      if isResCast && !drainResCast then
        if pausedPreCast then g else g.change (.pending .none)
      else
        g.changes #[.pending .none, .consecutivePasses 0]
    let some spellObj := g.findObject? prop.spellId
      | return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
    let g := g.becomeCastWith drain prop.caster spellObj (grantPriority := grantPriority)
    if g.pending != .none || g.afterRandom != .none || g.over then
      return g
    else if isResCast then
      return if drainResCast then drain (g.ensureControlOwner g.activePlayer) 0 else g
    else
      return g.resumeAfterBecomeCastWith drain

/-- CR 601.2h phase 2: execute costs that move objects from the library to a public zone
(mill) only after every non-library cost (mana, life, opponent life gain, behold, poison
counters, discard-hand, and object picks) has been paid, with an upfront summed library-size
guard immediately before milling (CR 118.3 / 701.17b / 734.1), pause-safe across replacements. -/
partial def finishEntwineLibraryMovesWith (g : Game) (drain : TrampolineDrain)
    (prop : ProposedSpell) (grantPriority : Bool) (drainResCast : Bool := true) :
    Except String Game := do
  if let .chooseReplacement .. := g.pending then
    return (g.change (.consecutivePasses 0)).chainWork
      (.finishProposedSpellCosts .libraryMoves grantPriority)
  let chosenX := (g.chosenXOf? prop.spellId).getD 0
  let env : EvalEnv := { controller := prop.caster, sourceId := some prop.spellId, chosenX }
  let sumMill (cs? : Option CostSpec) : Nat :=
    match cs? with
    | none => 0
    | some cs =>
      cs.items.foldl (fun acc item =>
        match item with
        | .mill e => acc + (EvalExpr.evalValue g env e).toNat
        | _ => acc) 0
  let totalMill :=
    sumMill prop.altCostSpec? + sumMill prop.entwinePendingCostSpec? +
      sumMill prop.escalatePendingCostSpec? + sumMill prop.buybackPendingCostSpec?
  if totalMill > 0 && ((g.findPlayer? prop.caster).map (·.library.size)).getD 0 < totalMill then
    return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
  if let some altCs := prop.altCostSpec? then
    if let some amtExpr := altCs.items.findSome? (fun | .mill amt => some amt | _ => none) then
      let amt := (EvalExpr.evalValue g env amtExpr).toNat
      let strippedAlt : CostSpec :=
        altCs.eraseFirstItem fun | .mill _ => true | _ => false
      let g := g.changeProposal (.altCostSpec (some strippedAlt))
      let g :=
        if amt > 0 then
          g.withProposalAction .costAction fun g0 =>
            g0.mill prop.caster amt (cause := some (.costPayment .mill prop.caster (some prop.spellId)))
        else g
      let nextProp := g.proposedSpell.getD { prop with altCostSpec? := some strippedAlt }
      if let .chooseReplacement .. := g.pending then
        return g.chainWork (.finishProposedSpellCosts .libraryMoves grantPriority)
      else
        return (← g.finishEntwineLibraryMovesWith drain nextProp grantPriority (drainResCast := drainResCast))
  if let some entCs := prop.entwinePendingCostSpec? then
    if let some amtExpr := entCs.items.findSome? (fun | .mill amt => some amt | _ => none) then
      let amt := (EvalExpr.evalValue g env amtExpr).toNat
      let strippedEnt : CostSpec :=
        entCs.eraseFirstItem fun | .mill _ => true | _ => false
      let g := g.changeProposal (.entwinePendingCostSpec (some strippedEnt))
      let g :=
        if amt > 0 then
          g.withProposalAction .costAction fun g0 =>
            g0.mill prop.caster amt (cause := some (.costPayment .mill prop.caster (some prop.spellId)))
        else g
      let nextProp := g.proposedSpell.getD { prop with entwinePendingCostSpec? := some strippedEnt }
      if let .chooseReplacement .. := g.pending then
        return g.chainWork (.finishProposedSpellCosts .libraryMoves grantPriority)
      else
        return (← g.finishEntwineLibraryMovesWith drain nextProp grantPriority (drainResCast := drainResCast))
  if let some escCs := prop.escalatePendingCostSpec? then
    if let some amtExpr := escCs.items.findSome? (fun | .mill amt => some amt | _ => none) then
      let amt := (EvalExpr.evalValue g env amtExpr).toNat
      let strippedEsc : CostSpec :=
        escCs.eraseFirstItem fun | .mill _ => true | _ => false
      let g := g.changeProposal (.escalatePendingCostSpec (some strippedEsc))
      let g :=
        if amt > 0 then
          g.withProposalAction .costAction fun g0 =>
            g0.mill prop.caster amt (cause := some (.costPayment .mill prop.caster (some prop.spellId)))
        else g
      let nextProp := g.proposedSpell.getD { prop with escalatePendingCostSpec? := some strippedEsc }
      if let .chooseReplacement .. := g.pending then
        return g.chainWork (.finishProposedSpellCosts .libraryMoves grantPriority)
      else
        return (← g.finishEntwineLibraryMovesWith drain nextProp grantPriority (drainResCast := drainResCast))
  if let some bbCs := prop.buybackPendingCostSpec? then
    if let some amtExpr := bbCs.items.findSome? (fun | .mill amt => some amt | _ => none) then
      let amt := (EvalExpr.evalValue g env amtExpr).toNat
      let strippedBb : CostSpec :=
        bbCs.eraseFirstItem fun | .mill _ => true | _ => false
      let g := g.changeProposal (.buybackPendingCostSpec (some strippedBb))
      let g :=
        if amt > 0 then
          g.withProposalAction .costAction fun g0 =>
            g0.mill prop.caster amt (cause := some (.costPayment .mill prop.caster (some prop.spellId)))
        else g
      let nextProp := g.proposedSpell.getD { prop with buybackPendingCostSpec? := some strippedBb }
      if let .chooseReplacement .. := g.pending then
        return g.chainWork (.finishProposedSpellCosts .libraryMoves grantPriority)
      else
        return (← g.finishEntwineLibraryMovesWith drain nextProp grantPriority (drainResCast := drainResCast))
  let g :=
    if prop.altCostSpec?.isSome then g.changeProposal (.altCostSpec none) else g
  let g :=
    if prop.entwinePendingCostSpec?.isSome then g.changeProposal (.entwinePendingCostSpec none) else g
  let g :=
    if prop.escalatePendingCostSpec?.isSome then g.changeProposal (.escalatePendingCostSpec none) else g
  let g :=
    if prop.buybackPendingCostSpec?.isSome then g.changeProposal (.buybackPendingCostSpec none) else g
  let curProp := g.proposedSpell.getD
    { prop with
      altCostSpec? := none
      entwinePendingCostSpec? := none
      escalatePendingCostSpec? := none
      buybackPendingCostSpec? := none }
  g.finalizeSpellProposalCoreWith drain curProp grantPriority (drainResCast := drainResCast)

/-- Ask `prop.caster` to choose what pays the first of `picks` (reversing under
CR 734.1 if unpayable), or finish the activation / face-up special action when
none remain. -/
partial def continueCostPicksWith (g : Game) (drain : TrampolineDrain) (prop : ProposedSpell) (picks : Array CostPick)
    (paid : Bool) : Except String Game := do
  match picks[0]? with
  | some pick =>
    let sid := prop.sourceId.getD prop.spellId
    let sacSrc :=
      prop.sacrificeSource ||
        prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      prop.discardSource ||
        prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let exileGySrc := prop.activation.any (fun a => a.cost.exileSourceFromGraveyard)
    let untapSrc := prop.untapSource && !prop.untapSourcePaid
    if let .chooseReplacement .. := g.pending then
      let nextPending := Pending.resolutionChoice prop.caster (.payProposalCost sid (.costPicks picks paid))
      return (g.change (.consecutivePasses 0)).chainWork
        (.restorePending nextPending
          (promptLog := some s!"{g.playerName prop.caster} chooses how to {pick.phrase}"))
    else if !(g.sourceStillPayable prop && g.canPayLife prop.caster prop.payLife) ||
        !g.costPicksPayable prop.caster (some sid)
          (costPicksWithSacrificeOther picks prop.needsSacrificeOther)
          (tapSource := prop.tapSource)
          (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc)
          (exileGraveyardSource := exileGySrc)
          (untapSource := untapSrc) then
      g.reverseProposedSpell?With drain (resumeContinuation := true)
    else
      match pick with
      | .custom (.removeCounters _ none .self _ allowedKinds) =>
        let selfIds := Array.replicate pick.count sid
        match g.resolveCostCounterKinds selfIds #[] allowedKinds with
        | .inl (tid, kinds, remIds, acc) =>
          let tName := ((g.findObject? tid).map g.name).getD "the permanent"
          let g := g.changes #[
            .pending (.resolutionChoice prop.caster (.payProposalCost sid (.counterKinds picks paid tid kinds remIds acc))),
            .consecutivePasses 0]
          return g.logMsg s!"{g.playerName prop.caster} chooses which counter to remove from {tName}"
        | .inr finalChosen =>
          let g ← g.payCostPickWith drain prop.caster (some prop.spellId) (some sid) pick
            (finalChosen.map Prod.fst)
            (tapSource := prop.tapSource) (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc)
            (exileGraveyardSource := exileGySrc)
            (counterKinds := finalChosen.map Prod.snd)
            (untapSource := untapSrc)
          if g.proposedSpell.isNone then
            return g
          let restPicks := picks.extract 1 picks.size
          if prop.kind != .spell && !g.propHasRemainingExtraCosts prop (remainingPicks := restPicks) then
            let fallbackName :=
              if prop.originalSnapshot.name.isEmpty then g.name prop.original
              else prop.originalSnapshot.name
            let srcName := ((g.findObject? sid).map g.name).getD fallbackName
            let g := if g.pending != .none then g.change (.pending .none) else g
            return (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivatedWith drain prop.caster
              srcName (some sid) prop.activation
              (abilityId := some prop.spellId)
              (sourceSnapshot := some prop.originalSnapshot)
              (sourceOriginal := some prop.original)
          else
            g.continueCostPicksWith drain prop restPicks true
      | .custom (.unattach _ _ .self) =>
        match prop.announcedUnattachId with
        | some eqId =>
          if (g.findObject? eqId).any (fun o =>
              o.isOnBattlefield && o.attachedTo == some sid && g.controlledBy o prop.caster) then
            let g ← g.payCostPickWith drain prop.caster (some prop.spellId) (some sid) pick #[eqId]
              (tapSource := prop.tapSource) (sacrificeOrExileSource := sacSrc)
              (discardOrExileHandSource := discSrc)
              (exileGraveyardSource := exileGySrc)
              (untapSource := untapSrc)
            if g.proposedSpell.isNone then
              return g
            let restPicks := picks.extract 1 picks.size
            if prop.kind != .spell && !g.propHasRemainingExtraCosts prop (remainingPicks := restPicks) then
              let fallbackName :=
                if prop.originalSnapshot.name.isEmpty then g.name prop.original
                else prop.originalSnapshot.name
              let srcName := ((g.findObject? sid).map g.name).getD fallbackName
              let g := if g.pending != .none then g.change (.pending .none) else g
              return (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivatedWith drain prop.caster
                srcName (some sid) prop.activation
                (abilityId := some prop.spellId)
                (sourceSnapshot := some prop.originalSnapshot)
                (sourceOriginal := some prop.original)
            else
              g.continueCostPicksWith drain prop restPicks true
          else
            g.reverseProposedSpell?With drain (resumeContinuation := true)
        | none =>
          let g := g.changes #[.pending (.resolutionChoice prop.caster (.payProposalCost sid (.costPicks picks paid))), .consecutivePasses 0]
          return g.logMsg s!"{g.playerName prop.caster} chooses how to {pick.phrase}"
      | _ =>
        if pick.collectEvidenceMinMv? == some 0 && (g.costPickCandidates prop.caster (some sid) pick).isEmpty then
          let g ← g.payCostPickWith drain prop.caster (some prop.spellId) (some sid) pick #[]
            (tapSource := prop.tapSource) (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc)
            (exileGraveyardSource := exileGySrc)
            (untapSource := untapSrc)
          if g.proposedSpell.isNone then
            return g
          let restPicks := picks.extract 1 picks.size
          if prop.kind != .spell && !g.propHasRemainingExtraCosts prop (remainingPicks := restPicks) then
            let fallbackName :=
              if prop.originalSnapshot.name.isEmpty then g.name prop.original
              else prop.originalSnapshot.name
            let srcName := ((g.findObject? sid).map g.name).getD fallbackName
            let g := if g.pending != .none then g.change (.pending .none) else g
            return (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivatedWith drain prop.caster
              srcName (some sid) prop.activation
              (abilityId := some prop.spellId)
              (sourceSnapshot := some prop.originalSnapshot)
              (sourceOriginal := some prop.original)
          else
            g.continueCostPicksWith drain prop restPicks true
        else
          let g := g.changes #[.pending (.resolutionChoice prop.caster (.payProposalCost sid (.costPicks picks paid))), .consecutivePasses 0]
          return g.logMsg s!"{g.playerName prop.caster} chooses how to {pick.phrase}"
  | none =>
    if prop.kind == .spell then
      let remLibAlt? : Option CostSpec :=
        prop.altCostSpec?.bind fun altCs =>
          let libItems := altCs.items.filter fun | .mill _ => true | _ => false
          if libItems.isEmpty then none else some { items := libItems }
      let g :=
        if prop.altCostSpec? != remLibAlt? then
          g.changeProposal (.altCostSpec remLibAlt?)
        else g
      let g := if prop.flashbackCostSpec?.isSome then g.changeProposal (.flashbackCostSpec none) else g
      let g := if prop.additionalChoiceCostSpec?.isSome then g.changeProposal (.additionalChoiceCostSpec none) else g
      let remLibEnt? : Option CostSpec :=
        prop.entwinePendingCostSpec?.bind fun entCs =>
          let libItems := entCs.items.filter fun | .mill _ => true | _ => false
          if libItems.isEmpty then none else some { items := libItems }
      let g :=
        if prop.entwinePendingCostSpec? != remLibEnt? then
          g.changeProposal (.entwinePendingCostSpec remLibEnt?)
        else g
      let remLibEsc? : Option CostSpec :=
        prop.escalatePendingCostSpec?.bind fun escCs =>
          let libItems := escCs.items.filter fun | .mill _ => true | _ => false
          if libItems.isEmpty then none else some { items := libItems }
      let g :=
        if prop.escalatePendingCostSpec? != remLibEsc? then
          g.changeProposal (.escalatePendingCostSpec remLibEsc?)
        else g
      let remLibBb? : Option CostSpec :=
        prop.buybackPendingCostSpec?.bind fun bbCs =>
          let libItems := bbCs.items.filter fun | .mill _ => true | _ => false
          if libItems.isEmpty then none else some { items := libItems }
      let g :=
        if prop.buybackPendingCostSpec? != remLibBb? then
          g.changeProposal (.buybackPendingCostSpec remLibBb?)
        else g
      let curProp := g.proposedSpell.getD
        { prop with
          altCostSpec? := remLibAlt?
          flashbackCostSpec? := none
          additionalChoiceCostSpec? := none
          entwinePendingCostSpec? := remLibEnt?
          escalatePendingCostSpec? := remLibEsc?
          buybackPendingCostSpec? := remLibBb? }
      if let .chooseReplacement .. := g.pending then
        return (g.change (.consecutivePasses 0)).chainWork
          (.finishProposedSpellCosts .libraryMoves (!curProp.resolutionCast))
      g.finishEntwineLibraryMovesWith drain curProp (!curProp.resolutionCast)
    else if prop.kind == .turnFaceUp then
      if let .chooseReplacement .. := g.pending then
        return (g.change (.consecutivePasses 0)).chainWork
          (.finishTurnFaceUp prop.caster prop.spellId)
      else if !(g.stillInGame prop.caster &&
          (g.findObject? prop.spellId).any (fun o =>
            o.isOnBattlefield && o.status.faceDown && g.controlledBy o prop.caster)) then
        g.reverseProposedSpell?With drain (resumeContinuation := true)
      else
        return g.completeTurnFaceUpWith drain prop.caster prop.spellId
    else if let .unlockDoor rightDoor := prop.kind then
      if let .chooseReplacement .. := g.pending then
        return (g.change (.consecutivePasses 0)).chainWork
          (.finishUnlockDoor prop.caster prop.spellId rightDoor)
      else if !(g.stillInGame prop.caster &&
          (g.findObject? prop.spellId).any (fun o =>
            o.isOnBattlefield && !o.status.faceDown && g.controlledBy o prop.caster &&
              (g.copiableValues o).isRoomCard &&
              !(if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked))) then
        g.reverseProposedSpell?With drain (resumeContinuation := true)
      else
        return g.completeUnlockDoorWith drain prop.caster prop.spellId rightDoor
    else if let .chooseReplacement .. := g.pending then
      return (g.change (.consecutivePasses 0)).chainWork .completeActivation
    else
      match g.completeActivationWith drain prop with
      | .ok g' => return g'
      | .error _ => g.reverseProposedSpell?With drain (resumeContinuation := true)

/-- Clear the finished scry or surveil and draw any follow-up cards without
draining outer tasks or granting priority. -/
def finishLibraryLookCore (g : Game) : Game :=
  if g.sbaPaused then
    g.chainWork .finishLibraryLook
  else
    let g := g.changes #[
      .pending .none,
      .surveilReturnMvAtMost none ]
    let g :=
      match g.pendingDrawAfterScry with
      | some (q, n) =>
        let g := g.change (.pendingDrawAfterScry none)
        if g.stillInGame q then g.draw q n else g
      | none => g
    if g.sbaPaused then
      g.chainWork .finishLibraryLook
    else g

/-- Clear the finished scry or surveil, draw any follow-up cards, and resume on
the trampoline (granting priority when idle). -/
def finishLibraryLookWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g := g.finishLibraryLookCore
  drain (g.ensureControlOwner g.activePlayer) 0

mutual

/-- Move remaining surveil graveyard cards sequentially, chaining
`finishSurveilPostMove` whenever a move pauses on `Pending.chooseReplacement`. -/
partial def surveilMoveLoop (g : Game) (p : PlayerId) (remainingGy : Array ObjectId)
    (cause : Option EventCause) : Game :=
  if g.sbaPaused then
    g.chainWork (.surveilMoveLoop p remainingGy cause)
  else if !g.stillInGame p then g
  else
    match remainingGy[0]? with
    | none => g
    | some id =>
      let rest := remainingGy.extract 1 remainingGy.size
      match g.findObject? id with
      | none => g.surveilMoveLoop p rest cause
      | some card =>
        let (g, _) := g.move id (.graveyard p) none (cause := cause)
        if g.sbaPaused then
          g.chainWork (.finishSurveilPostMove p card id rest cause)
        else
          g.finishSurveilPostMove p card id rest cause

/-- Run post-graveyard-move surveil-to-hand checks and continue `surveilMoveLoop`. -/
partial def finishSurveilPostMove (g : Game) (p : PlayerId) (card : GameObject)
    (fromId : ObjectId) (remainingGy : Array ObjectId) (cause : Option EventCause) : Game :=
  if g.sbaPaused then
    g.chainWork (.finishSurveilPostMove p card fromId remainingGy cause)
  else
    match g.followMovedToZone? fromId (· == Zone.graveyard p) with
    | none =>
      g.surveilMoveLoop p remainingGy cause
    | some gyObj =>
      let g := g.logMsg s!"{g.playerName p} puts {g.name card} into their graveyard (surveil)"
      if !g.stillInGame p then g
      else
        let returnToHand : Bool :=
          match g.surveilReturnMvAtMost with
          | some n => g.objectManaValue card ≤ n
          | none => false
        if returnToHand then
          let (g', _) := g.move gyObj.id (.hand p) none (cause := cause)
          if g'.sbaPaused then
            g'.chainWork
              (.finishPostStep (.finishSurveilHandMove p gyObj.id (g.name card) remainingGy cause))
          else
            let g' :=
              if (g'.followMovedToZone? gyObj.id (· == .hand p)).isSome then
                g'.logMsg s!"{g'.playerName p} puts {g'.name card} into their hand"
              else g'
            g'.surveilMoveLoop p remainingGy cause
        else
          g.surveilMoveLoop p remainingGy cause

end

mutual

/-- Put remaining counter kinds and any `+1/+1` counter on `targetId` during
proliferate, chaining `.finishProliferateTarget` on `Pending.chooseReplacement`. -/
partial def finishProliferateTarget (g : Game) (p : PlayerId) (targetId : ObjectId)
    (remainingKinds : Array CounterKind) (hasPlusOne : Bool)
    (remainingTargets : Array Target) (permIds : Array ObjectId)
    (playerIds : Array PlayerId) (chosenEmpty : Bool)
    (remainingRounds : Nat) (cause : Option EventCause) : Game :=
  let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
  match remainingKinds[0]? with
  | some kind =>
    let restKinds := remainingKinds.extract 1 remainingKinds.size
    let g := g.recordPutCounters targetId kind 1 (byPlayer := some p) (cause := some effCause)
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishProliferateTarget p targetId restKinds hasPlusOne
        remainingTargets permIds playerIds chosenEmpty remainingRounds cause)
    else
      g.finishProliferateTarget p targetId restKinds hasPlusOne
        remainingTargets permIds playerIds chosenEmpty remainingRounds cause
  | none =>
    let g := g.syncImpendingNotACreature targetId (cause := some effCause)
    if hasPlusOne then
      let g :=
        match g.findObject? targetId with
        | some o => g.addPlusOnePlusOneTo o 1 (byPlayer := some p) (cause := some effCause)
        | none => g
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.finishProliferateTarget p targetId #[] false
          remainingTargets permIds playerIds chosenEmpty remainingRounds cause)
      else
        let oName := ((g.findObject? targetId).map g.name).getD "permanent"
        let g := g.logMsg s!"{g.playerName p} proliferates {oName}"
        g.finishProliferateLoop p remainingTargets (permIds.push targetId) playerIds
          chosenEmpty remainingRounds cause
    else
      let oName := ((g.findObject? targetId).map g.name).getD "permanent"
      let g := g.logMsg s!"{g.playerName p} proliferates {oName}"
      g.finishProliferateLoop p remainingTargets (permIds.push targetId) playerIds
        chosenEmpty remainingRounds cause

/-- Put remaining counter kinds on player `targetPlayer` during proliferate (CR 701.34),
pausing and chaining `.finishProliferatePlayerKinds` on CR 616.1 replacement choices
(e.g. Melira + Vorinclex) and applying Melira's rest-of-turn cap even when halved to 0. -/
partial def finishProliferatePlayerKinds (g : Game) (p : PlayerId) (targetPlayer : PlayerId)
    (remainingKinds : Array CounterKind)
    (remainingTargets : Array Target) (permIds : Array ObjectId)
    (playerIds : Array PlayerId) (chosenEmpty : Bool)
    (remainingRounds : Nat) (cause : Option EventCause)
    (singleTargetMode : Bool := false) : Game :=
  let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
  match remainingKinds[0]? with
  | some kind =>
    let restKinds := remainingKinds.extract 1 remainingKinds.size
    let (effN, applied, choice?, capApplied) :=
      g.resolvePlayerCounterReplacements targetPlayer kind 1 (some p) effCause (order := g.replacementOrder)
    match choice? with
    | some (chooser, choices) =>
      if !(g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay) then
        g.promptChooseReplacement chooser choices
          (.finishProliferatePlayerKinds p targetPlayer remainingKinds
            remainingTargets permIds playerIds chosenEmpty remainingRounds cause singleTargetMode)
      else
        let (sEffN, sApplied, sCapApplied) :=
          g.resolvePlayerCounterReplacementsSuppressed targetPlayer kind 1 (some p) effCause (order := g.replacementOrder)
        let g := g.consumeReplacementOrder sApplied
        let g := if sCapApplied then g.applyPlayerCounterCapEffect targetPlayer kind effCause else g
        let plName := g.playerName targetPlayer
        let g :=
          if sEffN > 0 then
            if kind == .poison then
              (g.record (GameEvent.poisoned g.turnNumber targetPlayer sEffN (byPlayer := some p) (cause := effCause)))
                |>.logMsg (if singleTargetMode then s!"{plName} gets {CounterKind.poison.countersPhrase sEffN}"
                  else s!"{g.playerName p} gives {plName} {if sEffN == 1 then "another poison counter" else s!"{sEffN} poison counters"}")
            else
              (g.record (GameEvent.playerCounters g.turnNumber targetPlayer kind (.put sEffN) (byPlayer := some p) (cause := effCause)))
                |>.logMsg (if singleTargetMode then s!"{plName} gets {kind.countersPhrase sEffN}"
                  else s!"{g.playerName p} gives {plName} {if sEffN == 1 then s!"another {kind.oracleName} counter" else kind.countersPhrase sEffN}")
          else g
        g.finishProliferatePlayerKinds p targetPlayer restKinds remainingTargets permIds playerIds
          chosenEmpty remainingRounds cause singleTargetMode
    | none =>
      let g := g.consumeReplacementOrder applied
      let g := if capApplied then g.applyPlayerCounterCapEffect targetPlayer kind effCause else g
      let plName := g.playerName targetPlayer
      let g :=
        if effN > 0 then
          if kind == .poison then
            (g.record (GameEvent.poisoned g.turnNumber targetPlayer effN (byPlayer := some p) (cause := effCause)))
              |>.logMsg (if singleTargetMode then s!"{plName} gets {CounterKind.poison.countersPhrase effN}"
                else s!"{g.playerName p} gives {plName} {if effN == 1 then "another poison counter" else s!"{effN} poison counters"}")
          else
            (g.record (GameEvent.playerCounters g.turnNumber targetPlayer kind (.put effN) (byPlayer := some p) (cause := effCause)))
              |>.logMsg (if singleTargetMode then s!"{plName} gets {kind.countersPhrase effN}"
                else s!"{g.playerName p} gives {plName} {if effN == 1 then s!"another {kind.oracleName} counter" else kind.countersPhrase effN}")
        else g
      g.finishProliferatePlayerKinds p targetPlayer restKinds remainingTargets permIds playerIds
        chosenEmpty remainingRounds cause singleTargetMode
  | none =>
    if singleTargetMode then
      g.record (GameEvent.proliferated g.turnNumber p (players := #[targetPlayer]) (cause := effCause))
    else
      g.finishProliferateLoop p remainingTargets permIds (playerIds.push targetPlayer) chosenEmpty
        remainingRounds cause

/-- Process remaining proliferate targets and emit `GameEvent.proliferated`. -/
partial def finishProliferateLoop (g : Game) (p : PlayerId)
    (remainingTargets : Array Target) (permIds : Array ObjectId)
    (playerIds : Array PlayerId) (chosenEmpty : Bool)
    (remainingRounds : Nat) (cause : Option EventCause) : Game :=
  match (remainingTargets[0]? : Option Target) with
  | some (Target.permanent id) =>
    let restTargets := remainingTargets.extract 1 remainingTargets.size
    match g.findObject? id with
    | some o =>
      if !o.isOnBattlefield then
        g.finishProliferateLoop p restTargets permIds playerIds chosenEmpty remainingRounds cause
      else
        let bag := o.status.toCounterBag
        let nonPlusKinds := bag.filterMap (fun (k, _) => if k != .plusOnePlusOne then some k else none)
        let hasPlusOne := o.status.plusOnePlusOne > 0
        g.finishProliferateTarget p id nonPlusKinds hasPlusOne restTargets permIds playerIds
          chosenEmpty remainingRounds cause
    | none =>
      g.finishProliferateLoop p restTargets permIds playerIds chosenEmpty remainingRounds cause
  | some (.player pid) =>
    let restTargets := remainingTargets.extract 1 remainingTargets.size
    if !g.stillInGame pid then
      g.finishProliferateLoop p restTargets permIds playerIds chosenEmpty remainingRounds cause
    else
      match g.findPlayer? pid with
      | none =>
        g.finishProliferateLoop p restTargets permIds playerIds chosenEmpty remainingRounds cause
      | some pl =>
        let poisonKind : Array CounterKind :=
          if g.teamPoison pid > 0 && !playerIds.any (g.areTeammates pid ·) then #[.poison] else #[]
        let otherKinds : Array CounterKind :=
          pl.counters.filterMap fun (kind, cnt) =>
            if kind != .poison && cnt > 0 then some kind else none
        g.finishProliferatePlayerKinds p pid (poisonKind ++ otherKinds) restTargets permIds playerIds
          chosenEmpty remainingRounds cause false
  | some (.card _) =>
    let restTargets := remainingTargets.extract 1 remainingTargets.size
    g.finishProliferateLoop p restTargets permIds playerIds chosenEmpty remainingRounds cause
  | none =>
    let g := g.record (GameEvent.proliferated g.turnNumber p
      (permanents := permIds) (players := playerIds) (cause := cause))
    if chosenEmpty then
      g.logMsg s!"{g.playerName p} proliferates, choosing nothing"
    else g

end

/-- Apply remaining time-counter additions and removals for one CR 701.56a time travel
inside the caller's simultaneous batch, pausing and chaining `.finishTimeTravelLoop`
if a counter-placement replacement triggers CR 616.1e `Pending.chooseReplacement`. -/
def finishTimeTravelLoop (g : Game) (p : PlayerId)
    (remainingAdd remainingRemove addedIds removedIds : Array ObjectId)
    (chosenEmpty : Bool) (cause : Option EventCause) : Game :=
  let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
  if h : 0 < remainingAdd.size then
    let id := remainingAdd[0]
    let restAdd := remainingAdd.extract 1 remainingAdd.size
    match g.findObject? id with
    | some o =>
      if g.canTimeTravelAdd p o then
        let g := g.putCountersDeferredLog id .time 1 (some p) (.playerPutsOn p) (cause := some effCause)
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishTimeTravelLoop p restAdd remainingRemove (addedIds.push id)
            removedIds chosenEmpty cause)
        else
          g.finishTimeTravelLoop p restAdd remainingRemove (addedIds.push id)
            removedIds chosenEmpty cause
      else
        g.finishTimeTravelLoop p restAdd remainingRemove addedIds removedIds chosenEmpty cause
    | none =>
      g.finishTimeTravelLoop p restAdd remainingRemove addedIds removedIds chosenEmpty cause
  else
    let (g, finalRemoved) :=
      remainingRemove.foldl (fun (acc, remAcc) id =>
        match acc.findObject? id with
        | some o =>
          if acc.canTimeTravelRemove p o then
            let oName := acc.name o
            let acc := acc.recordRemoveCounters id .time 1 (byPlayer := some p) (cause := some effCause)
            let acc := acc.logMsg s!"{acc.playerName p} removes a time counter from {oName}"
            (acc, remAcc.push id)
          else (acc, remAcc)
        | none => (acc, remAcc)) (g, removedIds)
    let g := g.record (GameEvent.timeTraveled g.turnNumber p
      (added := addedIds) (removed := finalRemoved) (cause := some effCause))
    if chosenEmpty then
      g.logMsg s!"{g.playerName p} time travels, choosing nothing"
    else g
termination_by remainingAdd.size
decreasing_by all_goals (simp; omega)

/-- Finish the post-discard steps of `.chooseDiscardCard`. -/
def finishChooseDiscardCard (g : Game) (p : PlayerId) (card : GameObject)
    (remaining : Array PlayerId) : Game :=
  let g := g.finishConniveDiscard card (clearSource := g.pendingDiscardsLeft <= 1)
  if g.thirstDiscardsLeft > 0 then
    let left :=
      if g.hasType card g.thirstDiscardType then 0 else g.thirstDiscardsLeft - 1
    let g := g.change (.thirstDiscardsLeft left)
    if left == 0 then
      if let .chooseReplacement .. := g.pending then
        g.chainWork (.finishPostStep .closeDiscardBatchStep)
      else
        (g.change (.pending .none)).closeCurrentDiscardBatch
    else if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishPostStep (.beginDiscardCardsStep #[p]))
    else
      g.beginDiscardCards #[p] (resuming := true)
  else if g.pendingDiscardsLeft > 0 then
    let left := g.pendingDiscardsLeft - 1
    let g := g.change (.pendingDiscardsLeft left)
    let perPlayer := max 1 g.discardCountPerPlayer
    let (next, samePlayer) :=
      if left == 0 then (remaining, false) else (#[p] ++ remaining, true)
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishPostStep (.continueAfterDiscardStep next samePlayer perPlayer))
    else
      g.continueAfterDiscard next (samePlayer := samePlayer) (count := perPlayer)
  else
    let perPlayer := max 1 g.discardCountPerPlayer
    if let .chooseReplacement .. := g.pending then
      g.chainWork (.finishPostStep (.continueAfterDiscardStep remaining false perPlayer))
    else
      g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)

/-- Finish the post-discard token creation of `.recruitDiscard`. -/
def finishRecruitDiscard (g : Game) (p : PlayerId) (isLand : Bool) : Game :=
  if isLand then g
  else (g.createToken p humanSoldierToken).1

/-- Tap the creatures announced for teamwork at CR 601.2h (CR 702.194 / 601.2h). -/
def tapTeamworkCreaturesForProposed (g : Game) (prop : ProposedSpell) :
    Except String Game := do
  if !prop.teamworkPaid || prop.teamworkCreatures.isEmpty then
    return g
  let need? :=
    prop.teamworkNeed
      |>.orElse (fun () =>
        (g.findObject? prop.spellId).bind fun sp =>
          ({ g.baseCard sp with keywords := g.proposedSpellKeywords prop sp }).teamwork)
      |>.orElse fun () => (g.baseCard prop.original).teamwork
  let mut totalPower : Int := 0
  for id in prop.teamworkCreatures do
    let some o := g.findObject? id | throw "A creature chosen for teamwork left the battlefield"
    if !(o.isOnBattlefield && g.isCreature o && g.controlledBy o prop.caster && !o.status.tapped) then
      throw s!"{g.name o} can no longer be tapped for teamwork"
    totalPower := totalPower + g.power o
  if let some need := need? then
    if totalPower < (need : Int) then
      throw s!"Tapped creatures must have total power {need} or more"
  g.withProposalActionM .costAction fun g => do
    let (g, _) ← g.withBatchExcept
        (some (.costPayment .teamwork prop.caster (some prop.spellId))) fun g => do
      let mut g := g
      for id in prop.teamworkCreatures do
        let some o := g.findObject? id | throw "A creature chosen for teamwork left the battlefield"
        if !(o.isOnBattlefield && g.isCreature o && g.controlledBy o prop.caster && !o.status.tapped) then
          throw s!"{g.name o} can no longer be tapped for teamwork"
        g := g.becomeTapped o (cause := some (.costPayment .teamwork prop.caster (some prop.spellId)))
      return (g, ())
    return g.logMsg s!"{g.playerName prop.caster} pays a teamwork cost"

/-- Commit a chosen permanent or hand card `chosenId` to pay a deferred
additional-cost behold (`CostItem.behold`) at CR 601.2h (CR 701.4b / 601.2h). -/
def commitProposedBehold (g : Game) (prop : ProposedSpell) (quality : CardSubtype)
    (chosenId : ObjectId) : Except String Game := do
  if prop.needsBeholdChosen.contains chosenId then
    throw "Choose a different card or permanent to behold"
  let some o := g.findObject? chosenId
    | throw s!"{g.playerName prop.caster} can no longer behold a {quality}"
  let valid :=
    g.hasSubtype o quality &&
      (prop.needsChooseTypeBehold == 0 || g.isCreature o) &&
      ((o.isOnBattlefield && g.controlledBy o prop.caster) ||
       (o.zone == .hand prop.caster && isDiscardableCard o))
  if !valid then
    throw s!"{g.name o} is not a {quality} you control or a {quality} card in your hand"
  let cause := EventCause.costPayment .behold prop.caster (some prop.spellId)
  let nextChosen := prop.needsBeholdChosen.push chosenId
  let doneAll := nextChosen.size ≥ prop.needsBeholdCount
  g.withProposalActionM .costAction fun g => do
    let g := g.changeProposal (.needsBeholdChosen nextChosen)
    let g := g.withBatch (some cause) fun g =>
      let annCosts : Array AdditionalCostChoice :=
        if doneAll && prop.needsChooseTypeBehold > 0 then
          #[.behold chosenId, .chooseTypeAndBehold quality nextChosen]
        else #[.behold chosenId]
      let g := g.record (GameEvent.announced g.turnNumber prop.spellId
        (costs := annCosts) (cause := some cause))
      let g :=
        if prop.needsBeholdExile then
          let (g1, _) := g.move chosenId .exile none (verb := some .exile)
            (actor := some prop.caster) (cause := some cause)
          match g1.followMovedToZone? chosenId (· == .exile) with
          | some ex =>
            let g2 := g1.changeObject ex.id (.exiledBy (some prop.spellId))
            if (g2.findObject? prop.spellId).isSome then
              g2.changeObject prop.spellId (.pushLeaveTriggerExile ex.id)
            else g2
          | none => g1
        else if o.zone == .hand prop.caster then
          g.record (GameEvent.revealed g.turnNumber prop.caster #[chosenId] (cause := some cause))
        else g
      g.record (GameEvent.beheld g.turnNumber prop.caster quality (cause := cause))
    let verb := if prop.needsBeholdExile then s!"beholds and exiles {g.name o}" else s!"beholds a {quality}"
    return g.logMsg s!"{g.playerName prop.caster} {verb}"

/-- Pay a deferred additional-cost behold (`CostItem.behold`) at CR
601.2h (CR 701.4b / 601.2h). Loops until `prop.needsBeholdChosen.size ≥ prop.needsBeholdCount`. -/
partial def payBeholdForProposed (g : Game) (prop : ProposedSpell)
    (grantPriority : Bool := true) : Except String Game := do
  match prop.needsBehold with
  | none => return g
  | some quality =>
    if prop.needsBeholdChosen.size ≥ prop.needsBeholdCount then
      return g
    let excl := prop.needsBeholdChosen.push prop.spellId
    let cands := g.beholdQualityCandidates prop.caster quality excl (creaturesOnly := prop.needsChooseTypeBehold > 0)
    let needed := prop.needsBeholdCount - prop.needsBeholdChosen.size
    if cands.size < needed then
      throw s!"{g.playerName prop.caster} can no longer behold {prop.needsBeholdCount} {quality}(s)"
    else if h1 : cands.size = 1 then
      let g1 ← g.commitProposedBehold prop quality (cands[0]'(by omega))
      let prop1 := g1.proposedSpell.getD prop
      if prop1.needsBeholdChosen.size < prop1.needsBeholdCount then
        g1.payBeholdForProposed prop1 (grantPriority := grantPriority)
      else return g1
    else
      let g := g.changes #[
        .pending (.resolutionChoice prop.caster
          (.payProposalCost prop.spellId (.beholdQuality quality grantPriority))),
        .consecutivePasses 0]
      return g.logMsg s!"{g.playerName prop.caster} must behold a {quality}"

/-- Execute the sequential non-mana spell cost stages (`ProposedSpellCostStage`:
`.teamwork` → `.behold` → `.sneak` → `.finalize`), pausing across
`Pending.chooseReplacement` via `TaskFrame.work` strictly above the enclosing
`.proposalScope` (CR 601.2h / 616.1 / 734.1). -/
partial def finishProposedSpellCostsWith (g : Game) (drain : TrampolineDrain) (stage : ProposedSpellCostStage)
    (grantPriority : Bool) (drainResCast : Bool := true) : Except String Game := do
  let some prop := g.proposedSpell | return g
  if let .chooseReplacement .. := g.pending then
    return (g.change (.consecutivePasses 0)).chainWork
      (.finishProposedSpellCosts stage grantPriority)
  let prevBase := g.taskInsertBase
  let runStage (g : Game) : Except String Game := do
    match stage with
    | .teamwork =>
      let tapEscalate (g : Game) : Except String Game :=
        if prop.escalateTapIds.isEmpty then pure g
        else
          prop.escalateTapIds.foldlM (fun acc oid =>
            match acc.findObject? oid with
            | some o =>
              if o.isOnBattlefield && !o.status.tapped && acc.controlledBy o prop.caster then
                pure (acc.becomeTapped o (cause := some (.costPayment .tap prop.caster (some prop.spellId))))
              else
                throw s!"{acc.name o} can no longer be tapped for escalate"
            | none => throw "Permanent can no longer be tapped for escalate") g
      let runAfterTeamwork (g : Game) : Except String Game := do
        match tapEscalate g with
        | .ok g =>
          if let some cid := prop.escalateDiscardIds[0]? then
            let rest := prop.escalateDiscardIds.extract 1 prop.escalateDiscardIds.size
            match g.findObject? cid with
            | some card =>
              if card.zone == .hand prop.caster && isDiscardableCard card then
                let cardName := g.name card
                let discCause := some (EventCause.costPayment .discard prop.caster (some prop.spellId))
                let g := g.changeProposal (.escalateDiscardIds rest)
                let (g, _) := g.move cid (.graveyard card.owner) none (verb := some .discard)
                  (actor := some prop.caster) (cause := discCause)
                let g := g.logMsg s!"{g.playerName prop.caster} discards {cardName} for escalate (CR 702.120a)"
                if let .chooseReplacement .. := g.pending then
                  return g.chainWork (.finishProposedSpellCosts .teamwork grantPriority)
                else
                  g.finishProposedSpellCostsWith drain .teamwork grantPriority (drainResCast := drainResCast)
              else
                g.reverseProposedSpell?With drain (resumeContinuation := true)
            | none =>
              g.reverseProposedSpell?With drain (resumeContinuation := true)
          else if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .behold grantPriority)
          else
            g.finishProposedSpellCostsWith drain .behold grantPriority (drainResCast := drainResCast)
        | .error _ =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      if prop.teamworkPaid && !prop.teamworkCreatures.isEmpty then
        match g.tapTeamworkCreaturesForProposed prop with
        | .ok g =>
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .behold grantPriority)
          else
            runAfterTeamwork g
        | .error _ =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else
        runAfterTeamwork g
    | .behold =>
      let runChooseObjectCost (g : Game) : Except String Game := do
        let some propCur := g.proposedSpell | return g
        let env : EvalEnv := { controller := propCur.caster, sourceId := some propCur.spellId }
        let choiceSpec? : Option (Nat × Array ObjectId × Bool) :=
          if propCur.chooseObjectCostDone then none
          else
            let fromBranch? : Option (Nat × Array ObjectId × Bool) :=
              propCur.additionalChoiceCostSpec?.bind fun cs =>
                cs.items.findSome? fun
                  | .chooseObject cnt filters =>
                    some (g.costCountSpecNeed env cnt,
                      g.chooseObjectCostCandidates propCur.caster propCur.spellId filters, false)
                  | .reveal cnt pred =>
                    some (g.costCountSpecNeed env cnt,
                      g.revealHandCostCandidates propCur.caster propCur.spellId pred, true)
                  | _ => none
            fromBranch?.orElse fun _ =>
              match g.findObject? propCur.spellId with
              | none => none
              | some sp =>
                (g.additionalCostsFor sp (g.baseCard sp)).findSome? fun ac =>
                  if !ac.optional && !ac.repeatable then
                    ac.cost.items.findSome? fun
                      | .chooseObject cnt filters =>
                        some (g.costCountSpecNeed env cnt,
                          g.chooseObjectCostCandidates propCur.caster propCur.spellId filters, false)
                      | _ => none
                  else none
        match choiceSpec? with
        | none =>
          g.finishProposedSpellCostsWith drain .sneak grantPriority (drainResCast := drainResCast)
        | some (need, cands, isReveal) =>
          if cands.size < need then
            g.reverseProposedSpell?With drain (resumeContinuation := true)
          else if cands.size == need then
            let g := g.changeProposals #[.chosenCostObjects cands, .chooseObjectCostDone true]
            let g :=
              if isReveal then
                g.record (GameEvent.revealed g.turnNumber propCur.caster cands
                  (cause := some (.costPayment .reveal propCur.caster (some propCur.spellId))))
              else g
            let g := g.record (GameEvent.announced g.turnNumber propCur.spellId
              (costs := cands.map AdditionalCostChoice.chosenObject))
            let names := String.intercalate ", " (cands.toList.map fun cid => (g.findObject? cid).map g.name |>.getD "object")
            let g :=
              if isReveal then
                g.logMsg s!"{g.playerName propCur.caster} reveals {names} from their hand as an additional cost"
              else
                g.logMsg s!"{g.playerName propCur.caster} chooses {names} as an additional cost"
            g.finishProposedSpellCostsWith drain .sneak grantPriority (drainResCast := drainResCast)
          else
            let promptStr :=
              if isReveal then s!"reveal {need} card(s) from your hand as an additional cost"
              else s!"choose {need} object(s) as an additional cost"
            let logStr :=
              if isReveal then s!"{g.playerName propCur.caster} must reveal {need} card(s) from their hand as an additional cost"
              else s!"{g.playerName propCur.caster} must choose {need} object(s) as an additional cost"
            let g := g.changes #[
              .pending (.resolutionChoice propCur.caster (.chooseObjects {
                candidates := cands
                prompt := promptStr
                policy := .range need need false
                action := .chooseSpellCostObject propCur.spellId grantPriority isReveal })),
              .consecutivePasses 0]
            return g.logMsg logStr
      if prop.needsBehold.isSome then
        match g.payBeholdForProposed prop (grantPriority := grantPriority) with
        | .ok g =>
          match g.pending with
          | .chooseReplacement .. =>
            return g.chainWork (.finishProposedSpellCosts .behold grantPriority)
          | .resolutionChoice _ (.payProposalCost _ (.beholdQuality ..)) =>
            return g
          | _ =>
            runChooseObjectCost g
        | .error _ =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else
        runChooseObjectCost g
    | .sneak =>
      match prop.sneakAttacker, prop.beamMeUpCreature with
      | some a, _ =>
        match g.withProposalActionM .costAction (fun g => g.paySneak prop.caster prop.spellId a) with
        | .ok g =>
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
        | .error _ =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      | none, some cid =>
        match g.withProposalActionM .costAction (fun g => g.payBeamMeUp prop.caster prop.spellId cid) with
        | .ok g =>
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
        | .error _ =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      | none, none =>
        g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
    | .finalize =>
      if let some sid := prop.additionalSacrificeIds[0]? then
        let rest := prop.additionalSacrificeIds.extract 1 prop.additionalSacrificeIds.size
        match g.findObject? sid with
        | some perm =>
          if perm.isOnBattlefield && g.controlledBy perm prop.caster && !g.cantSacrificeObject prop.caster perm then
            let permName := g.name perm
            let sacCause := some (EventCause.costPayment .sacrifice prop.caster (some prop.spellId))
            let g := g.changeProposal (.additionalSacrificeIds rest)
            let (g, _) := g.move sid (.graveyard perm.owner) none (verb := some .sacrifice)
              (actor := some prop.caster) (cause := sacCause)
            let g := g.logMsg s!"{g.playerName prop.caster} sacrifices {permName} as an additional cost"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
          else
            g.reverseProposedSpell?With drain (resumeContinuation := true)
        | none =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else if let some sid := prop.casualtySacrificeIds[0]? then
        let rest := prop.casualtySacrificeIds.extract 1 prop.casualtySacrificeIds.size
        match g.findObject? sid with
        | some perm =>
          if perm.isOnBattlefield && g.controlledBy perm prop.caster && !g.cantSacrificeObject prop.caster perm then
            let permName := g.name perm
            let sacCause := some (EventCause.costPayment .sacrifice prop.caster (some prop.spellId))
            let g := g.changeProposal (.casualtySacrificeIds rest)
            let (g, _) := g.move sid (.graveyard perm.owner) none (verb := some .sacrifice)
              (actor := some prop.caster) (cause := sacCause)
            let g := g.logMsg s!"{g.playerName prop.caster} sacrifices {permName} for casualty (CR 702.153a)"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
          else
            g.reverseProposedSpell?With drain (resumeContinuation := true)
        | none =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else if let some sid := prop.bargainSacrificeId then
        match g.findObject? sid with
        | some perm =>
          if perm.isOnBattlefield && g.controlledBy perm prop.caster && !g.cantSacrificeObject prop.caster perm then
            let permName := g.name perm
            let sacCause := some (EventCause.costPayment .sacrifice prop.caster (some prop.spellId))
            let g := g.changeProposal (.bargainSacrificeId none)
            let (g, _) := g.move sid (.graveyard perm.owner) none (verb := some .sacrifice)
              (actor := some prop.caster) (cause := sacCause)
            let g := g.logMsg s!"{g.playerName prop.caster} sacrifices {permName} for bargain (CR 702.166a)"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
          else
            g.reverseProposedSpell?With drain (resumeContinuation := true)
        | none =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else if let some sid := prop.emergeSacrificeId? then
        match g.findObject? sid with
        | some perm =>
          if perm.isOnBattlefield && g.controlledBy perm prop.caster && !g.cantSacrificeObject prop.caster perm then
            let permName := g.name perm
            let sacCause := some (EventCause.costPayment .emerge prop.caster (some prop.spellId))
            let g := g.changeProposal (.emergeSacrificeId none)
            let (g, _) := g.move sid (.graveyard perm.owner) none (verb := some .sacrifice)
              (actor := some prop.caster) (cause := sacCause)
            let emergeCite :=
              if prop.emergeCost?.any (·.fromQuality?.isSome) then "CR 702.119b" else "CR 702.119a"
            let g := g.logMsg s!"{g.playerName prop.caster} sacrifices {permName} for emerge ({emergeCite})"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
          else
            g.reverseProposedSpell?With drain (resumeContinuation := true)
        | none =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else if let some sid := prop.offeringSacrificeId? then
        match g.findObject? sid with
        | some perm =>
          if perm.isOnBattlefield && g.controlledBy perm prop.caster && !g.cantSacrificeObject prop.caster perm then
            let permName := g.name perm
            let sacCause := some (EventCause.costPayment .offering prop.caster (some prop.spellId))
            let g := g.changeProposal (.offeringSacrificeId none)
            let (g, _) := g.move sid (.graveyard perm.owner) none (verb := some .sacrifice)
              (actor := some prop.caster) (cause := sacCause)
            let g := g.logMsg s!"{g.playerName prop.caster} sacrifices {permName} for offering (CR 702.48b)"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
          else
            g.reverseProposedSpell?With drain (resumeContinuation := true)
        | none =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else if !prop.conspireTapIds.isEmpty then
        let tapOk : Except String Game :=
          prop.conspireTapIds.foldlM (fun acc oid =>
            match acc.findObject? oid with
            | some o =>
              if o.isOnBattlefield && !o.status.tapped && acc.controlledBy o prop.caster then
                pure (acc.becomeTapped o (cause := some (.costPayment .conspire prop.caster (some prop.spellId))))
              else throw s!"{acc.name o} can no longer be tapped for conspire"
            | none => throw "Permanent can no longer be tapped for conspire") g
        match tapOk with
        | .ok g1 =>
          let g2 := g1.changeProposal (.conspireTapIds #[])
          let g2 := g2.record (GameEvent.announced g2.turnNumber prop.spellId
            (costs := #[.conspire prop.timesConspire])
            (cause := some (.costPayment .conspire prop.caster (some prop.spellId))))
          let g2 := g2.logMsg s!"{g2.playerName prop.caster} taps {prop.conspireTapIds.size} creature(s) for conspire (CR 702.78a)"
          if let .chooseReplacement .. := g2.pending then
            return g2.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            g2.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
        | .error _ =>
          g.reverseProposedSpell?With drain (resumeContinuation := true)
      else if prop.needsBlight > 0 then
        let amt := prop.needsBlight
        let cands := g.blightCandidates prop.caster (some prop.spellId) amt
        if cands.isEmpty then
          g.reverseProposedSpell?With drain (resumeContinuation := true)
        else if h1 : cands.size = 1 then
          let cid := cands[0]'(by omega)
          let cause := EventCause.costPayment .blight prop.caster (some prop.spellId)
          let g1 := g.changeProposal (.needsBlight 0)
          let g1 := g1.record (GameEvent.announced g1.turnNumber prop.spellId
            (costs := #[.blight amt]) (cause := some cause))
          let g1 := g1.putCountersDeferredLog cid .minusOneMinusOne amt (some prop.caster)
            (.playerPutsOn prop.caster) (cause := some cause)
          if let .chooseReplacement .. := g1.pending then
            return g1.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast)
        else
          let g1 := g.changes #[
            .pending (.resolutionChoice prop.caster (.chooseObjects {
              candidates := cands
              prompt := s!"choose a creature you control to blight {amt}"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .chooseSpellBlight prop.spellId amt
              liveZone? := some .battlefield
            })),
            .consecutivePasses 0]
          return g1.logMsg s!"{g1.playerName prop.caster} chooses a creature to blight {amt} as an additional cost"
      else
      let chosenX := (g.chosenXOf? prop.spellId).getD 0
      if let some cs := prop.altCostSpec? then
        let env : EvalEnv := { controller := prop.caster, sourceId := some prop.spellId, chosenX }
        let playerCtrs := cs.fixedPlayerCounterCosts
        if !playerCtrs.isEmpty then
          let strippedCs : CostSpec :=
            { cs with items := cs.items.filter fun | .payPlayerCounters .. => false | _ => true }
          match g.withProposalActionM .costAction (fun g0 =>
              playerCtrs.foldlM (fun acc (k, n) =>
                acc.payPlayerCountersCost prop.caster k n (forObject := some prop.spellId)) g0) with
          | .ok g1 =>
            let g1 := g1.changeProposal (.altCostSpec (some strippedCs))
            return (← g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          | .error _ =>
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        let gainLifeItem? := cs.items.findSome? fun
          | .havePlayerGainLife who amtExpr => some (who, amtExpr)
          | _ => none
        if let some (who, amtExpr) := gainLifeItem? then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let legalPlayers := g.havePlayerGainLifeCandidates env who
          if legalPlayers.isEmpty then
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
          let strippedCs : CostSpec :=
            cs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
          if h1 : legalPlayers.size = 1 then
            let opp := legalPlayers[0]'(by omega)
            let g := g.changeProposal (.altCostSpec (some strippedCs))
            let g := g.withProposalAction .costAction fun g0 =>
              (g0.gainLife opp amt (cause := some (.costPayment .life prop.caster (some prop.spellId))))
                |>.logMsg s!"{g0.playerName prop.caster} has {g0.playerName opp} gain {amt} life as an alternative cost"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          else
            let g := g.changes #[
              .pending (.resolutionChoice prop.caster
                (.payProposalCost prop.spellId (.havePlayerGainLife amt legalPlayers))),
              .consecutivePasses 0]
            return g.logMsg s!"{g.playerName prop.caster} chooses an opponent to gain {amt} life"
        if let some (sub, cnt, exileBeheld) := cs.items.findSome? (fun | .behold sub cnt ex => some (sub, cnt, ex) | _ => none) then
          let strippedCs : CostSpec :=
            cs.eraseFirstItem fun | .behold .. => true | _ => false
          let g := g.changeProposals #[
            .altCostSpec (some strippedCs),
            .needsBehold (some sub),
            .needsBeholdCount cnt,
            .needsBeholdExile exileBeheld,
            .needsBeholdChosen #[]]
          let propB := g.proposedSpell.getD
            { prop with
              altCostSpec? := some strippedCs
              needsBehold := some sub
              needsBeholdCount := cnt
              needsBeholdExile := exileBeheld
              needsBeholdChosen := #[] }
          match g.payBeholdForProposed propB (grantPriority := grantPriority) with
          | .ok g1 =>
            match g1.pending with
            | .chooseReplacement .. =>
              return g1.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            | .resolutionChoice _ (.payProposalCost _ (.beholdQuality ..)) =>
              return g1
            | _ =>
              return (← g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          | .error _ =>
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        if let some amtExpr := cs.items.findSome? (fun | .putCounters amt .poison .payer => some amt | _ => none) then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let strippedCs : CostSpec :=
            cs.eraseFirstItem fun | .putCounters _ .poison .payer => true | _ => false
          let g := g.changeProposal (.altCostSpec (some strippedCs))
          let g :=
            if amt > 0 then
              let phrase := if amt == 1 then "a poison counter" else s!"{amt} poison counters"
              g.withProposalAction .costAction fun g0 =>
                (g0.record (GameEvent.poisoned g0.turnNumber prop.caster amt
                  (cause := .costPayment .putCounters prop.caster (some prop.spellId))))
                  |>.logMsg s!"{g0.playerName prop.caster} gets {phrase} as an alternative cost"
            else g
          return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
        if cs.items.any (fun | .discard _ .entireHand => true | _ => false) then
          let strippedCs : CostSpec :=
            cs.eraseFirstItem fun | .discard _ .entireHand => true | _ => false
          let g := g.changeProposal (.altCostSpec (some strippedCs))
          let handIds := g.discardableHandIds prop.caster
          let g :=
            if handIds.isEmpty then
              g.logMsg s!"{g.playerName prop.caster} discards their hand (empty)"
            else
              let discCause := EventCause.costPayment .discard prop.caster (some prop.spellId)
              g.withProposalAction .costAction fun g0 =>
                g0.withBatch (some discCause) fun g1 =>
                  g1.runMoveBatch #[] (.discard (handIds.map (prop.caster, ·)) true) (some discCause)
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
      if let some entCs := prop.entwinePendingCostSpec? then
        let env : EvalEnv := { controller := prop.caster, sourceId := some prop.spellId, chosenX }
        -- CR 702.42a / 601.2h: non-pick non-mana Entwine cost items (pause-safe across replacements).
        if let some (who, amtExpr) := entCs.items.findSome? (fun | .havePlayerGainLife who amt => some (who, amt) | _ => none) then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let legalPlayers := g.havePlayerGainLifeCandidates env who
          if legalPlayers.isEmpty then
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
          let strippedEnt : CostSpec :=
            entCs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
          if h1 : legalPlayers.size = 1 then
            let opp := legalPlayers[0]'(by omega)
            let g := g.changeProposal (.entwinePendingCostSpec (some strippedEnt))
            let g := g.withProposalAction .costAction fun g0 =>
              (g0.gainLife opp amt (cause := some (.costPayment .life prop.caster (some prop.spellId))))
                |>.logMsg s!"{g0.playerName prop.caster} has {g0.playerName opp} gain {amt} life as an additional cost"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          else
            let g := g.changes #[
              .pending (.resolutionChoice prop.caster
                (.payProposalCost prop.spellId (.havePlayerGainLife amt legalPlayers))),
              .consecutivePasses 0]
            return g.logMsg s!"{g.playerName prop.caster} chooses an opponent to gain {amt} life"
        if let some (sub, cnt, exileBeheld) := entCs.items.findSome? (fun | .behold sub cnt ex => some (sub, cnt, ex) | _ => none) then
          let strippedEnt : CostSpec :=
            entCs.eraseFirstItem fun | .behold .. => true | _ => false
          let g := g.changeProposals #[
            .entwinePendingCostSpec (some strippedEnt),
            .needsBehold (some sub),
            .needsBeholdCount cnt,
            .needsBeholdExile exileBeheld,
            .needsBeholdChosen #[]]
          let propB := g.proposedSpell.getD
            { prop with
              entwinePendingCostSpec? := some strippedEnt
              needsBehold := some sub
              needsBeholdCount := cnt
              needsBeholdExile := exileBeheld
              needsBeholdChosen := #[] }
          match g.payBeholdForProposed propB (grantPriority := grantPriority) with
          | .ok g1 =>
            match g1.pending with
            | .chooseReplacement .. =>
              return g1.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            | .resolutionChoice _ (.payProposalCost _ (.beholdQuality ..)) =>
              return g1
            | _ =>
              return (← g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          | .error _ =>
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        if let some amtExpr := entCs.items.findSome? (fun | .putCounters amt .poison .payer => some amt | _ => none) then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let strippedEnt : CostSpec :=
            entCs.eraseFirstItem fun | .putCounters _ .poison .payer => true | _ => false
          let g := g.changeProposal (.entwinePendingCostSpec (some strippedEnt))
          let g :=
            if amt > 0 then
              let phrase := if amt == 1 then "a poison counter" else s!"{amt} poison counters"
              g.withProposalAction .costAction fun g0 =>
                (g0.record (GameEvent.poisoned g0.turnNumber prop.caster amt
                  (cause := .costPayment .putCounters prop.caster (some prop.spellId))))
                  |>.logMsg s!"{g0.playerName prop.caster} gets {phrase} (entwine)"
            else g
          return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
        if entCs.items.any (fun | .discard _ .entireHand => true | _ => false) then
          let strippedEnt : CostSpec :=
            entCs.eraseFirstItem fun | .discard _ .entireHand => true | _ => false
          let g := g.changeProposal (.entwinePendingCostSpec (some strippedEnt))
          let handIds := g.discardableHandIds prop.caster
          let g :=
            if handIds.isEmpty then
              g.logMsg s!"{g.playerName prop.caster} discards their hand (empty)"
            else
              let discCause := EventCause.costPayment .discard prop.caster (some prop.spellId)
              g.withProposalAction .costAction fun g0 =>
                g0.withBatch (some discCause) fun g1 =>
                  g1.runMoveBatch #[] (.discard (handIds.map (prop.caster, ·)) true) (some discCause)
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
      if let some escCs := prop.escalatePendingCostSpec? then
        let env : EvalEnv := { controller := prop.caster, sourceId := some prop.spellId, chosenX }
        -- CR 702.120a / 601.2h: non-pick non-mana Escalate cost items (pause-safe across replacements).
        let playerCtrs := escCs.fixedPlayerCounterCosts
        if !playerCtrs.isEmpty then
          let strippedEsc : CostSpec :=
            { escCs with items := escCs.items.filter fun | .payPlayerCounters .. => false | _ => true }
          match g.withProposalActionM .costAction (fun g0 =>
              playerCtrs.foldlM (fun acc (k, n) =>
                acc.payPlayerCountersCost prop.caster k n (forObject := some prop.spellId)) g0) with
          | .ok g1 =>
            let g1 := g1.changeProposal (.escalatePendingCostSpec (some strippedEsc))
            return (← g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          | .error _ =>
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        if let some (who, amtExpr) := escCs.items.findSome? (fun | .havePlayerGainLife who amt => some (who, amt) | _ => none) then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let legalPlayers := g.havePlayerGainLifeCandidates env who
          if legalPlayers.isEmpty then
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
          let strippedEsc : CostSpec :=
            escCs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
          if h1 : legalPlayers.size = 1 then
            let opp := legalPlayers[0]'(by omega)
            let g := g.changeProposal (.escalatePendingCostSpec (some strippedEsc))
            let g := g.withProposalAction .costAction fun g0 =>
              (g0.gainLife opp amt (cause := some (.costPayment .life prop.caster (some prop.spellId))))
                |>.logMsg s!"{g0.playerName prop.caster} has {g0.playerName opp} gain {amt} life as an additional cost"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          else
            let g := g.changes #[
              .pending (.resolutionChoice prop.caster
                (.payProposalCost prop.spellId (.havePlayerGainLife amt legalPlayers))),
              .consecutivePasses 0]
            return g.logMsg s!"{g.playerName prop.caster} chooses an opponent to gain {amt} life"
        if let some (sub, cnt, exileBeheld) := escCs.items.findSome? (fun | .behold sub cnt ex => some (sub, cnt, ex) | _ => none) then
          let strippedEsc : CostSpec :=
            escCs.eraseFirstItem fun | .behold .. => true | _ => false
          let g := g.changeProposals #[
            .escalatePendingCostSpec (some strippedEsc),
            .needsBehold (some sub),
            .needsBeholdCount cnt,
            .needsBeholdExile exileBeheld,
            .needsBeholdChosen #[]]
          let propB := g.proposedSpell.getD
            { prop with
              escalatePendingCostSpec? := some strippedEsc
              needsBehold := some sub
              needsBeholdCount := cnt
              needsBeholdExile := exileBeheld
              needsBeholdChosen := #[] }
          match g.payBeholdForProposed propB (grantPriority := grantPriority) with
          | .ok g1 =>
            match g1.pending with
            | .chooseReplacement .. =>
              return g1.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            | .resolutionChoice _ (.payProposalCost _ (.beholdQuality ..)) =>
              return g1
            | _ =>
              return (← g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          | .error _ =>
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        if let some amtExpr := escCs.items.findSome? (fun | .putCounters amt .poison .payer => some amt | _ => none) then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let strippedEsc : CostSpec :=
            escCs.eraseFirstItem fun | .putCounters _ .poison .payer => true | _ => false
          let g := g.changeProposal (.escalatePendingCostSpec (some strippedEsc))
          let g :=
            if amt > 0 then
              let phrase := if amt == 1 then "a poison counter" else s!"{amt} poison counters"
              g.withProposalAction .costAction fun g0 =>
                (g0.record (GameEvent.poisoned g0.turnNumber prop.caster amt
                  (cause := .costPayment .putCounters prop.caster (some prop.spellId))))
                  |>.logMsg s!"{g0.playerName prop.caster} gets {phrase} (escalate)"
            else g
          return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
        if escCs.items.any (fun | .discard _ .entireHand => true | _ => false) then
          let strippedEsc : CostSpec :=
            escCs.eraseFirstItem fun | .discard _ .entireHand => true | _ => false
          let g := g.changeProposal (.escalatePendingCostSpec (some strippedEsc))
          let handIds := g.discardableHandIds prop.caster
          let g :=
            if handIds.isEmpty then
              g.logMsg s!"{g.playerName prop.caster} discards their hand (empty)"
            else
              let discCause := EventCause.costPayment .discard prop.caster (some prop.spellId)
              g.withProposalAction .costAction fun g0 =>
                g0.withBatch (some discCause) fun g1 =>
                  g1.runMoveBatch #[] (.discard (handIds.map (prop.caster, ·)) true) (some discCause)
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
      if let some bbCs := prop.buybackPendingCostSpec? then
        let env : EvalEnv := { controller := prop.caster, sourceId := some prop.spellId, chosenX }
        -- CR 702.27a / 601.2h: non-pick non-mana Buyback cost items (pause-safe across replacements).
        let playerCtrs := bbCs.fixedPlayerCounterCosts
        if !playerCtrs.isEmpty then
          let strippedBb : CostSpec :=
            { bbCs with items := bbCs.items.filter fun | .payPlayerCounters .. => false | _ => true }
          match g.withProposalActionM .costAction (fun g0 =>
              playerCtrs.foldlM (fun acc (k, n) =>
                acc.payPlayerCountersCost prop.caster k n (forObject := some prop.spellId)) g0) with
          | .ok g1 =>
            let g1 := g1.changeProposal (.buybackPendingCostSpec (some strippedBb))
            return (← g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          | .error _ =>
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        if let some (who, amtExpr) := bbCs.items.findSome? (fun | .havePlayerGainLife who amt => some (who, amt) | _ => none) then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let legalPlayers := g.havePlayerGainLifeCandidates env who
          if legalPlayers.isEmpty then
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
          let strippedBb : CostSpec :=
            bbCs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
          if h1 : legalPlayers.size = 1 then
            let opp := legalPlayers[0]'(by omega)
            let g := g.changeProposal (.buybackPendingCostSpec (some strippedBb))
            let g := g.withProposalAction .costAction fun g0 =>
              (g0.gainLife opp amt (cause := some (.costPayment .life prop.caster (some prop.spellId))))
                |>.logMsg s!"{g0.playerName prop.caster} has {g0.playerName opp} gain {amt} life as an additional cost"
            if let .chooseReplacement .. := g.pending then
              return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            else
              return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          else
            let g := g.changes #[
              .pending (.resolutionChoice prop.caster
                (.payProposalCost prop.spellId (.havePlayerGainLife amt legalPlayers))),
              .consecutivePasses 0]
            return g.logMsg s!"{g.playerName prop.caster} chooses an opponent to gain {amt} life"
        if let some (sub, cnt, exileBeheld) := bbCs.items.findSome? (fun | .behold sub cnt ex => some (sub, cnt, ex) | _ => none) then
          let strippedBb : CostSpec :=
            bbCs.eraseFirstItem fun | .behold .. => true | _ => false
          let g := g.changeProposals #[
            .buybackPendingCostSpec (some strippedBb),
            .needsBehold (some sub),
            .needsBeholdCount cnt,
            .needsBeholdExile exileBeheld,
            .needsBeholdChosen #[]]
          let propB := g.proposedSpell.getD
            { prop with
              buybackPendingCostSpec? := some strippedBb
              needsBehold := some sub
              needsBeholdCount := cnt
              needsBeholdExile := exileBeheld
              needsBeholdChosen := #[] }
          match g.payBeholdForProposed propB (grantPriority := grantPriority) with
          | .ok g1 =>
            match g1.pending with
            | .chooseReplacement .. =>
              return g1.chainWork (.finishProposedSpellCosts .finalize grantPriority)
            | .resolutionChoice _ (.payProposalCost _ (.beholdQuality ..)) =>
              return g1
            | _ =>
              return (← g1.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
          | .error _ =>
            return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        if let some amtExpr := bbCs.items.findSome? (fun | .putCounters amt .poison .payer => some amt | _ => none) then
          let amt := (EvalExpr.evalValue g env amtExpr).toNat
          let strippedBb : CostSpec :=
            bbCs.eraseFirstItem fun | .putCounters _ .poison .payer => true | _ => false
          let g := g.changeProposal (.buybackPendingCostSpec (some strippedBb))
          let g :=
            if amt > 0 then
              let phrase := if amt == 1 then "a poison counter" else s!"{amt} poison counters"
              g.withProposalAction .costAction fun g0 =>
                (g0.record (GameEvent.poisoned g0.turnNumber prop.caster amt
                  (cause := .costPayment .putCounters prop.caster (some prop.spellId))))
                  |>.logMsg s!"{g0.playerName prop.caster} gets {phrase} (buyback)"
            else g
          return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
        if bbCs.items.any (fun | .discard _ .entireHand => true | _ => false) then
          let strippedBb : CostSpec :=
            bbCs.eraseFirstItem fun | .discard _ .entireHand => true | _ => false
          let g := g.changeProposal (.buybackPendingCostSpec (some strippedBb))
          let handIds := g.discardableHandIds prop.caster
          let g :=
            if handIds.isEmpty then
              g.logMsg s!"{g.playerName prop.caster} discards their hand (empty)"
            else
              let discCause := EventCause.costPayment .discard prop.caster (some prop.spellId)
              g.withProposalAction .costAction fun g0 =>
                g0.withBatch (some discCause) fun g1 =>
                  g1.runMoveBatch #[] (.discard (handIds.map (prop.caster, ·)) true) (some discCause)
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            return (← g.finishProposedSpellCostsWith drain .finalize grantPriority (drainResCast := drainResCast))
      let mut extraPicks : Array CostPick := #[]
      if let some cs := prop.altCostSpec? then
        extraPicks := extraPicks ++ costPicksOfEntwineWithX cs chosenX
      if let some fbCs := prop.flashbackCostSpec? then
        let nonDiscCs : CostSpec :=
          { fbCs with items := fbCs.items.filter fun | .discard .. => false | _ => true }
        extraPicks := extraPicks ++ costPicksOfCostSpec nonDiscCs
      if prop.kicked then
        if let some spell := g.findObject? prop.spellId then
          let kwFace := { g.baseCard spell with keywords := g.proposedSpellKeywords prop spell }
          if let some kCs := kwFace.kickerCost? then
            extraPicks := extraPicks ++ costPicksOfCostSpec kCs
      if let some entCs := prop.entwinePendingCostSpec? then
        extraPicks := extraPicks ++ costPicksOfEntwineWithX entCs chosenX
      if let some escCs := prop.escalatePendingCostSpec? then
        extraPicks := extraPicks ++ costPicksOfEntwineWithX escCs chosenX
      if let some bbCs := prop.buybackPendingCostSpec? then
        extraPicks := extraPicks ++ costPicksOfEntwineWithX bbCs chosenX
      if let some permExtraCs := prop.origPerm.bind (·.extraCost?) then
        extraPicks := extraPicks ++ costPicksOfCostSpec permExtraCs
      if let some flashCs := prop.flashExtraCost? then
        let flashNonBeholdLife : CostSpec :=
          { flashCs with items := flashCs.items.filter fun | .behold .. | .payLife .. => false | _ => true }
        extraPicks := extraPicks ++ costPicksOfCostSpec flashNonBeholdLife
      if prop.needsForage then
        extraPicks := extraPicks.push (.custom .forage)
      if let some addCs := prop.additionalChoiceCostSpec? then
        extraPicks := extraPicks ++ costPicksOfEntwineWithX addCs chosenX
      if let some minMv := prop.needsCollectEvidence then
        extraPicks := extraPicks.push
          (.custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat minMv)))
            .yourGraveyard (.filter (.isKind .card)) true))
      if let some spell := g.findObject? prop.spellId then
        let mandCe? : Option ValueExpr :=
          (g.additionalCostsFor spell (g.baseCard spell)).findSome? fun ac =>
            if !ac.optional && !ac.repeatable then
              ac.cost.items.findSome? fun
                | .exile (.totalManaValueAtLeast valExpr) _ _ true => some valExpr
                | _ => none
            else none
        if let some valExpr := mandCe? then
          let tSlots : Array (Array Target) :=
            (g.stackEntry? prop.spellId).map (fun se => se.targets.map fun t => #[t]) |>.getD #[]
          let ceEnv : EvalEnv :=
            { controller := prop.caster, sourceId := some prop.spellId, targetSlots := tSlots, chosenX }
          let minMv := (EvalExpr.evalValue g ceEnv valExpr).toNat
          extraPicks := extraPicks.push
            (.custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat minMv)))
              .yourGraveyard (.filter (.isKind .card)) true))
        for ac in g.additionalCostsFor spell (g.baseCard spell) do
          if !ac.optional && !ac.repeatable then
            for it in ac.cost.items do
              match it with
              | .tapObjects .. =>
                if let some pk := costPickOfItem? (instantiateCostItemX chosenX it) then
                  extraPicks := extraPicks.push pk
              | .discard (.count v) _ =>
                if v != .const 1 then
                  if let some pk := costPickOfItem? (instantiateCostItemX chosenX it) then
                    extraPicks := extraPicks.push pk
              | _ => pure ()
      for offCs in prop.offspringPaidSpecs do
        extraPicks := extraPicks ++ costPicksOfCostSpec offCs
      if !extraPicks.isEmpty then
        return (← g.continueCostPicksWith drain prop extraPicks false)
      g.finishEntwineLibraryMovesWith drain prop grantPriority (drainResCast := drainResCast)
    | .libraryMoves =>
      g.finishEntwineLibraryMovesWith drain prop grantPriority (drainResCast := drainResCast)
  let g1 ← runStage { g with taskInsertBase := prevBase.orElse (fun _ => some g.tasks.size) }
  return { g1 with taskInsertBase := prevBase.map (min · g1.tasks.size) }

/-- After a trigger's targets (and any damage division) are fully announced,
prompt the next trigger that needs targets or continue the CR 603.3b
process (remaining waiting triggers, then SBAs). -/
def afterTriggerTargetsChosenWith (g : Game) (drain : TrampolineDrain) : Game :=
  if g.over then
    let g :=
      if g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
        (if g.pending == .none || g.sbaPaused then g else g.change (.pending .none)).reverseProposedSpellWith drain
          (resumeContinuation := true) (alwaysGrantPriority := true)
      else g
    g.completeActiveResolutions
  else if g.sbaPaused then
    g.chainWork (.finishPostStep .afterTriggerTargetsChosen)
  else
    let g :=
      match g.pending with
      | .chooseTargets _ => g.change (.pending .none)
      | _ => g
    if g.pending != .none || g.afterRandom != .none then
      g
    else if g.proposedSpell.isNone &&
        (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) then
      let g := g.reopenDeferredExileCasts
      if g.over then g.completeActiveResolutions
      else if g.pending != .none || g.afterRandom != .none then
        g.ensureControlOwner g.activePlayer
      else
        drain (g.ensureControlOwner g.activePlayer) 0
    else
      match g.triggerNeedingTargets with
      | some _ =>
        g.promptTriggerTargetsIfNeeded
      | none =>
        if g.proposedSpell.any (fun prop =>
            !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
          let g :=
            g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true)
          if !g.over && g.pending == .none && g.continuations.isEmpty &&
              g.triggerNeedingTargets.isSome then
            g.promptTriggerTargetsIfNeeded
          else g
        else if g.proposedSpell.isSome then
          g
        else
          let g := g.popEmptyTopContinuationFrames
          let g :=
            if g.hasControlOwner then g
            else g.insertBottomDriver (.receivePriority (g.priorityInstead g.activePlayer) .stackingTriggers)
          drain g 0

/-- Start paying the proposed activation's costs that need chosen objects,
reversing it if they can't be paid (CR 601.2h / 734.1). -/
def beginActivationPaymentWith (g : Game) (drain : TrampolineDrain) (prop : ProposedSpell) : Except String Game := do
  if g.over || !g.stillInGame prop.caster ||
      (prop.sourceId != some prop.spellId && !(g.findObject? prop.spellId).any (·.zone == .stack)) ||
      !g.sourceStillPayable prop || !g.canPayLife prop.caster prop.payLife then
    return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
  let chosenX := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
  let picks := (prop.activation.map (fun ab => costPicksOfWithX ab chosenX)).getD #[]
  let allPicks := costPicksWithSacrificeOther picks prop.needsSacrificeOther
  let sacSrc :=
    prop.sacrificeSource ||
      prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
  let discSrc :=
    prop.discardSource ||
      prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
  let exileGySrc := prop.activation.any (fun a => a.cost.exileSourceFromGraveyard)
  let untapSrc := prop.untapSource && !prop.untapSourcePaid
  let payable :=
    match prop.sourceId with
    | some sid =>
      allPicks.isEmpty ||
        g.costPicksPayable prop.caster (some sid) allPicks
          (tapSource := prop.tapSource)
          (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc)
          (exileGraveyardSource := exileGySrc)
          (untapSource := untapSrc)
    | none => true
  if !prop.choiceCostPaid then
    match prop.sourceId with
    | some sid =>
      if prop.activation.any (·.cost.exileManaSymbols?.isSome) then
        let col :=
          match g.findObject? sid <|> some prop.original with
          | some src => TextChange.applyColor (g.evalLayer3 src) .black
          | none => .black
        let allCands := (((g.findPlayer? prop.caster).map (·.graveyard)).getD #[]).filter (fun id =>
          (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))
        if !payable || !g.canPayZemoBoast prop.caster allCands col then
          return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        let prompt := s!"{g.playerName prop.caster} chooses black cards to exile from their graveyard"
        let nextP := Pending.resolutionChoice prop.caster (.payProposalCost sid (.zemoBoastExile prop.spellId))
        if let .chooseReplacement .. := g.pending then
          return (g.change (.consecutivePasses 0)).chainWork
            (.restorePending nextP (promptLog := some prompt))
        let g := g.changes #[.pending nextP, .consecutivePasses 0]
        return g.logMsg prompt
      else if let some n := prop.activation.bind (·.cost.crewPower?) then
        let exclSelf :=
          (prop.activation.map (fun a => crewExcludesSelf a.cost)).getD true
        let crewOk :=
          (g.firstPayableCrewSelection? prop.caster sid n allPicks
            (tapSource := prop.tapSource)
            (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc)
            (excludeSelf := exclSelf)
            (untapSource := untapSrc)).isSome
        if !payable || !crewOk then
          return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
        let fallbackName :=
          if prop.originalSnapshot.name.isEmpty then g.name prop.original
          else prop.originalSnapshot.name
        let vName := ((g.findObject? sid).map g.name).getD fallbackName
        let prompt :=
          s!"{g.playerName prop.caster} chooses untapped creatures with total power {n} or more to crew {vName}"
        let nextP := Pending.resolutionChoice prop.caster (.payProposalCost sid (.crew prop.spellId n))
        if let .chooseReplacement .. := g.pending then
          return (g.change (.consecutivePasses 0)).chainWork
            (.restorePending nextP (promptLog := some prompt))
        let g := g.changes #[.pending nextP, .consecutivePasses 0]
        return g.logMsg prompt
    | none => pure ()
  if !payable then return (← g.reverseProposedSpell?With drain (resumeContinuation := true))
  let g ← g.continueCostPicksWith drain prop picks (prop.cost.includesManaPayment || prop.choiceCostPaid)
  if g.proposedSpell.isNone && !(g.findObject? prop.spellId).any (fun o => o.zone == .stack) then
    return g
  return g.resumeAfterBecomeCastWith drain

/-- Stage of the CR 601.2b–g proposal announcement window (`Game.advanceProposalWindowWith`). -/
inductive ProposalStage where
  /-- Fresh entry (Morph → X → Mode → AdditionalCost → Impending → AltCost → Kicker → Repeatable → Gift → Teamwork → Targets → Phyrexian → Payment). -/
  | entry
  /-- After declining Morph (X → Mode → AdditionalCost → ...). -/
  | afterMorph
  /-- After announcing `{X}` (Mode → AdditionalCost → ...). -/
  | afterX
  /-- After announcing mode(s) (AdditionalCost → Impending → AltCost → Kicker → ...). -/
  | afterModes
  /-- After announcing additional or optional/alternative costs (Impending → AltCost → Kicker → Repeatable → Gift → Teamwork → Targets → Phyrexian → Payment). -/
  | afterAdditionalCost
  /-- After announcing targets (lock in target cost mods → Phyrexian → ManaAbilities or immediate payment). -/
  | afterTargets
  /-- After resolving one Phyrexian mana symbol (remaining Phyrexian → ManaAbilities or immediate payment). -/
  | afterPhyrexian
deriving DecidableEq, Inhabited, BEq

private def ProposalStage.rank : ProposalStage → Nat
  | .entry => 0
  | .afterMorph => 1
  | .afterX => 2
  | .afterModes => 3
  | .afterAdditionalCost => 4
  | .afterTargets => 5
  | .afterPhyrexian => 6

@[noinline] private def openProposalWindowPrompt (g : Game) (prop? : Option ProposedSpell)
    (beginCastingLog? : Option String) (pend : Pending) (msg : String) : Game :=
  let g := match beginCastingLog? with | some l => g.logMsg l | none => g
  let g :=
    if let some prop := prop? then g.changes #[.pending pend, .proposedSpell (some prop)]
    else g.change (.pending pend)
  g.logMsg msg

@[noinline] private def finalizeProposalPaymentWith (g : Game) (drain : TrampolineDrain)
    (stage : ProposalStage) (prop : ProposedSpell) (prop? : Option ProposedSpell)
    (drainResCast : Bool) (beginCastingLog? : Option String) : Game := Id.run do
  let p := prop.caster
  let pName := g.playerName p
  let r := stage.rank
  let mut g := if let some pr := prop? then g.change (.proposedSpell (some pr)) else g
  if stage == .afterTargets then
    g := g.lockInTargetCostReduction
  let mut prop := g.proposedSpell.getD prop
  -- CR 107.4f: Resolve any Phyrexian mana symbols (`{c/P}`, `{a/b/P}`, and `{C/P}`) before mana payment.
  while prop.cost.hasPhyrexian do
    match prop.cost.firstPhyrexianSym? with
    | none => break
    | some (.phyrexian col) =>
      if !g.canPayLife p (prop.payLife + 2) then
        let nextCost := prop.cost.resolveFirstPhyrexian false
        g := g.changeProposals #[.cost nextCost]
        prop := g.proposedSpell.getD { prop with cost := nextCost }
      else
        g := match beginCastingLog? with | some l => g.logMsg l | none => g
        let prompt := s!"pay 2 life instead of \{{col.letter}} (Phyrexian mana): accept to pay 2 life, or decline to pay \{{col.letter}}"
        return (g.change (.pending (.resolutionChoice p
          (.chooseBool prompt (defaultAns := .accept) (kind := .phyrexian col))))).logMsg
          s!"{pName} chooses how to pay \{{col.letter}/P} (CR 107.4f)"
    | some (.hybridPhyrexian a b) =>
      if !g.canPayLife p (prop.payLife + 2) then
        let nextCost := prop.cost.resolveFirstPhyrexian false
        g := g.changeProposals #[.cost nextCost]
        prop := g.proposedSpell.getD { prop with cost := nextCost }
      else
        g := match beginCastingLog? with | some l => g.logMsg l | none => g
        let prompt := s!"pay 2 life instead of \{{a.letter}/{b.letter}} (Phyrexian mana): accept to pay 2 life, or decline to pay \{{a.letter}/{b.letter}}"
        return (g.change (.pending (.resolutionChoice p
          (.chooseBool prompt (defaultAns := .accept) (kind := .phyrexianHybrid a b))))).logMsg
          s!"{pName} chooses how to pay \{{a.letter}/{b.letter}/P} (CR 107.4f)"
    | some .phyrexianColorless =>
      if !g.canPayLife p (prop.payLife + 2) then
        let nextCost := prop.cost.resolveFirstPhyrexian false
        g := g.changeProposals #[.cost nextCost]
        prop := g.proposedSpell.getD { prop with cost := nextCost }
      else
        g := match beginCastingLog? with | some l => g.logMsg l | none => g
        let prompt := "pay 2 life instead of {C} (Phyrexian mana): accept to pay 2 life, or decline to pay {C}"
        return (g.change (.pending (.resolutionChoice p
          (.chooseBool prompt (defaultAns := .accept) (kind := .phyrexianColorless))))).logMsg
          s!"{pName} chooses how to pay \{C/P} (CR 107.4f)"
    | some _ => break
  -- Static colored-mana life substitution (e.g. K'rrik, Son of Yawgmoth: pay 2 life instead of {B},
  -- including hybrid symbols containing {B}; never generic/colorless/X, and never emits `.phyrexianLife`).
  while prop.lifeSubCursor < prop.cost.symbols.size do
    match prop.cost.symbols[prop.lifeSubCursor]? with
    | none => break
    | some sym =>
      match g.symbolLifeSubstitute? p sym with
      | some (col, lifeAmt) =>
        if g.canPayLife p (prop.payLife + lifeAmt) then
          g := match beginCastingLog? with | some l => g.logMsg l | none => g
          let prompt := s!"pay {lifeAmt} life instead of \{{col.letter}}: accept to pay {lifeAmt} life, or decline to pay mana"
          return (g.change (.pending (.resolutionChoice p
            (.chooseBool prompt (defaultAns := .decline) (kind := .colorLifeSubstitute col lifeAmt prop.lifeSubCursor))))).logMsg
            s!"{pName} may pay {lifeAmt} life instead of \{{col.letter}}"
        else
          let nextCur := prop.lifeSubCursor + 1
          g := g.changeProposals #[.lifeSubCursor nextCur]
          prop := g.proposedSpell.getD { prop with lifeSubCursor := nextCur }
      | none =>
        let nextCur := prop.lifeSubCursor + 1
        g := g.changeProposals #[.lifeSubCursor nextCur]
        prop := g.proposedSpell.getD { prop with lifeSubCursor := nextCur }
  -- CR 702.132a: Assist (after targets & total cost determination, before mana payment).
  if prop.kind == .spell && !prop.assistAnnounced && prop.cost.genericCount > 0 then
    if let some spell := g.findObject? prop.spellId then
      if (g.proposedSpellKeywords prop spell).contains .assist then
        let cap := g.assistMaxGeneric prop spell
        let others := (g.livingPlayers.map (·.id)).filter (· != p)
        if cap > 0 && !others.isEmpty then
          g := match beginCastingLog? with | some l => g.logMsg l | none => g
          return (g.change (.pending (.resolutionChoice p
            (.chooseOption (.assistPlayer others))))).logMsg
            s!"{pName} may choose another player to assist paying up to {cap} generic mana (CR 702.132a)"
  -- CR 702.66a: Delve (after total cost determination, exile up to genericCount cards from graveyard).
  if prop.kind == .spell && !prop.delveDone && prop.cost.genericCount > 0 then
    if let some spell := g.findObject? prop.spellId then
      if (g.proposedSpellKeywords prop spell).contains (.simple (.mechanic .delve)) then
        let gyCands := (((g.findPlayer? p).map (·.graveyard)).getD #[]).filter (fun id => (g.findObject? id).any isDiscardableCard)
        let maxCards := min prop.cost.genericCount gyCands.size
        if maxCards > 0 then
          g := match beginCastingLog? with | some l => g.logMsg l | none => g
          return (g.change (.pending (.resolutionChoice p
            (.payProposalCost prop.spellId (.delve maxCards))))).logMsg
            s!"{pName} may exile up to {maxCards} card(s) from their graveyard to pay \{1} each (delve, CR 702.66a)"
  -- CR 702.180a: Harmonize (after total cost determination, optionally tap one untapped
  -- creature you control to reduce the generic cost by its power).
  if prop.kind == .spell && !prop.harmonizeTapDone && GameEvent.castWithHarmonize g.events prop.spellId then
    let untappedCreatures := (g.permanentsOf p).filter fun o => g.isCreature o && !o.status.tapped
    if !untappedCreatures.isEmpty then
      g := match beginCastingLog? with | some l => g.logMsg l | none => g
      return (g.change (.pending (.resolutionChoice p
        (.payProposalCost prop.spellId .harmonizeTap)))).logMsg
        s!"{pName} may tap an untapped creature they control to reduce the harmonize cost (CR 702.180a)"
  let hasMandChooseObj : Bool :=
    !prop.chooseObjectCostDone &&
      match g.findObject? prop.spellId with
      | some sp =>
        (g.additionalCostsFor sp (g.baseCard sp)).any fun ac =>
          !ac.optional && !ac.repeatable &&
            ac.cost.items.any fun | .chooseObject .. => true | _ => false
      | none => false
  let hasMandCollectEvidence : Bool :=
    match g.findObject? prop.spellId with
    | some sp =>
      (g.additionalCostsFor sp (g.baseCard sp)).any fun ac =>
        !ac.optional && !ac.repeatable &&
          ac.cost.items.any fun | .exile (.totalManaValueAtLeast _) _ _ true => true | _ => false
    | none => false
  if prop.kind == .spell && !prop.resolutionCast && stage == .entry && prop?.isSome &&
      !prop.cost.includesManaPayment && prop.payLife == 0 &&
      !prop.needsSacrificeOther && !prop.needsDiscardCard && !prop.needsJumpStartDiscard &&
      prop.sneakAttacker.isNone && prop.beamMeUpCreature.isNone &&
      !prop.teamworkPaid && prop.needsBehold.isNone && prop.needsCollectEvidence.isNone &&
      prop.altCostSpec?.isNone &&
      prop.flashbackCostSpec?.isNone && prop.harmonizeCostSpec?.isNone &&
      prop.flashExtraCost?.isNone && prop.needsBlight == 0 &&
      prop.entwinePendingCostSpec?.isNone &&
      prop.escalatePendingCostSpec?.isNone &&
      prop.buybackPendingCostSpec?.isNone &&
      prop.conspireTapIds.isEmpty && (prop.origPerm.bind (·.extraCost?)).isNone &&
      prop.additionalChoiceCostSpec?.isNone &&
      !hasMandChooseObj && !hasMandCollectEvidence then
    match g.findObject? prop.spellId with
    | some spellObj => (g.becomeCastWith drain p spellObj).resumeAfterBecomeCastWith drain
    | none => g.reverseProposedSpellWith drain (resumeContinuation := true)
  else if prop.kind == .spell && !prop.resolutionCast && r ≤ 2 &&
      (prop.sneakAttacker.isSome || prop.beamMeUpCreature.isSome) then
    openProposalWindowPrompt g none beginCastingLog?
      (.activateManaAbilities p) s!"{pName} may activate mana abilities (CR 601.2g)"
  else
    let needsManaWindow : Bool :=
      if prop.kind == .activatedAbility && stage != .afterTargets then
        prop.cost.includesManaPayment || prop.needsSacrificeOther
      else
        prop.cost.includesManaPayment || prop.payLife > 0 ||
          prop.needsSacrificeOther || prop.needsDiscardCard || prop.needsJumpStartDiscard
    if needsManaWindow then
      g := match beginCastingLog? with | some l => g.logMsg l | none => g
      (g.change (.pending (.activateManaAbilities p))).logMsg
        s!"{pName} may activate mana abilities (CR 601.2g)"
    else if prop.kind == .activatedAbility then
      match g.beginActivationPaymentWith drain prop with
      | .ok g' => g'
      | .error _ => g.reverseProposedSpellWith drain (resumeContinuation := true)
    else
      match g.finishProposedSpellCostsWith drain .teamwork (!prop.resolutionCast)
          (drainResCast := drainResCast) with
      | .ok g' => g'
      | .error _ => g.reverseProposedSpellWith drain (resumeContinuation := true)

@[noinline] private def advanceSpellProposalWindowWith (g : Game) (drain : TrampolineDrain)
    (stage : ProposalStage) (prop : ProposedSpell) (prop? : Option ProposedSpell)
    (drainResCast : Bool) (beginCastingLog? : Option String) (spell : GameObject) : Game :=
  let p := prop.caster
  let pName := g.playerName p
  let r := stage.rank
  let face := g.baseCard spell
  let kwFace := { face with keywords := g.proposedSpellKeywords prop spell }
  let entryChoicePending : Bool :=
    (r == 0 &&
      (g.proposalCanChooseMorph prop ||
        (!prop.gyCastAnnounced && !prop.gyCastOptions.isEmpty) ||
        (!prop.sneakCostAnnounced && prop.sneakCostOptions.size > 1) ||
        (!prop.flashbackCostAnnounced && GameEvent.castWithFlashback g.events prop.spellId) ||
        (!prop.harmonizeCostAnnounced && GameEvent.castWithHarmonize g.events prop.spellId))) ||
    (r ≤ 1 &&
      (g.proposalCanChooseMoreThanMeetsTheEye prop ||
        (prop.chosenAltCast == some .moreThanMeetsTheEye && prop.altCostSpec?.isNone &&
          !prop.moreThanMeetsTheEyeCostOptions.isEmpty)))
  -- CR 107.3b: Once entry-time alternative cost choices are settled, if the spell's printed
  -- mana cost contains `{X}` and it is being cast while paying neither its mana cost nor an
  -- alternative cost that includes `{X}`, lock `X = 0` immediately (no `.chooseX` prompt,
  -- with no additional-cost exception for Escalate, Entwine, or mandatory additional costs).
  let (g, prop, prop?, spell) :=
    if !entryChoicePending && prop.forcesZeroX face kwFace && (g.chosenXOf? prop.spellId).isNone then
      let g0 := g.changeObject prop.spellId (.chosenX (some 0))
      let sp0 := (g0.findObject? prop.spellId).getD { spell with chosenX := some 0 }
      let (_, cost0) := prop.effectiveFaceAndCost g0 sp0 (chosenX? := some 0)
      let g0 := if prop?.isNone && cost0 != prop.cost then g0.changeProposal (.cost cost0) else g0
      let prop0 := { prop with cost := cost0 }
      (g0, prop0, prop?.map (fun _ => prop0), sp0)
    else
      (g, prop, prop?, spell)
  let openP := openProposalWindowPrompt g prop? beginCastingLog?
  let ensureStored (g : Game) : Game :=
    if prop?.isSome then g.change (.proposedSpell (some prop)) else g
  if r == 0 && g.proposalCanChooseMorph prop then
    openP (.chooseAlternativeCast p .morph)
      s!"{pName} may cast the spell face down (CR 702.37 / 601.2b)"
  else if r == 0 && !prop.gyCastAnnounced && !prop.gyCastOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.graveyardCastPermission prop.gyCastOptions)))
      s!"{pName} must choose how to cast {face.name} from their graveyard (CR 601.2b)"
  else if r == 0 && !prop.sneakCostAnnounced && prop.sneakCostOptions.size > 1 then
    openP (.resolutionChoice p (.chooseOption (.sneakCost prop.sneakCostOptions)))
      s!"{pName} must choose a sneak cost (CR 702.190a)"
  else if r == 0 && !prop.flashbackCostAnnounced && GameEvent.castWithFlashback g.events prop.spellId then
    let gyFbOpts := prop.gyCastOptions.filterMap fun | .flashback cs => some cs | _ => none
    let fbOpts :=
      if !gyFbOpts.isEmpty then gyFbOpts
      else g.playableFlashbackCosts prop.original face (g.hasFlashbackPermission spell || prop.hadFlashbackPerm)
    openP (.resolutionChoice p (.chooseOption (.flashbackCost fbOpts)))
      s!"{pName} must choose a flashback cost (CR 702.34a)"
  else if r == 0 && !prop.harmonizeCostAnnounced && GameEvent.castWithHarmonize g.events prop.spellId then
    let gyHarmOpts := prop.gyCastOptions.filterMap fun | .harmonize cs => some cs | _ => none
    let harmOpts :=
      if !gyHarmOpts.isEmpty then gyHarmOpts
      else g.playableHarmonizeCosts prop.original face (g.hasHarmonizePermission spell || prop.hadHarmonizePerm)
    openP (.resolutionChoice p (.chooseOption (.harmonizeCost harmOpts)))
      s!"{pName} must choose a harmonize cost (CR 702.180a)"
  else if r ≤ 1 && g.proposalCanChooseMoreThanMeetsTheEye prop then
    openP (.chooseAlternativeCast p .moreThanMeetsTheEye)
      s!"{pName} may cast the spell converted for its More Than Meets the Eye cost (CR 702.162a / 601.2b)"
  else if r ≤ 1 && prop.chosenAltCast == some .moreThanMeetsTheEye &&
      prop.altCostSpec?.isNone && !prop.moreThanMeetsTheEyeCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.moreThanMeetsTheEyeCost prop.moreThanMeetsTheEyeCostOptions)))
      s!"{pName} must choose a More Than Meets the Eye cost (CR 702.162a / 601.2b)"
  else if r ≤ 1 && !g.proposalCanChooseAltCostSpec prop &&
      !(prop.chosenAltCast == some .costSpec && prop.altCostSpec?.isNone && !prop.staticAltCostOptions.isEmpty) &&
      (prop.cost.containsX ||
      (face.additionalCosts.any (fun ac => !ac.optional && ac.cost.items.any (fun | .payLife .chosenX | .blight .chosenX | .discard (.count .chosenX) _ | .discard (.countDistinctNames .chosenX) _ => true | _ => false)) &&
        (g.chosenXOf? prop.spellId).isNone)) then
    openP (.chooseX p)
      s!"{pName} must choose a value for X (CR 107.3a / 601.2b)"
  else if r ≤ 2 && !prop.optionalBlightAnnounced &&
      (match face.additionalCosts.findSome? fun ac =>
          if ac.optional && !ac.repeatable then
            ac.cost.items.findSome? (fun | .blight amtExpr => some amtExpr | _ => none)
          else none with
       | some amtExpr =>
         let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
         let n := (EvalExpr.evalValue g env amtExpr).toNat
         n > 0 && !(g.blightCandidates p (some prop.spellId) n).isEmpty
       | none => false) then
    let n :=
      (face.additionalCosts.findSome? fun ac =>
        if ac.optional && !ac.repeatable then
          ac.cost.items.findSome? fun
            | .blight amtExpr =>
              let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
              some (EvalExpr.evalValue g env amtExpr).toNat
            | _ => none
        else none).getD 1
    openP (.resolutionChoice p (.chooseOption (.optionalBlight n)))
      s!"{pName} may blight {n} as an additional cost (CR 601.2b / 701.68)"
  else if r ≤ 2 && !prop.optionalWaterbendAnnounced && (spellOptionalWaterbendExpr? face).isSome then
    let n : Nat :=
      match spellOptionalWaterbendExpr? face with
      | some amtExpr =>
        (EvalExpr.evalValue g { controller := p, sourceId := some prop.spellId } amtExpr).toNat
      | none => 0
    openP (.resolutionChoice p (.chooseOption (.optionalWaterbend (ManaCost.ofGeneric n))))
      s!"{pName} may waterbend \{{n}} as an additional cost (CR 601.2b / 701.67)"
  else if r ≤ 2 && face.isModal && !prop.entwineAnnounced &&
      prop.entwineNextIdx < (g.proposalEntwineCosts prop spell).size &&
      (let effModes := g.evalSpellModes p spell
       !effModes.isEmpty && effModes.all (fun e => g.modeIsChoosable p e (some prop.spellId))) then
    let entOpts := g.proposalEntwineCosts prop spell
    if hIdx : prop.entwineNextIdx < entOpts.size then
      let entCost := entOpts[prop.entwineNextIdx]'hIdx
      openP (.resolutionChoice p (.chooseOption (.entwine entCost)))
        s!"{pName} may pay entwine ({entCost.toNotation}) to choose all modes (CR 702.42a)"
    else
      openP (.chooseMode p) s!"{pName} must choose a mode (CR 601.2b / 700.2)"
  else if r ≤ 2 && face.isModal && (g.chosenModesOf spell).isEmpty then
    let tcs := g.evalLayer3 spell
    if prop.resolutionCast &&
        !face.modes.any (fun e =>
          let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
          g.modeIsChoosable p m (some prop.spellId)) &&
        !face.allowsZeroTargets then
      (ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
    else
      let cite := if prop.resolutionCast || stage == .afterMorph then "CR 601.2b" else "CR 601.2b / 700.2"
      openP (.chooseMode p) s!"{pName} must choose a mode ({cite})"
  else if r ≤ 3 && (prop.entwined || !prop.escalateCostSpecs.isEmpty) && (g.chosenXOf? prop.spellId).isNone &&
      (prop.cost.containsX || prop.entwineCostSpecs.any CostSpec.containsX || prop.escalateCostSpecs.any CostSpec.containsX) then
    let xCite :=
      if prop.entwined && !prop.escalateCostSpecs.isEmpty then "CR 107.3a / 601.2b / 702.42a / 702.120a"
      else if !prop.escalateCostSpecs.isEmpty then "CR 107.3a / 601.2b / 702.120a"
      else "CR 107.3a / 601.2b / 702.42a"
    openP (.chooseX p)
      s!"{pName} must choose a value for X ({xCite})"
  else if r ≤ 3 && face.announcesAdditionalCost then
    openP (.chooseAdditionalCost p)
      s!"{pName} must choose an additional cost (CR 601.2b)"
  else if g.proposalCanChooseImpending prop then
    openP (.chooseAlternativeCast p .impending)
      s!"{pName} may cast the spell for its impending cost (CR 702.176 / 601.2b)"
  else if g.proposalCanChooseAltCostSpec prop then
    openP (.chooseAlternativeCast p .costSpec)
      s!"{pName} may pay the spell's alternative cost (CR 118.9a / 601.2b)"
  else if prop.chosenAltCast == some .costSpec && prop.altCostSpec?.isNone && !prop.staticAltCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.staticAltCost prop.staticAltCostOptions)))
      s!"{pName} must choose which alternative cost to pay (CR 118.9a / 601.2b)"
  else if g.proposalCanChooseEvoke prop then
    openP (.chooseAlternativeCast p .evoke)
      s!"{pName} may cast the spell for its evoke cost (CR 702.74a / 601.2b)"
  else if g.proposalCanChooseOverload prop then
    openP (.chooseAlternativeCast p .overload)
      s!"{pName} may cast the spell for its overload cost (CR 702.96a / 601.2b)"
  else if g.proposalCanChooseCleave prop then
    openP (.chooseAlternativeCast p .cleave)
      s!"{pName} may cast the spell for its cleave cost (CR 702.148a / 601.2b)"
  else if g.proposalCanChooseWebSlinging prop then
    openP (.chooseAlternativeCast p .webSlinging)
      s!"{pName} may cast the spell for its web-slinging cost (CR 702.188a / 601.2b)"
  else if g.proposalCanChooseBestow prop then
    openP (.chooseAlternativeCast p .bestow)
      s!"{pName} may cast the spell for its bestow cost (CR 702.103a / 601.2b)"
  else if g.proposalCanChooseMutate prop then
    openP (.chooseAlternativeCast p .mutate)
      s!"{pName} may cast the spell for its mutate cost (CR 702.140a / 601.2b)"
  else if prop.chosenAltCast == some .mutate && prop.altCostSpec?.isNone && !prop.mutateCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.mutateCost prop.mutateCostOptions)))
      s!"{pName} must choose which mutate cost to pay (CR 702.140a / 601.2b)"
  else if g.proposalCanChooseWarp prop then
    openP (.chooseAlternativeCast p .warp)
      s!"{pName} may cast the spell for its warp cost (CR 702.185a / 601.2b)"
  else if prop.chosenAltCast == some .warp && prop.altCostSpec?.isNone && !prop.warpCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.warpCost prop.warpCostOptions)))
      s!"{pName} must choose which warp cost to pay (CR 702.185a / 601.2b)"
  else if g.proposalCanChooseBlitz prop then
    openP (.chooseAlternativeCast p .blitz)
      s!"{pName} may cast the spell for its blitz cost (CR 702.152a / 601.2b)"
  else if prop.chosenAltCast == some .blitz && prop.altCostSpec?.isNone && !prop.blitzCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.blitzCost prop.blitzCostOptions)))
      s!"{pName} must choose which blitz cost to pay (CR 702.152a / 601.2b)"
  else if g.proposalCanChooseDash prop then
    openP (.chooseAlternativeCast p .dash)
      s!"{pName} may cast the spell for its dash cost (CR 702.109a / 601.2b)"
  else if prop.chosenAltCast == some .dash && prop.altCostSpec?.isNone && !prop.dashCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.dashCost prop.dashCostOptions)))
      s!"{pName} must choose which dash cost to pay (CR 702.109a / 601.2b)"
  else if g.proposalCanChooseSpectacle prop then
    openP (.chooseAlternativeCast p .spectacle)
      s!"{pName} may cast the spell for its spectacle cost (CR 702.137a / 601.2b)"
  else if prop.chosenAltCast == some .spectacle && prop.altCostSpec?.isNone && !prop.spectacleCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.spectacleCost prop.spectacleCostOptions)))
      s!"{pName} must choose which spectacle cost to pay (CR 702.137a / 601.2b)"
  else if g.proposalCanChooseFreerunning prop then
    openP (.chooseAlternativeCast p .freerunning)
      s!"{pName} may cast the spell for its freerunning cost (CR 702.173a / 601.2b)"
  else if prop.chosenAltCast == some .freerunning && prop.altCostSpec?.isNone && !prop.freerunningCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.freerunningCost prop.freerunningCostOptions)))
      s!"{pName} must choose which freerunning cost to pay (CR 702.173a / 601.2b)"
  else if g.proposalCanChooseSurge prop then
    openP (.chooseAlternativeCast p .surge)
      s!"{pName} may cast the spell for its surge cost (CR 702.117a / 601.2b)"
  else if prop.chosenAltCast == some .surge && prop.altCostSpec?.isNone && !prop.surgeCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.surgeCost prop.surgeCostOptions)))
      s!"{pName} must choose which surge cost to pay (CR 702.117a / 601.2b)"
  else if g.proposalCanChooseProwl prop then
    openP (.chooseAlternativeCast p .prowl)
      s!"{pName} may cast the spell for its prowl cost (CR 702.76a / 601.2b)"
  else if prop.chosenAltCast == some .prowl && prop.altCostSpec?.isNone && !prop.prowlCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.prowlCost prop.prowlCostOptions)))
      s!"{pName} must choose which prowl cost to pay (CR 702.76a / 601.2b)"
  else if let some (offerQual, offerCands) :=
      (if prop.offeringAnnounced then none
       else
         let quals := KeywordAbility.offeringQualities kwFace.keywords
         match quals.toList with
         | [] => none
         | q :: qs =>
           let qual : ObjectPred := if qs.isEmpty then q else .any quals
           let cs := (g.eligibleOfferingSacrifices p prop.spellId qual).map (·.id)
           if !cs.isEmpty || prop.offeringRequiredForFlash then some (qual, cs) else none) then
    if offerCands.isEmpty then
      (ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
        (extraLog := some s!"{pName} controls no eligible permanent to sacrifice for offering (CR 702.48a)")
    else
      openP
        (.resolutionChoice p (.chooseObjects {
          candidates := offerCands
          prompt :=
            if prop.offeringRequiredForFlash then
              "choose a permanent you control to sacrifice for offering"
            else
              "may sacrifice a permanent you control for offering, or decline"
          policy := if prop.offeringRequiredForFlash then .range 1 1 false else .range 0 1 true
          defaultPick := if prop.offeringRequiredForFlash then .first 1 else .decline
          action := .chooseOfferingSacrifice prop.spellId offerQual prop.offeringRequiredForFlash
          acceptSacrificeAlias := true
          liveZone? := some .battlefield
          autoResolveOnSingle := false }))
        (if prop.offeringRequiredForFlash then
          s!"{pName} must sacrifice an eligible permanent for offering (CR 702.48a)"
         else
          s!"{pName} may sacrifice an eligible permanent for offering (CR 702.48a)")
  else if g.proposalCanChooseEmerge prop then
    openP (.chooseAlternativeCast p .emerge)
      s!"{pName} may cast the spell for its emerge cost (CR 702.119 / 601.2b)"
  else if prop.chosenAltCast == some .emerge && prop.emergeCost?.isNone && !prop.emergeCostOptions.isEmpty then
    openP (.resolutionChoice p (.chooseOption (.emergeCost prop.emergeCostOptions)))
      s!"{pName} must choose which emerge cost to pay (CR 702.119 / 601.2b)"
  else if prop.chosenAltCast == some .emerge && prop.emergeSacrificeId?.isNone then
    let emOpt : EmergeOption :=
      prop.emergeCost?.getD { cost := prop.altCostSpec?.getD default, fromQuality? := none }
    let cands := (g.eligibleEmergeSacrifices p prop.spellId emOpt.fromQuality?).map (·.id)
    let isQuality := emOpt.fromQuality?.isSome
    let noun := if isQuality then "permanent" else "creature"
    let cite := if isQuality then "CR 702.119b" else "CR 702.119a"
    if cands.isEmpty then
      (ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
        (extraLog := some s!"{pName} controls no eligible {noun} to sacrifice for emerge ({cite})")
    else
      openP
        (.resolutionChoice p (.chooseObjects {
          candidates := cands
          prompt := s!"choose a {noun} you control to sacrifice for emerge"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .chooseEmergeSacrifice prop.spellId emOpt
          acceptSacrificeAlias := true
          liveZone? := some .battlefield
          autoResolveOnSingle := false }))
        s!"{pName} must choose a {noun} to sacrifice for emerge ({cite})"
  else
  let (g, prop, prop?, earlyStop?) : Game × ProposedSpell × Option ProposedSpell × Option Game :=
    if prop.muldrothaSlotAnnounced then (g, prop, prop?, none)
    else
      let filtered :=
        if spell.status.bestowed then
          prop.muldrothaCandidates.filter (·.2 == .enchantment)
        else prop.muldrothaCandidates
      if filtered.isEmpty then
        (g, prop, prop?, some ((ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
          (extraLog := some s!"{pName} has already cast a spell of that permanent type from their graveyard this turn (Muldrotha)")))
      else if h1 : filtered.size = 1 then
        let chosen := filtered[0]'(by omega)
        let prop' : ProposedSpell :=
          { prop with
            muldrothaSlot? := some chosen
            muldrothaSlotAnnounced := true
            muldrothaCandidates := #[] }
        let g' :=
          if prop?.isSome then g
          else g.changes #[
            .proposal (.muldrothaSlot (some chosen)),
            .proposal (.muldrothaSlotAnnounced true),
            .proposal (.muldrothaCandidates #[])]
        (g', prop', if prop?.isSome then some prop' else none, none)
      else
        (g, prop, prop?, some (openP (.resolutionChoice p (.chooseOption (.muldrothaType filtered)))
          s!"{pName} must choose which permanent type to cast {face.name} as from their graveyard"))
  match earlyStop? with
  | some doneG => doneG
  | none =>
  let openP := openProposalWindowPrompt g prop? beginCastingLog?
  let ensureStored (g : Game) : Game :=
    if prop?.isSome then g.change (.proposedSpell (some prop)) else g
  let (g, prop, prop?, earlyStopAug?) : Game × ProposedSpell × Option ProposedSpell × Option Game :=
    if prop.augurySlotAnnounced then (g, prop, prop?, none)
    else
      let filtered := prop.auguryCandidates.filter fun (slotId, _) => !g.optionalOnceUsedThisTurn slotId
      if filtered.isEmpty then
        (g, prop, prop?, some ((ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
          (extraLog := some s!"{pName} has already cast a spell of that card type this turn (Aminatou's Augury)")))
      else if h1 : filtered.size = 1 then
        let chosen := filtered[0]'(by omega)
        let prop' : ProposedSpell :=
          { prop with
            augurySlot? := some chosen.1
            augurySlotAnnounced := true
            auguryCandidates := #[] }
        let g' :=
          if prop?.isSome then g
          else g.changes #[
            .proposal (.augurySlot (some chosen.1)),
            .proposal (.augurySlotAnnounced true),
            .proposal (.auguryCandidates #[])]
        (g', prop', if prop?.isSome then some prop' else none, none)
      else
        (g, prop, prop?, some (openP (.resolutionChoice p (.chooseOption (.auguryType filtered)))
          s!"{pName} must choose which nonland card type to cast {face.name} as"))
  match earlyStopAug? with
  | some doneG => doneG
  | none =>
  let openP := openProposalWindowPrompt g prop? beginCastingLog?
  let ensureStored (g : Game) : Game :=
    if prop?.isSome then g.change (.proposedSpell (some prop)) else g
  let (g, prop, prop?, earlyStop2?) : Game × ProposedSpell × Option ProposedSpell × Option Game :=
    if !prop.additionalSacrificeAnnounced &&
        (match g.mandatorySacrificeSpecFor? spell face with
         | some (.count valExpr, _) => valExpr != .const 1
         | _ => false) then
      match g.mandatorySacrificeSpecFor? spell face with
      | some (.count valExpr, pred) =>
        let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
        let need := (EvalExpr.evalValue g env valExpr).toNat
        if need == 0 then
          let prop' := { prop with additionalSacrificeAnnounced := true }
          let g' :=
            if prop?.isSome then g
            else g.change (.proposal (.additionalSacrificeAnnounced true))
          (g', prop', if prop?.isSome then some prop' else none, none)
        else
          let cands :=
            ((g.permanentsOf p).filter fun perm =>
              perm.id != prop.spellId && !g.cantSacrificeObject p perm &&
                EvalExpr.evalObjectPred g env (.live perm) pred).map (·.id)
          if cands.size < need then
            (g, prop, prop?, some ((ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
              (extraLog := some s!"{pName} can't pay the mandatory sacrifice additional cost (CR 601.2b)")))
          else if cands.size == need then
            let prop' : ProposedSpell :=
              { prop with additionalSacrificeAnnounced := true, additionalSacrificeIds := cands }
            let g' :=
              if prop?.isSome then g
              else g.changes #[
                .proposal (.additionalSacrificeAnnounced true),
                .proposal (.additionalSacrificeIds cands)]
            let g' := (g'.record (GameEvent.announced g'.turnNumber prop.spellId (costs := cands.map .sacrifice))).logMsg
              s!"{pName} announces sacrificing {cands.size} permanent(s) as an additional cost"
            (g', prop', if prop?.isSome then some prop' else none, none)
          else
            (g, prop, prop?, some (openP
              (.resolutionChoice p (.chooseObjects {
                candidates := cands
                prompt := s!"sacrifice {need} permanent(s) as an additional cost"
                policy := .range need need false
                defaultPick := .first need
                action := .chooseAdditionalSacrifice prop.spellId
                liveZone? := some .battlefield }))
              s!"{pName} must choose {need} permanent(s) to sacrifice as an additional cost (CR 601.2b)"))
      | _ => (g, prop, prop?, none)
    else (g, prop, prop?, none)
  match earlyStop2? with
  | some doneG => doneG
  | none =>
  let openP := openProposalWindowPrompt g prop? beginCastingLog?
  let ensureStored (g : Game) : Game :=
    if prop?.isSome then g.change (.proposedSpell (some prop)) else g
  if !prop.additionalSacrificeAnnounced &&
      (match optionalSacrificeAnyPred? face with
       | some pred =>
         let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
         (g.permanentsOf p).any fun perm =>
           perm.id != prop.spellId && !g.cantSacrificeObject p perm &&
             EvalExpr.evalObjectPred g env (.live perm) pred
       | none => false) then
    let pred := (optionalSacrificeAnyPred? face).getD .anyObject
    let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
    let cands :=
      ((g.permanentsOf p).filter fun perm =>
        perm.id != prop.spellId && !g.cantSacrificeObject p perm &&
          EvalExpr.evalObjectPred g env (.live perm) pred).map (·.id)
    openP
      (.resolutionChoice p (.chooseObjects {
        candidates := cands
        prompt := "may sacrifice any number of artifacts and/or creatures as an additional cost"
        policy := .range 0 cands.size true
        defaultPick := .decline
        action := .chooseAdditionalSacrifice prop.spellId
        liveZone? := some .battlefield }))
      s!"{pName} may sacrifice any number of artifacts and/or creatures as an additional cost (CR 601.2b)"
  else if !prop.escalateAnnounced && (g.chosenModesOf spell).size > 1 &&
      (soleEscalateTapPred? (g.proposalEscalateCosts prop spell)).isSome then
    let extra := escalateExtraModes (g.chosenModesOf spell).size
    let tapPred := (soleEscalateTapPred? (g.proposalEscalateCosts prop spell)).getD .anyObject
    let env : EvalEnv := { controller := p, sourceId := some prop.spellId }
    let cands :=
      ((g.permanentsOf p).filter fun perm =>
        !perm.status.tapped && EvalExpr.evalObjectPred g env (.live perm) tapPred).map (·.id)
    if cands.size < extra then
      (ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
        (extraLog := some s!"{pName} can't pay the escalate cost (CR 702.120a)")
    else
      openP
        (.resolutionChoice p (.chooseObjects {
          candidates := cands
          prompt := s!"tap {extra} untapped creature(s) for escalate"
          policy := .range extra extra false
          defaultPick := .first extra
          action := .chooseEscalateTap prop.spellId
          liveZone? := some .battlefield
          requireUntapped := true
          autoResolveOnSingle := cands.size == extra }))
        s!"{pName} must tap {extra} untapped creature(s) for escalate (CR 702.120a)"
  else if !prop.escalateAnnounced && (g.chosenModesOf spell).size > 1 &&
      (soleEscalateDiscardPred? (g.proposalEscalateCosts prop spell)).isSome then
    let extra := escalateExtraModes (g.chosenModesOf spell).size
    let discPred? : Option ObjectPred :=
      (soleEscalateDiscardPred? (g.proposalEscalateCosts prop spell)).getD none
    let cands := g.discardableHandIdsMatching p discPred? (some prop.spellId)
    if cands.size < extra then
      (ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
        (extraLog := some s!"{pName} can't pay the escalate discard cost (CR 702.120a)")
    else
      openP
        (.resolutionChoice p (.chooseObjects {
          candidates := cands
          prompt := s!"discard {extra} card(s) for escalate"
          policy := .range extra extra false
          defaultPick := .last extra
          action := .chooseEscalateDiscard prop.spellId
          acceptDiscardAlias := true
          liveZone? := some .hand
          autoResolveOnSingle := cands.size == extra }))
        s!"{pName} must discard {extra} card(s) for escalate (CR 702.120a)"
  else if !prop.optionalBeholdAnnounced &&
      (match face.additionalCosts.findSome? fun ac =>
          if ac.optional && !ac.repeatable then
            ac.cost.items.findSome? fun it => (beholdCostItem? it).map fun (s, c, _) => (s, c)
          else none with
       | some (sub, cnt) => (g.beholdQualityCandidates p sub #[prop.spellId]).size ≥ cnt
       | none => false) then
    let sub :=
      (face.additionalCosts.findSome? fun ac =>
        if ac.optional && !ac.repeatable then
          ac.cost.items.findSome? fun it => (beholdCostItem? it).map (·.1)
        else none).getD .human
    openP (.resolutionChoice p (.chooseOption (.optionalBehold sub)))
      s!"{pName} may behold a {sub} as an additional cost (CR 601.2b)"
  else if !prop.optionalCollectEvidenceAnnounced &&
      (match face.additionalCosts.findSome? fun ac =>
          if ac.optional && !ac.repeatable then
            ac.cost.items.findSome? fun
              | .exile (.totalManaValueAtLeast (.const n)) _ _ true => some n.toNat
              | _ => none
          else none with
       | some minMv =>
         minMv == 0 ||
           g.costPicksPayable p (some prop.spellId)
             #[.custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat minMv)))
               .yourGraveyard (.filter (.isKind .card)) true)]
       | none => false) then
    let minMv :=
      (face.additionalCosts.findSome? fun ac =>
        if ac.optional && !ac.repeatable then
          ac.cost.items.findSome? fun
            | .exile (.totalManaValueAtLeast (.const n)) _ _ true => some n.toNat
            | _ => none
        else none).getD 0
    openP (.resolutionChoice p (.chooseOption (.optionalCollectEvidence minMv)))
      s!"{pName} may collect evidence {minMv} as an additional cost (CR 601.2b / 701.59)"
  else if !prop.optionalChooseTypeBeholdAnnounced &&
      (match face.additionalCosts.findSome? fun ac =>
          if ac.optional && !ac.repeatable then
            ac.cost.items.findSome? (fun | .chooseTypeAndBehold cnt => some cnt | _ => none)
          else none with
       | some cnt =>
         CardSubtype.allCreatureSubtypes.any fun sub =>
           (g.beholdQualityCandidates p sub #[prop.spellId] (creaturesOnly := true)).size ≥ cnt
       | none => false) then
    let cnt :=
      (face.additionalCosts.findSome? fun ac =>
        if ac.optional && !ac.repeatable then
          ac.cost.items.findSome? (fun | .chooseTypeAndBehold c => some c | _ => none)
        else none).getD 2
    openP (.resolutionChoice p (.chooseOption (.optionalChooseTypeBehold cnt)))
      s!"{pName} may choose a creature type and behold {cnt} creatures of that type (CR 601.2b)"
  else if !prop.kickerAnnounced && kwFace.kicker.isSome then
    openP (.chooseKicker p)
      s!"{pName} may kick the spell (CR 702.33 / 601.2b)"
  else if let some tag := nextRepeatableCostTag? kwFace prop then
    openP (.chooseRepeatableCost p tag)
      s!"{pName} may announce how many times to pay the additional cost (CR 601.2b)"
  else if let some (nextIdx, minPow, cands) :=
      (if prop.casualtyAnnounced then none
       else
         let powers := kwFace.keywords.filterMap fun | .counted .casualty n => some n | _ => none
         Id.run do
           for idx in [prop.casualtyPendingIdx : powers.size] do
             if let some mp := powers[idx]? then
               let cs := ((g.creaturesControlledBy p).filter fun perm =>
                 perm.id != prop.spellId &&
                   !prop.additionalSacrificeIds.contains perm.id &&
                   !prop.casualtySacrificeIds.contains perm.id &&
                   !g.cantSacrificeObject p perm &&
                   g.power perm ≥ Int.ofNat mp).map (·.id)
               if !cs.isEmpty then
                 return some (idx, mp, cs)
           return none) then
    let g := if nextIdx != prop.casualtyPendingIdx then g.changeProposal (.casualtyPendingIdx nextIdx) else g
    openProposalWindowPrompt g prop? beginCastingLog?
      (.resolutionChoice p (.chooseObjects {
        candidates := cands
        prompt := s!"may sacrifice a creature with power {minPow} or greater for casualty {minPow}, or decline"
        policy := .range 0 1 true
        defaultPick := .decline
        action := .chooseCasualtySacrifice prop.spellId minPow
        acceptSacrificeAlias := true
        liveZone? := some .battlefield }))
      s!"{pName} may sacrifice a creature with power {minPow} or greater for casualty {minPow} (CR 702.153a)"
  else if let some cands :=
      (if prop.bargainAnnounced || !kwFace.hasBargain then none
       else
         let excl := #[prop.spellId] ++ prop.additionalSacrificeIds ++ prop.casualtySacrificeIds
         let cs := g.bargainSacrificeCandidates p excl
         if cs.isEmpty then none
         else
           -- CR 702.166 / 601.2b–c / WOE ruling 140 (*Brave the Wilds*): cannot announce
           -- bargain if doing so enables a required target slot with no legal target.
           let bargainTargetsOk : Bool :=
             match face.spellEffect with
             | none => true
             | some eff =>
               let bargainedEff := applyCastContextTargetMods eff false false true
               let hasBargainOnly := bargainedEff != eff
               if !hasBargainOnly then true
               else
                 let tcs := g.evalLayer3 spell
                 let eff' := g.expandEachOpponentEffect p
                   (if tcs.isEmpty then bargainedEff else TextChange.applyEffect tcs bargainedEff)
                   (sourceId := some prop.spellId)
                 !eff'.requiresTarget || eff'.targets.allowsZero ||
                   g.effectHasEnoughTargets p eff' (some prop.spellId)
           if bargainTargetsOk then some cs else none) then
    openProposalWindowPrompt g prop? beginCastingLog?
      (.resolutionChoice p (.chooseObjects {
        candidates := cands
        prompt := "may sacrifice an artifact, enchantment, or token for bargain, or decline"
        policy := .range 0 1 true
        defaultPick := .decline
        action := .chooseBargainSacrifice prop.spellId
        acceptSacrificeAlias := true
        liveZone? := some .battlefield }))
      s!"{pName} may sacrifice an artifact, enchantment, or token for bargain (CR 702.166a)"
  else if let some (nextIdx, cands) :=
      (if prop.conspireAnnounced then none
       else
         let conspireCnt := (kwFace.keywords.filter (· == .simple (.mechanic .conspire))).size
         if prop.conspirePendingIdx ≥ conspireCnt then none
         else
           let spellCols := g.colors spell
           let cs := ((g.creaturesControlledBy p).filter fun perm =>
             perm.id != prop.spellId &&
               !perm.status.tapped &&
               !prop.additionalSacrificeIds.contains perm.id &&
               !prop.casualtySacrificeIds.contains perm.id &&
               !prop.escalateTapIds.contains perm.id &&
               !prop.conspireTapIds.contains perm.id &&
               Color.all.any fun c => spellCols.contains c && (g.colors perm).contains c).map (·.id)
           if cs.size ≥ 2 then some (prop.conspirePendingIdx, cs) else none) then
    let g := if nextIdx != prop.conspirePendingIdx then g.changeProposal (.conspirePendingIdx nextIdx) else g
    openProposalWindowPrompt g prop? beginCastingLog?
      (.resolutionChoice p (.chooseObjects {
        candidates := cands
        prompt := "may tap two untapped creatures you control that share a color with this spell for conspire, or decline"
        policy := .range 2 2 true
        defaultPick := .decline
        action := .chooseConspireTap prop.spellId
        liveZone? := some .battlefield
        requireUntapped := true }))
      s!"{pName} may tap two untapped creatures that share a color with {face.name} for conspire (CR 702.78a)"
  else if let some (offIdx, offOrigin, offCost) :=
      (if prop.offspringAnnounced then none
       else
         let offInsts := g.proposedSpellOffspringInstances prop spell
         offInsts[prop.offspringPendingIdx]?.map fun (orig, cs) =>
           (prop.offspringPendingIdx, orig, cs)) then
    openP (.resolutionChoice p (.chooseOption (.offspring offIdx offOrigin offCost)))
      s!"{pName} may pay offspring ({offCost.toNotation}) for {face.name} (CR 702.175a)"
  else if kwFace.hasGift && !prop.giftAnnounced then
    openP (.chooseGift p)
      s!"{pName} may promise a gift (CR 702.174)"
  else if kwFace.teamwork.isSome && !prop.teamworkAnnounced then
    openP (.chooseTeamwork p)
      s!"{pName} may pay a teamwork cost (CR 702.194)"
  else if !prop.spliceAnnounced &&
      (let spliceCands : Array (ObjectId × CostSpec) :=
        (g.discardableHandIds p).filterMap fun cid =>
          if cid == prop.spellId || prop.splicedCardIds.contains cid then none
          else
            match g.findObject? cid with
            | some c =>
              c.printed.keywords.findSome? fun
                | .splice sub cs =>
                  if g.hasSubtype spell sub && g.canPayLife p cs.payLife then some (cid, cs)
                  else none
                | .playtest (.spliceInstantOrSorcery cs) =>
                  if (g.hasType spell .instant || g.hasType spell .sorcery) && g.canPayLife p cs.payLife then some (cid, cs)
                  else none
                | _ => none
            | none => none
       !spliceCands.isEmpty) then
    let spliceCands : Array (ObjectId × CostSpec) :=
      (g.discardableHandIds p).filterMap fun cid =>
        if cid == prop.spellId || prop.splicedCardIds.contains cid then none
        else
          match g.findObject? cid with
          | some c =>
            c.printed.keywords.findSome? fun
              | .splice sub cs =>
                if g.hasSubtype spell sub && g.canPayLife p cs.payLife then some (cid, cs)
                else none
              | .playtest (.spliceInstantOrSorcery cs) =>
                if (g.hasType spell .instant || g.hasType spell .sorcery) && g.canPayLife p cs.payLife then some (cid, cs)
                else none
              | _ => none
          | none => none
    openP (.resolutionChoice p (.chooseOption (.spliceCards spliceCands prop.splicedCardIds)))
      s!"{pName} may splice a card from their hand onto {face.name} (CR 702.47a)"
  else if !prop.buybackAnnounced &&
      prop.buybackNextIdx < (g.proposalBuybackCosts prop spell).size then
    let bbOpts := g.proposalBuybackCosts prop spell
    let bbCost := bbOpts[prop.buybackNextIdx]?.getD CostSpec.empty
    openP (.resolutionChoice p (.chooseOption (.buyback bbCost)))
      s!"{pName} may pay buyback ({bbCost.toNotation}) for {face.name} (CR 702.27a)"
  else if r ≤ 4 && (g.chosenXOf? prop.spellId).isNone &&
      (prop.cost.containsX || prop.altCostSpec?.any CostSpec.containsX ||
        prop.buybackCostSpecs.any CostSpec.containsX) then
    let propLate := { prop with lateChooseX := true }
    let gLate := if prop?.isSome then g else g.changeProposal (.lateChooseX true)
    openProposalWindowPrompt gLate (if prop?.isSome then some propLate else none) beginCastingLog?
      (.chooseX p) s!"{pName} must choose a value for X (CR 107.3a / 601.2b)"
  else if g.proposedNeedsTarget prop then
    let zeroOk :=
      ((g.currentSpellEffect spell).map (·.allowsZeroTargets) |>.getD face.allowsZeroTargets) ||
      g.canSkipCurrentOptionalSlot spell
    let noLegal :=
      if g.isAura spell && (g.currentSpellEffect spell).isNone then
        (g.legalAuraTargetsOf p spell).isEmpty
      else
        (g.legalProposedTargets p spell).isEmpty ||
          (g.currentSpellEffect spell).any (fun eff =>
            eff.requiresTarget && !g.effectHasEnoughTargets p eff (some spell.id))
    let altCastTargetDrift :=
      prop.alternativeCost || prop.chosenAltCast.isSome ||
        (spellCleaveCost? kwFace).isSome || (spellOverloadCost? kwFace).isSome
    if (prop.resolutionCast || stage != .entry || altCastTargetDrift) &&
        prop.kind == .spell && noLegal && !zeroOk then
      (ensureStored g).reverseProposedSpellWith drain (resumeContinuation := true)
        (extraLog := some s!"{face.name} has no legal target and can't be cast")
    else
      let what :=
        if prop.chosenAltCast == some .mutate then "a non-Human creature with the same owner as this spell to mutate onto"
        else if g.isAura spell then "a target to enchant"
        else "a target"
      let (tPend, tMsg) := g.nextTargetPromptFor spell p what
      openP tPend tMsg
  else
    finalizeProposalPaymentWith g drain stage prop prop? drainResCast beginCastingLog?

/-- Single CR 601.2b–g proposal state machine replacing the duplicated stage ladders
across `CastSpell`, `ProposalResume`, `Decisions`, `PriorityActions`, and `Activation`. -/
def advanceProposalWindowWith (g : Game) (drain : TrampolineDrain) (stage : ProposalStage)
    (prop? : Option ProposedSpell := none)
    (drainResCast : Bool := true)
    (beginCastingLog? : Option String := none) : Game :=
  match prop? <|> g.proposedSpell with
  | none => g
  | some prop =>
    let p := prop.caster
    let pName := g.playerName p
    let r := stage.rank
    if prop.kind == .activatedAbility then
      let costHasX := prop.activation.any fun a => a.cost.items.any fun
        | .tapObjects (.count .chosenX) _ | .tapObjects (.countDistinctNames .chosenX) _
        | .untapObjects (.count .chosenX) _ | .untapObjects (.countDistinctNames .chosenX) _
        | .sacrifice (.count .chosenX) _ | .sacrifice (.countDistinctNames .chosenX) _
        | .exile (.count .chosenX) _ _ _ | .exile (.countDistinctNames .chosenX) _ _ _
        | .discard (.count .chosenX) _ | .discard (.countDistinctNames .chosenX) _
        | .putIntoGraveyard (.count .chosenX) _ _ | .putIntoGraveyard (.countDistinctNames .chosenX) _ _
        | .removeCounters (.count .chosenX) _ _ _ _ | .removeCounters (.countDistinctNames .chosenX) _ _ _ _ => true
        | .exile (.totalManaValueExact v _) _ _ _ => v.usesChosenX
        | _ => false
      let needsX := prop.loyaltyX || prop.removePlusOneX ||
        prop.activation.any (·.cost.removeOneOrMoreFilterPlusOne?.isSome) ||
        prop.cost.containsX || costHasX
      let needsMode := prop.activation.any (·.isModal)
      let needsTarget :=
        match prop.activation with
        | some ab =>
          !ab.isModal &&
            let eff := g.expandEachOpponentEffect p ab.effect (sourceId := prop.sourceId)
            let effSpec :=
              match g.findObject? prop.spellId with
              | some obj => g.targetSpecOf obj
              | none => eff.targets
            eff.requiresTarget && effSpec.maxTargetCount > 0 &&
              effSpec.dividedDamage?.all (fun (amt, _) => amt > 0)
        | none => g.proposedNeedsTarget prop
      let preUnattachCands? : Option (Array ObjectId) :=
        if prop.announcedUnattachId.isSome then none
        else
          match prop.activation, prop.sourceId with
          | some ab, some sid =>
            match ab.effect.targets.slots[0]? with
            | some sl =>
              if sl.division? == some (.damage, .objectStat .manaValue .costPaidObjects) then
                match ab.cost.items.findSome? (fun | .unattach _ pred .self => some pred | _ => none) with
                | some pred =>
                  let minT := sl.minCount
                  let env : EvalEnv := { controller := p, sourceId := some sid }
                  let cands := (g.permanentsOf p).filterMap fun eq =>
                    if eq.attachedTo == some sid && EvalExpr.evalObjectPred g env (.live eq) pred &&
                        g.objectManaValue eq ≥ minT then
                      some eq.id
                    else none
                  some cands
                | none => none
              else none
            | none => none
          | _, _ => none
      let equipFreeAltCosts? : Option (ManaCost × ManaCost × CostSpec) :=
        if r == 0 && !prop.altCostAnnounced then
          match prop.activation with
          | some ab =>
            let src := prop.sourceId.bind g.findObject?
            if g.hasFirstEquipFree p ab src then
              let normalCostRaw := g.activationManaCost p ab src (useFirstEquipFree := false)
              let normalCost := if normalCostRaw.symbols.isEmpty then ManaCost.zero else normalCostRaw
              let freeCostRaw := g.activationManaCost p ab src (useFirstEquipFree := true)
              let freeCost := if freeCostRaw.symbols.isEmpty then ManaCost.zero else freeCostRaw
              let hasNonManaCost := ab.cost.items.any fun | .mana _ => false | _ => true
              if freeCost != normalCost || hasNonManaCost then
                some (normalCost, freeCost, ab.cost)
              else none
            else none
          | none => none
        else none
      if let some (normalCost, freeCost, printedCost) := equipFreeAltCosts? then
        let printedStr := OptionChoiceKind.formatEquipCost normalCost printedCost
        openProposalWindowPrompt g prop? beginCastingLog?
          (.resolutionChoice p (.chooseOption (.equipFreeAlt normalCost freeCost printedCost)))
          s!"{pName} may pay {freeCost} (mode 0) rather than pay the equip cost {printedStr} (mode 1) (CR 118.9 / 601.2b)"
      else if r ≤ 1 && needsX then
        openProposalWindowPrompt g prop? beginCastingLog? (.chooseX p)
          s!"{pName} must choose a value for X (CR 107.3a / 601.2b)"
      else if r ≤ 2 && needsMode then
        openProposalWindowPrompt g prop? beginCastingLog? (.chooseMode p)
          s!"{pName} must choose a mode (CR 601.2b)"
      else if r ≤ 3 && preUnattachCands?.isSome then
        let cands := preUnattachCands?.getD #[]
        match cands with
        | #[] =>
          let gStored := if let some pr := prop? then g.change (.proposedSpell (some pr)) else g
          gStored.reverseProposedSpellWith drain (resumeContinuation := true)
            (extraLog := some s!"{pName} has no legal Equipment to unattach (CR 601.2b)")
        | #[onlyEqId] =>
          let prop' := { prop with announcedUnattachId := some onlyEqId }
          if needsTarget then
            let (tPend, tMsg) :=
              match g.findObject? prop.spellId with
              | some spObj => g.nextTargetPromptFor spObj p
              | none => (.chooseTargets p, s!"{pName} must choose a target (CR 601.2c)")
            openProposalWindowPrompt g (some prop') beginCastingLog? tPend tMsg
          else
            finalizeProposalPaymentWith g drain stage prop' (some prop') drainResCast beginCastingLog?
        | _ =>
          openProposalWindowPrompt g prop? beginCastingLog?
            (.resolutionChoice p (.chooseObjects {
              candidates := cands
              prompt := "choose an Equipment to unattach (CR 601.2b)"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .choosePreUnattach prop.spellId
              liveZone? := some .battlefield }))
            s!"{pName} must choose an Equipment to unattach (CR 601.2b)"
      else if r ≤ 4 && needsTarget then
        let (tPend, tMsg) :=
          match g.findObject? prop.spellId with
          | some spObj => g.nextTargetPromptFor spObj p
          | none => (.chooseTargets p, s!"{pName} must choose a target (CR 601.2c)")
        openProposalWindowPrompt g prop? beginCastingLog? tPend tMsg
      else
        finalizeProposalPaymentWith g drain stage prop prop? drainResCast beginCastingLog?
    else if stage == .afterTargets || stage == .afterPhyrexian then
      finalizeProposalPaymentWith g drain stage prop prop? drainResCast beginCastingLog?
    else
      match g.findObject? prop.spellId with
      | none =>
        if g.proposedNeedsTarget prop then
          openProposalWindowPrompt g prop? beginCastingLog? (.chooseTargets p)
            s!"{pName} must choose a target (CR 601.2c)"
        else
          finalizeProposalPaymentWith g drain stage prop prop? drainResCast beginCastingLog?
      | some spell =>
        advanceSpellProposalWindowWith g drain stage prop prop? drainResCast beginCastingLog? spell

/-- Continue after CR 601.2c: lock in target cost reductions, then open mana
abilities (601.2g) or finish paying costs. -/
def afterTargetsChosenWith (g : Game) (drain : TrampolineDrain) : Game :=
  g.advanceProposalWindowWith drain .afterTargets

/-- After CR 601.2b additional-cost or optional-cost announcement, continue
through remaining optional costs, targets (601.2c), or cost payment (601.2f–g). -/
def afterAdditionalCostAnnouncedWith (g : Game) (drain : TrampolineDrain) : Game :=
  g.advanceProposalWindowWith drain .afterAdditionalCost

/-- After modes are chosen: additional costs, optional/alternative costs, then
targets (CR 601.2b–c). -/
def afterModesChosenWith (g : Game) (drain : TrampolineDrain) (_p : PlayerId) : Game :=
  let g :=
    match g.proposedSpell with
    | some prop =>
      if prop.kind == ProposalKind.spell then
        match g.findObject? prop.spellId with
        | some spell =>
          let g :=
            let extra := escalateExtraModes (g.chosenModesOf spell).size
            if extra > 0 && !prop.escalateAnnounced && prop.escalateCostSpecs.isEmpty then
              let escSpecs := g.proposalEscalateCosts prop spell
              if escSpecs.isEmpty then g
              else
                let repSpecs := escalateRepeatedCostSpecs escSpecs extra
                let isLegacyPrompt :=
                  (soleEscalateTapPred? escSpecs).isSome || (soleEscalateDiscardPred? escSpecs).isSome
                let chosenX? := g.chosenXOf? prop.spellId
                let escLife := repSpecs.foldl (fun acc cs =>
                  acc + g.entwineLifeCost prop cs (chosenX? := chosenX?)) 0
                let escWbCap := repSpecs.foldl (fun acc cs =>
                  acc + g.entwineWaterbendCap prop cs (chosenX? := chosenX?)) 0
                let hasEscWb := escWbCap > 0 || repSpecs.any (·.waterbendExpr?.isSome)
                let pendingNonMana? :=
                  if isLegacyPrompt then none else pendingNonManaCostSpec? repSpecs
                let chgs : Array ProposalChange :=
                  #[ProposalChange.escalateCostSpecs repSpecs] ++
                  (if isLegacyPrompt then #[]
                   else #[ProposalChange.escalateAnnounced true, ProposalChange.escalatePendingCostSpec pendingNonMana?]) ++
                  (if escLife > 0 then
                    #[ProposalChange.payLife (prop.payLife + escLife),
                      ProposalChange.escalatePayLife (prop.escalatePayLife + escLife)]
                   else #[]) ++
                  (if hasEscWb then
                    #[ProposalChange.waterbendActive true,
                      ProposalChange.waterbendGenericCap (prop.waterbendGenericCap + escWbCap)]
                   else #[])
                g.changeProposals chgs
            else g
          match g.proposedSpell, g.findObject? prop.spellId with
          | some prop1, some spell1 =>
            let (_, newCost) := prop1.effectiveFaceAndCost g spell1
            if newCost != prop1.cost then g.changeProposal (.cost newCost) else g
          | _, _ => g
        | none => g
      else g
    | none => g
  g.advanceProposalWindowWith drain .afterModes

/-- Declarative specification for `Game.beginSpellProposalWith`, unifying normal
priority casts (`CastSpell.castSpell`), resolution casts (`castAsPartOfResolutionWith`),
and free-copy resolution casts (`ResolutionChoices.executeResolutionCast`). -/
structure SpellProposalSpec where
  caster : PlayerId
  card : GameObject
  origPerm : Option PlayPermission := none
  way : CastWay := .normal
  isCopy : Option Bool := none
  overridePrinted : Option CardDef := none
  adventurerCard : Option CardDef := none
  asBackFace : Bool := false
  moveCause : Option EventCause := some (.gameRule .spellCast)
  callerCheckpoint : Bool := false
  grantPriorityOnComplete : Bool := true
  resolutionCast : Bool := false
  resolutionIgnoreTiming : Bool := true
  allowFaceDown : Bool := true
  mustCastFaceDown : Bool := false
  allowConverted : Bool := true
  mustCastConverted : Bool := false
  freeCopiesBudget? : Option Nat := none
  resolutionOnlyExplicitPerm : Bool := false
  grantHasteWhileControlled : Bool := false
  grantCreatureHasteAndEndStepSacrifice : Bool := false
  permEntersTapped : Bool := false
  staticGrantHaste : Bool := false
  maxCastManaValue? : Option Nat := none
  isFlashbackCast : Bool := false
  hadFlashbackPerm : Bool := false
  isHarmonizeCast : Bool := false
  hadHarmonizePerm : Bool := false
  isJumpStartCast : Bool := false
  gyCastAnnounced : Bool := true
  gyCastOptions : Array GyCastOption := #[]
  flashbackCostAnnounced : Bool := true
  flashbackCostSpec? : Option CostSpec := none
  harmonizeCostAnnounced : Bool := true
  harmonizeCostSpec? : Option CostSpec := none
  flashExtraCost? : Option CostSpec := none
  flashSacrificeAtCleanup : Bool := false
  offeringRequiredForFlash : Bool := false
  chosenAltCast : Option AlternativeCastChoice := none
  altCostAnnounced : Bool := false
  altCostSpec? : Option CostSpec := none
  madnessCast : Bool := false
  exileInstantSorceryInstead : Bool := false
  fromTop : Bool := false
  sneakAttacker : Option ObjectId := none
  sneakCost : Option ManaCost := none
  sneakCostAnnounced : Bool := true
  sneakCostOptions : Array ManaCost := #[]
  beamMeUpCreature : Option ObjectId := none
  beamMeUpCost : Option ManaCost := none
  needsDiscardCard : Bool := false
  needsJumpStartDiscard : Bool := false
  discardCardPred? : Option ObjectPred := none
  staticGyOnceSourceId? : Option ObjectId := none
  grantDieExileGainLife? : Option Nat := none
  staticEnterCounter? : Option CounterKind := none
  staticEnterAddSubtype? : Option CardSubtype := none
  consumedGyRuleEffectId? : Option EffectId := none
  gyCastChoseNormalStatic : Bool := false
  muldrothaSlot? : Option (ObjectId × CardType) := none
  muldrothaSlotAnnounced : Bool := true
  muldrothaCandidates : Array (ObjectId × CardType) := #[]
  alternativeCost : Bool := false
  unprototypedCard : Option CardDef := none
  asPrototyped : Bool := false
  payLifeWhenPerm : Bool := true
  extraChanges : Array EngineChange := #[]
  castLog? : Option String := none
  beginCastingLog? : Option String := none
  drainResCast : Bool := false

/-- Move `spec.card` onto the stack inside a `.proposalScope`, compute its initial
CR 601.2f cost and `ProposedSpell`, and enter `Game.advanceProposalWindowWith drain .entry`. -/
def beginSpellProposalWith (g : Game) (drain : TrampolineDrain) (spec : SpellProposalSpec) : Except String (Game × ObjectId) := do
  let p := spec.caster
  let original := spec.card
  let origSnap := g.snapshot original
  let fromGy := original.zone == .graveyard original.owner
  let g :=
    if spec.callerCheckpoint && g.hasProposalScope then g
    else g.pushProposalScope p (.spell spec.grantPriorityOnComplete)
  let prevBase := g.taskInsertBase
  let run (g : Game) : Except String (Game × ObjectId) := do
    let (g, newId) := g.move original.id .stack (some p) (verb := some .cast) (actor := some p)
      (isCopy := spec.isCopy)
      (overridePrinted := spec.overridePrinted)
      (adventurerCard := spec.adventurerCard)
      (nightBack := spec.asBackFace)
      (cause := spec.moveCause)
    let some spellObj := (g.findObject? newId).filter (·.zone == .stack)
      | throw s!"{original.printed.name} cannot be moved to the stack"
    let g :=
      match spec.unprototypedCard with
      | some origCard => g.changeObject newId (.unprototypedCard (some origCard))
      | none => g
    let g :=
      if spec.chosenAltCast == some .bestow then
        g.changeObject newId (.bestowed true)
      else g
    let g :=
      if spec.hadFlashbackPerm && spec.isFlashbackCast then
        g.createEffect (.flashbackUntilEot newId spec.flashbackCostSpec?) (cause := some (.gameRule .spellCast))
      else g
    let g :=
      if spec.hadHarmonizePerm && spec.isHarmonizeCast then
        g.createEffect (.harmonizeUntilEot newId) (cause := some (.gameRule .spellCast))
      else g
    let g :=
      if spec.exileInstantSorceryInstead && fromGy then
        g.createEffect (.exileInstantSorceryInstead newId)
      else g
    let g :=
      if spec.origPerm.any (·.bottomOfLibraryOnGraveyard) then
        g.createEffect (.replacement {
          id := { kind := .bottomOfLibraryInsteadOfGraveyard, object := some newId }
          source := some newId
          kind := .bottomOfLibraryInsteadOfGraveyard newId
        } (.whileInZone newId .stack)) (cause := spec.moveCause)
      else g
    let g :=
      if !spec.resolutionCast then
        match spec.origPerm.bind (·.prepareSource) with
        | some src =>
          match g.findObject? src with
          | some perm =>
            let permName := g.name perm
            (g.record (GameEvent.designation g.turnNumber (g.snapshot perm) .prepared false
              (cause := .gameRule .spellCast))).logMsg
              s!"{permName} is no longer prepared"
          | none => g
        | none => g
      else g
    let g := if spec.fromTop then g.change (.castingFromTop true) else g
    let g := g.putStackEntry p newId
    let g := g.record (GameEvent.proposed g.turnNumber newId p original.zone spec.way)
    let g :=
      if spec.isFlashbackCast && spec.way != .alternative "flashback" then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.flashback]))
      else if spec.isHarmonizeCast && spec.way != .alternative "harmonize" then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.harmonize]))
      else if spec.chosenAltCast == some .escape && spec.way != .alternative "escape" then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.escape]))
      else if spec.chosenAltCast == some .warp && spec.way != .alternative "warp" then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.warp]))
      else if spec.chosenAltCast == some .bestow then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.bestow]))
      else if spec.chosenAltCast == some .mutate then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.mutate]))
      else g
    let g :=
      if spec.isJumpStartCast then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.jumpStart]))
      else g
    let g :=
      if spec.flashSacrificeAtCleanup then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.flashSacrificeAtCleanup]))
      else g
    let g :=
      if spec.madnessCast then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.madness]))
      else g
    let g :=
      if original.zone == .exile && original.status.foretoldTurn.isSome &&
          spec.way != .alternative "foretell" then
        g.record (GameEvent.announced g.turnNumber newId (costs := #[.foretell]))
      else g
    let g := if spec.extraChanges.isEmpty then g else g.changes spec.extraChanges
    let g := match spec.castLog? with | some l => g.logMsg l | none => g
    let spellObj := (g.findObject? newId).getD spellObj
    let stackFace := g.baseCard spellObj
    let preSpell := { spellObj with
      id := original.id
      zone := original.zone
      exiledBy := original.exiledBy
      controller := some p }
    let (costFace, hasExplicitAlt, fbFlag, harmFlag) : CardDef × Bool × Bool × Bool :=
      match spec.sneakCost, spec.beamMeUpCost, spec.flashbackCostSpec?, spec.harmonizeCostSpec?, spec.altCostSpec? with
      | some c, _, _, _, _ => ({ stackFace with manaCost := c }, true, spec.isFlashbackCast, false)
      | _, some c, _, _, _ => ({ stackFace with manaCost := c }, true, false, false)
      | none, none, some fbCs, _, _ => ({ stackFace with manaCost := fbCs.mana }, true, false, false)
      | none, none, none, some hCs, _ => ({ stackFace with manaCost := hCs.mana }, true, false, false)
      | none, none, none, none, some altCs => ({ stackFace with manaCost := altCs.mana }, true, false, false)
      | none, none, none, none, none => (stackFace, spec.isHarmonizeCast, spec.isFlashbackCast, spec.isHarmonizeCast)
    let mandWbExpr? := spellMandatoryWaterbendExpr? stackFace
    let mandWbMana : ManaCost :=
      match mandWbExpr? with
      | some (.const n) => if n > 0 then ManaCost.ofGeneric n.toNat else ManaCost.empty
      | some .chosenX => { symbols := #[.x] }
      | _ => ManaCost.empty
    let permWbMv := spec.origPerm.any (·.waterbendManaValue)
    let wbActive := permWbMv || mandWbExpr?.isSome
    let permWbCap := if permWbMv then g.actualCastManaValue original stackFace else 0
    let mandWbCap :=
      match mandWbExpr? with
      | some (.const n) => n.toNat
      | _ => 0
    let cost := g.playManaCost preSpell costFace mandWbMana
      (origPerm := spec.origPerm)
      (flashback := some fbFlag)
      (explicitAltCost := hasExplicitAlt)
      (useImplicitPermissions := false)
      (harmonize := some harmFlag)
    let lifeInstead :=
      if spec.payLifeWhenPerm && spec.origPerm.any (·.payLifeEqualManaValue) then
        g.objectManaValue spellObj
      else
        ((((spec.altCostSpec?.map (·.payLife)) <|> (spec.flashbackCostSpec?.map (·.payLife))) <|>
          (spec.harmonizeCostSpec?.map (·.payLife))) <|>
          (spec.origPerm.bind (·.foretellCost?) |>.map (·.payLife))).getD 0 +
          (spec.flashExtraCost?.map (·.payLife)).getD 0
    let needsSacrifice := (g.mandatorySacrificeFilterFor? spellObj stackFace).isSome
    let mandBehold? : Option (CardSubtype × Nat × Bool) :=
      (spec.flashExtraCost?.bind fun fc =>
        fc.items.findSome? fun | .behold s c ex => some (s, c, ex) | _ => none) <|>
      (spec.flashbackCostSpec?.bind fun fbCs =>
        fbCs.items.findSome? fun | .behold s c ex => some (s, c, ex) | _ => none) <|>
      (spec.harmonizeCostSpec?.bind fun hCs =>
        hCs.items.findSome? fun | .behold s c ex => some (s, c, ex) | _ => none) <|>
      (stackFace.additionalCosts.findSome? fun ac =>
        if !ac.optional && !ac.repeatable then
          ac.cost.items.findSome? beholdCostItem?
        else none)
    let mandBlightAmt : Nat :=
      (stackFace.additionalCosts.findSome? fun ac =>
        if !ac.optional && !ac.repeatable then
          ac.cost.items.findSome? fun
            | .blight amtExpr =>
              if amtExpr == .chosenX then none
              else some (EvalExpr.evalValue g { controller := p, sourceId := some newId } amtExpr).toNat
            | _ => none
        else none).getD 0
    let mandDiscard? : Option (Option ObjectPred) :=
      (g.additionalCostsFor spellObj stackFace).findSome? fun ac =>
        if !ac.optional && !ac.repeatable then
          ac.cost.items.findSome? fun
            | .discard (.exact 1) .hand => some none
            | .discard (.exact 1) (.matching pred) => some (some pred)
            | _ => none
        else none
    let needsDiscardCard := spec.needsDiscardCard || mandDiscard?.isSome
    let discardCardPred? := spec.discardCardPred? <|> mandDiscard?.join
    let (augurySlot?, augurySlotAnnounced, auguryCandidates) :
        Option ObjectId × Bool × Array (ObjectId × CardType) :=
      match spec.origPerm.bind (·.onePerNonlandCardTypeGroup?) with
      | none => (none, true, #[])
      | some base =>
        let openSlots : Array (ObjectId × CardType) :=
          (g.types spellObj).foldl (fun acc ct =>
            let sid : ObjectId := ⟨base + Game.cardTypeSlotOffset ct⟩
            if ct != .land && !g.optionalOnceUsedThisTurn sid && !acc.any (·.2 == ct) then
              acc.push (sid, ct)
            else acc) #[]
        if openSlots.isEmpty then (none, true, #[])
        else if h1 : openSlots.size = 1 then (some (openSlots[0]'(by omega)).1, true, #[])
        else (none, false, openSlots)
    let prop : ProposedSpell := {
      caster := p
      cost
      spellId := newId
      original
      originalSnapshot := origSnap
      origPerm := spec.origPerm
      needsSacrificeOther := needsSacrifice
      needsDiscardCard
      needsJumpStartDiscard := spec.needsJumpStartDiscard
      discardCardPred?
      needsBehold := mandBehold?.map (·.1)
      needsBeholdCount := (mandBehold?.map (·.2.1)).getD 1
      needsBeholdExile := (mandBehold?.map (·.2.2)).getD false
      needsBlight := mandBlightAmt
      staticGyOnceSourceId? := spec.staticGyOnceSourceId?.orElse fun _ => spec.origPerm.bind (·.onceSourceId?)
      grantDieExileGainLife? := spec.grantDieExileGainLife?
      staticEnterCounter? := spec.staticEnterCounter?.orElse fun _ => spec.origPerm.bind (·.enterCounter?)
      staticEnterAddSubtype? := spec.staticEnterAddSubtype?
      consumedGyRuleEffectId? := spec.consumedGyRuleEffectId?
      gyCastChoseNormalStatic := spec.gyCastChoseNormalStatic
      muldrothaSlot? := spec.muldrothaSlot?
      muldrothaSlotAnnounced := spec.muldrothaSlotAnnounced
      muldrothaCandidates := spec.muldrothaCandidates
      augurySlot?
      augurySlotAnnounced
      auguryCandidates
      chosenAltCast := spec.chosenAltCast
      altCostAnnounced := spec.altCostAnnounced
      altCostSpec? := spec.altCostSpec?
      madnessCast := spec.madnessCast
      bestowAnnounced := spec.chosenAltCast == some .bestow
      mutateAnnounced := spec.chosenAltCast == some .mutate
      mutateCost? := if spec.chosenAltCast == some .mutate then spec.altCostSpec? else none
      warpAnnounced := spec.chosenAltCast == some .warp
      warpCost? := if spec.chosenAltCast == some .warp then spec.altCostSpec? else none
      blitzAnnounced := spec.chosenAltCast == some .blitz
      blitzCost? := if spec.chosenAltCast == some .blitz then spec.altCostSpec? else none
      gyCastAnnounced := spec.gyCastAnnounced
      gyCastOptions := spec.gyCastOptions
      hadFlashbackPerm := spec.hadFlashbackPerm
      flashbackCostAnnounced := !spec.isFlashbackCast || spec.flashbackCostAnnounced
      flashbackCostSpec? := spec.flashbackCostSpec?
      hadHarmonizePerm := spec.hadHarmonizePerm
      harmonizeCostAnnounced := !spec.isHarmonizeCast || spec.harmonizeCostAnnounced
      harmonizeCostSpec? := spec.harmonizeCostSpec?
      flashExtraCost? := spec.flashExtraCost?
      offeringRequiredForFlash := spec.offeringRequiredForFlash
      payLife := lifeInstead
      sneakAttacker := spec.sneakAttacker
      sneakCost? := spec.sneakCost
      sneakCostAnnounced := spec.sneakCostAnnounced
      sneakCostOptions := spec.sneakCostOptions
      beamMeUpCreature := spec.beamMeUpCreature
      alternativeCost := spec.alternativeCost
      asPrototyped := spec.asPrototyped
      resolutionCast := spec.resolutionCast
      resolutionIgnoreTiming := spec.resolutionIgnoreTiming
      allowFaceDown := spec.allowFaceDown
      mustCastFaceDown := spec.mustCastFaceDown
      allowConverted := spec.allowConverted
      mustCastConverted := spec.mustCastConverted
      freeCopiesBudget? := spec.freeCopiesBudget?
      resolutionOnlyExplicitPerm := spec.resolutionOnlyExplicitPerm
      grantHasteWhileControlled := spec.grantHasteWhileControlled
      grantCreatureHasteAndEndStepSacrifice := spec.grantCreatureHasteAndEndStepSacrifice
      permEntersTapped := spec.permEntersTapped
      staticGrantHaste := spec.staticGrantHaste
      maxCastManaValue? := spec.maxCastManaValue?
      waterbendActive := wbActive
      waterbendGenericCap := permWbCap + mandWbCap
    }
    let g' := g.advanceProposalWindowWith drain .entry (prop? := some prop)
      (drainResCast := spec.drainResCast)
      (beginCastingLog? := spec.beginCastingLog?)
    return (g', newId)
  let (g1, newId) ← run { g with taskInsertBase := prevBase.orElse (fun _ => some g.tasks.size) }
  return ({ g1 with taskInsertBase := prevBase.map (min · g1.tasks.size) }, newId)

@[noinline] private def checkCastAsPartOfResolution (g : Game) (p : PlayerId) (id : ObjectId)
    (ignoreTiming withoutManaCost : Bool) (maxManaValue? : Option Nat)
    (onlyExplicitPerm payLifeInsteadOfMana : Bool) (asBackFace : Bool := false)
    (asAdventure : Bool := false) (asOmen : Bool := false) (castTransformed : Bool := false)
    (allowFaceDown : Bool := true) (asPrototyped : Bool := false)
    (mustCastFaceDown : Bool := false) (asSplitRight : Bool := false) :
    Except String (GameObject × CardDef × Option PlayPermission) := do
  let some o := g.findObject? id | throw "There is no card to cast"
  if !isCastableObject o && !(o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield) then
    throw s!"{g.name o} can't be cast"
  let bc := g.playBaseCard o
  let evalO := unmaskExiledForPlay o
  let oName := bc.name
  let isSplitCast :=
    asSplitRight || (!castTransformed && !asBackFace && !asAdventure && !asOmen && !asPrototyped && bc.isSplitCard)
  let rawFace ←
    if castTransformed then
      match g.transformedBackFaceCardDef? o with
      | some bf => pure bf
      | none => throw s!"{oName} has no castable transformed back face"
    else if asBackFace then
      match g.modalBackFaceCardDef? o with
      | some bf => pure bf
      | none => throw s!"{oName} has no modal back face to cast"
    else if asAdventure then
      match bc.adventure with
      | some adv => pure adv.toCardDef
      | none => throw s!"{oName} has no Adventure to cast"
    else if asOmen then
      match bc.omenFace with
      | some om => pure om.toCardDef
      | none => throw s!"{oName} has no Omen to cast"
    else if asPrototyped then
      match bc.prototypeSpec? with
      | some (mc, pw, tw) => pure (bc.prototypedCardDef mc pw tw)
      | none => throw s!"{oName} does not have prototype (CR 702.160a)"
    else if asSplitRight then
      match bc.rightSplitCardDef? with
      | some rf => pure rf
      | none => throw s!"{oName} is not a split card (CR 709)"
    else if bc.isSplitCard then
      pure bc.leftSplitCardDef
    else
      pure bc
  let kwFace := { rawFace with keywords := if asBackFace || asAdventure || asOmen || asPrototyped || isSplitCast then rawFace.keywords else g.currentKeywords evalO }
  let perms := g.playPermissionsFor p o
  let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
  let hasNonPayLifePerm :=
    perms.any (fun pm => !pm.payLifeEqualManaValue) ||
      (o.zone == .exile && g.mayCastExiledBySource p o)
  let rawPerm :=
    if withoutManaCost then none
    else g.paidResolutionOrigPerm? p o ignoreTiming (face? := some rawFace)
  let enforceExistingPerm := onlyExplicitPerm || o.isCopy
  let payLifeUnpayable :=
    !withoutManaCost && !g.canPayLife p (g.faceManaValue o (some rawFace)) &&
      (payLifeInsteadOfMana ||
        (enforceExistingPerm && rawPerm.isNone && hasPayLifePerm && !hasNonPayLifePerm))
  let forcedPerm :=
    withoutManaCost || payLifeInsteadOfMana ||
      (enforceExistingPerm && hasPayLifePerm && !hasNonPayLifePerm) ||
      rawPerm.any (fun pm =>
        pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome ||
          pm.waterbendManaValue || pm.altCost?.isSome)
  let hasZonePerms :=
    !perms.isEmpty || (o.zone == .exile && g.mayCastExiledBySource p o)
  let cleanPerms :=
    (g.allPlayPermissionsFor p o).filter PlayPermission.isCleanAlt ++
    (if !withoutManaCost then #[{ player := p, ignoreTiming := ignoreTiming }] else #[])
  let morphTimingOk :=
    !g.castSpellsOnlyAsSorcery p &&
      (ignoreTiming ||
        (if hasZonePerms then
          cleanPerms.any (fun pm => pm.ignoreTiming || g.timingAllowsCast p morphSpellFace (ignorePending := true) (card? := some o))
         else
          g.timingAllowsCast p morphSpellFace (ignorePending := true) (card? := some o)))
  let canMorph :=
    !asBackFace && !asAdventure && !asOmen && !asSplitRight && !forcedPerm && allowFaceDown && kwFace.morphCost?.isSome &&
      g.canPlayFaceDownFromOrigin p o (resolutionCast := !onlyExplicitPerm) &&
      !g.spellNameForbidden "" &&
      (g.spellCastRuleForbiddenError? p o (morphCharacteristicFace kwFace.disguiseCost?.isSome)).isNone &&
      morphTimingOk
  let canMtmte :=
    !asBackFace && !castTransformed && !asAdventure && !asOmen && !asSplitRight && !forcedPerm &&
      kwFace.moreThanMeetsTheEyeCost?.isSome &&
      match g.transformedBackFaceCardDef? o with
      | none => false
      | some backFace =>
        let mtmteTimingOk :=
          !g.castSpellsOnlyAsSorcery p &&
            (ignoreTiming ||
              (if hasZonePerms then
                cleanPerms.any (fun pm => pm.ignoreTiming || g.timingAllowsCast p backFace (ignorePending := true) (card? := some o))
               else
                g.timingAllowsCast p backFace (ignorePending := true) (card? := some o)))
        g.canPlayConvertedFromOrigin p o backFace (resolutionCast := !onlyExplicitPerm) &&
          !g.spellNameForbidden backFace.name &&
          (g.spellCastRuleForbiddenError? p o backFace).isNone &&
          (g.castRestrictionError? p o.id backFace).isNone &&
          (g.mandatorySacrificeError? p o.id backFace).isNone &&
          (spellMoreThanMeetsTheEyeCosts kwFace).any (fun cs => g.canPayStaticAltCostNonMana p o.id cs) &&
          mtmteTimingOk
  let frontTimingOk :=
    !g.castSpellsOnlyAsSorcery p &&
      (ignoreTiming || rawPerm.any (·.ignoreTiming) ||
        g.timingAllowsCast p rawFace (ignorePending := true) (card? := some o))
  let faceIsLand := if asBackFace || asAdventure || asOmen || isSplitCast then rawFace.isLand else g.isLand evalO
  let frontLegalExceptTiming :=
    !faceIsLand && !g.spellNameForbidden rawFace.name && g.graveyardCastThresholdMet p o.id rawFace
  if g.cantCastSpellsThisTurn p then
    throw "You can't cast spells this turn (CR 101.2)"
  if g.castSpellsOnlyAsSorcery p then
    throw s!"{g.playerName p} can cast spells only any time they could cast a sorcery"
  if g.cantCastCardFromZone p evalO then
    throw "You can't cast spells from that zone (CR 101.2)"
  if g.splitSecondOnStack then
    throw s!"{g.name o} can't be cast while a spell with split second is on the stack (ruling 839)"
  if g.combatLocksNonManaAbilities then
    throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
  if g.opponentsCantCastOnActiveTurn p then
    throw "Opponents can't cast spells during that player's turn"
  if mustCastFaceDown && !canMorph then
    throw s!"{rawFace.name} can only be cast face down this way"
  if !mustCastFaceDown && !canMtmte then
    if let some err := g.spellCastRuleForbiddenError? p o rawFace then
      throw err
  if payLifeUnpayable then
    throw s!"{g.playerName p} can't pay {g.faceManaValue o (some rawFace)} life to cast {rawFace.name} (CR 119.4)"
  if faceIsLand && !canMorph && !canMtmte then
    throw s!"{rawFace.name} can't be cast"
  if !canMorph && !canMtmte && maxManaValue?.any (fun mx => g.actualCastManaValue o rawFace > mx) then
    throw s!"{rawFace.name}'s mana value exceeds {maxManaValue?.getD 0} (CR 701.57a)"
  if !canMorph && !canMtmte && g.spellNameForbidden rawFace.name then
    throw s!"Spells named {rawFace.name} can't be cast"
  if !canMorph && !canMtmte && !g.graveyardCastThresholdMet p o.id rawFace then
    throw s!"{rawFace.name} cannot be cast right now"
  if !(if frontLegalExceptTiming && !mustCastFaceDown then frontTimingOk || canMorph || canMtmte else canMorph || canMtmte) then
    throw s!"{rawFace.name} cannot be cast now (timing)"
  return (o, rawFace, rawPerm)

@[noinline] private def computeResolutionCastPermAndWay (g : Game) (p : PlayerId)
    (o : GameObject) (rawFace : CardDef) (rawPerm : Option PlayPermission)
    (ignoreTiming withoutManaCost payLifeInsteadOfMana anyMana : Bool)
    (extraGenericCost : Nat) (extraCostSpec? : Option CostSpec) (altCostSpec? : Option CostSpec)
    (madnessCast : Bool := false) :
    Option PlayPermission × CastWay × Bool :=
  let freePerm? : Option PlayPermission :=
    (g.paidResolutionOrigPerm? p o ignoreTiming (face? := some rawFace)).filter (·.withoutManaCost)
  let origPerm : Option PlayPermission :=
    if withoutManaCost then
      let basePm :=
        match freePerm? with
        | some pm =>
          { pm with
            withoutManaCost := true
            payLifeEqualManaValue := false
            ignoreTiming := pm.ignoreTiming || ignoreTiming }
        | none =>
          { player := p, withoutManaCost := true, ignoreTiming := ignoreTiming }
      some { basePm with
        anyMana := basePm.anyMana || anyMana
        extraGenericCost := basePm.extraGenericCost + extraGenericCost
        extraCost? := extraCostSpec?.orElse (fun _ => basePm.extraCost?) }
    else
      let basePm := rawPerm.getD { player := p, ignoreTiming := ignoreTiming }
      some { basePm with
        payLifeEqualManaValue := basePm.payLifeEqualManaValue || payLifeInsteadOfMana
        anyMana := basePm.anyMana || anyMana
        extraGenericCost := basePm.extraGenericCost + extraGenericCost
        extraCost? := extraCostSpec?.orElse (fun _ => basePm.extraCost?) }
  let altCostUsed :=
    withoutManaCost || altCostSpec?.isSome ||
      origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue)
  let way : CastWay :=
    if withoutManaCost then .alternative "withoutManaCost"
    else if madnessCast then .alternative "madness"
    else if altCostSpec?.isSome then .alternative "miracle"
    else if origPerm.any (·.payLifeEqualManaValue) then .alternative "pay life"
    else if rawPerm.isSome then .alternative "permission"
    else .normal
  (origPerm, way, altCostUsed)

/-- Put a card onto the stack as an ability is resolving. Timing may be
ignored. The permission does not last after this ability finishes.
An Aura still announces a target to enchant (CR 601.2c / 303.4). -/
def castAsPartOfResolutionWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (id : ObjectId)
    (ignoreTiming := true) (withoutManaCost := true)
    (exileInstantSorceryInstead := false) (callerCheckpoint := false)
    (maxManaValue? : Option Nat := none) (onlyExplicitPerm : Bool := false)
    (grantHasteWhileControlled : Bool := false)
    (payLifeInsteadOfMana : Bool := false) (anyMana : Bool := false)
    (extraGenericCost : Nat := 0) (extraCostSpec? : Option CostSpec := none) (altCostSpec? : Option CostSpec := none)
    (grantCreatureHasteAndEndStepSacrifice : Bool := false)
    (asBackFace : Bool := false) (asAdventure : Bool := false) (asOmen : Bool := false)
    (castTransformed : Bool := false)
    (allowFaceDown : Bool := true) (asPrototyped : Bool := false)
    (bottomOfLibraryOnGraveyard : Bool := false)
    (madnessCast : Bool := false) (mustCastFaceDown : Bool := false)
    (asSplitRight : Bool := false) : Game :=
  let clearCkpt (g : Game) : Game :=
    if g.hasProposalScope then g.change .clearProposalScope else g
  let effBackFace := asBackFace || castTransformed
  match checkCastAsPartOfResolution g p id ignoreTiming withoutManaCost
      maxManaValue? onlyExplicitPerm payLifeInsteadOfMana (asBackFace := effBackFace)
      (asAdventure := asAdventure) (asOmen := asOmen)
      (castTransformed := castTransformed) (allowFaceDown := allowFaceDown) (asPrototyped := asPrototyped)
      (mustCastFaceDown := mustCastFaceDown) (asSplitRight := asSplitRight) with
  | .error msg => (clearCkpt g).logMsg msg
  | .ok (o, rawFace, rawPerm) =>
    let isSplitCast :=
      asSplitRight || (!effBackFace && !asAdventure && !asOmen && !asPrototyped && (g.playBaseCard o).isSplitCard)
    let name := if effBackFace || asAdventure || asOmen || asPrototyped || isSplitCast || isFaceDownExiled o then rawFace.name else g.name o
    let (origPerm, way, altCostUsed) :=
      computeResolutionCastPermAndWay g p o rawFace rawPerm
        ignoreTiming withoutManaCost payLifeInsteadOfMana anyMana extraGenericCost extraCostSpec? altCostSpec? madnessCast
    let origPerm :=
      if bottomOfLibraryOnGraveyard then
        some { origPerm.getD { player := p, ignoreTiming } with bottomOfLibraryOnGraveyard := true }
      else origPerm
    match g.beginSpellProposalWith drain {
      caster := p
      card := o
      origPerm
      way
      isCopy := some o.isCopy
      overridePrinted := if effBackFace || asAdventure || asOmen || asPrototyped || isSplitCast then some rawFace else none
      adventurerCard := if asAdventure || asOmen || isSplitCast then some o.printed else none
      asBackFace := effBackFace
      unprototypedCard := if asPrototyped then some (g.baseCard o) else none
      asPrototyped
      moveCause := none
      callerCheckpoint
      grantPriorityOnComplete := false
      resolutionCast := true
      resolutionIgnoreTiming := ignoreTiming
      allowFaceDown
      mustCastFaceDown
      resolutionOnlyExplicitPerm := onlyExplicitPerm
      grantHasteWhileControlled
      grantCreatureHasteAndEndStepSacrifice
      maxCastManaValue? := maxManaValue?
      isFlashbackCast := false
      altCostAnnounced := altCostSpec?.isSome
      altCostSpec?
      madnessCast
      exileInstantSorceryInstead
      alternativeCost := altCostUsed
      payLifeWhenPerm := !withoutManaCost && altCostSpec?.isNone
      castLog? := some s!"{g.playerName p} casts {name} as the ability resolves"
      drainResCast := false
    } with
    | .ok (g', _) => g'
    | .error _ => (clearCkpt g).logMsg s!"{name} cannot be moved to the stack"

/-- Finish an in-game `--norandom` result: drain active tasks on the trampoline
and complete active resolutions once idle. -/
def finishHostRandomWith (g : Game) (drain : TrampolineDrain) : Game :=
  if g.over then g.completeActiveResolutions
  else if !g.openingHandsPending && !g.players.isEmpty &&
      g.afterRandom == .none && g.pendingRandom?.isNone then
    let g := drain (g.ensureControlOwner g.activePlayer) 0
    if g.over || (g.pending == .none && g.afterRandom == .none) then
      g.completeActiveResolutions
    else g
  else g

/-- Execute an in-game `AfterRandom` continuation (used by `finishAfterRandomWith`
and `PostStep.runAfterRandom`). -/
def runInGameAfterRandomWith (g : Game) (drain : TrampolineDrain) (after : AfterRandom)
    (guardDeparted : Bool := false) : Game :=
  match after with
  | .none => g
  | .gainLife p n => if guardDeparted && !g.stillInGame p then g else g.gainLife p n
  | .putOnTop p ids => g.putIdsOnTop p ids
  | .continueInterpreter _ =>
    -- If the topmost task is an interpreter frame waiting on `afterRandomObject`,
    -- step it immediately so synchronous callers (`autoResolveSingleChooseObjectWith`)
    -- observe the effect; otherwise the enclosing trampoline will step it once idle.
    match g.tasks.back? with
    | some (.interp st) =>
      if st.stack.back?.any (fun | .afterRandomObject .. => true | _ => false) then
        drain g (g.tasks.size - 1)
      else g
    | _ => g
  | .chooseRandomTriggerMode p tid idx? eligible =>
    match idx?, g.findObject? tid with
    | some rawIdx, some trigObj =>
      let idx := if !eligible.isEmpty then (eligible[rawIdx]?).getD rawIdx else rawIdx
      let g := g.record (GameEvent.announced g.turnNumber tid (modes := #[idx]))
      let modes := g.triggerModesOf trigObj
      let g :=
        match combineTriggerModes (modes.map (fun m =>
            g.expandEachOpponentEffect p m (some tid) (sourceId := trigObj.sourceId))) #[idx] with
        | some eff =>
          let g := g.changeObject tid (.abilityEffect (some eff))
          if !eff.requiresTarget then g.change (.stackEntry tid (.targetsAnnounced true)) else g
        | none => g
      let g := g.logMsg s!"{g.playerName p} chooses mode {idx + 1} for {g.name trigObj} at random"
      g.afterTriggerTargetsChosenWith drain
    | _, _ => g.afterTriggerTargetsChosenWith drain
  | .chooseRandomTriggerTarget _ tid oid? =>
    match oid?, g.stackEntry? tid with
    | some oid, some e =>
      let tgt : Target :=
        if (g.findObject? oid).any (·.isOnBattlefield) then .permanent oid
        else .card oid
      let newTargets := e.targets.push tgt
      let (done, isCopy) : Bool × Bool :=
        match g.findObject? tid with
        | some trigObj =>
          (decide (newTargets.size + e.skippedOptionalSlots.size ≥ (g.targetSpecOf trigObj).totalPositions),
            trigObj.isCopy)
        | none => (true, true)
      let g :=
        if done && !isCopy && g.targetsCommitCrime e.controller newTargets then
          g.withBatchCore (some (.gameRule .triggeredAbility)) fun g =>
            let g := g.setStackEntryTargets tid newTargets e.dividedDamage
            g.recordCrimeIfCommitted e.controller newTargets (.gameRule .triggeredAbility)
        else
          g.setStackEntryTargets tid newTargets e.dividedDamage
      let g := if done then g.markTargetsAnnounced tid true else g
      let tgtName := (g.findObject? oid).map g.name |>.getD "card"
      let trigName := (g.findObject? tid).map g.name |>.getD "trigger"
      let g := g.logMsg s!"{trigName} targets {tgtName} at random"
      g.afterTriggerTargetsChosenWith drain
    | _, _ => g.afterTriggerTargetsChosenWith drain

mutual

/-- Resolve a single-object `--norandom` `.chooseObject` choice without host
priority wrapping (shared by `supplyOrder`, `.restorePending`, and
`Leaving.redirectPendingAfterLeaveWith`). -/
partial def autoResolveSingleChooseObjectCoreWith (g : Game) (drain : TrampolineDrain) (id : ObjectId) : Game :=
  ((g.change (.pending .none)).deliverRandomObject (some id)).finishAfterRandomWith drain false

/-- Run the stored after-action. `grantPriority` is true when the host just
supplied a `--norandom` result (the original caller is no longer on the
stack). -/
partial def finishAfterRandomWith (g : Game) (drain : TrampolineDrain) (grantPriority : Bool) : Game :=
  if g.pregameRandom != .none then
    let pre := g.pregameRandom
    let g := g.change (.pregameRandom .none)
    match pre with
    | .none => g
    | .openingShuffles next => continueOpeningShufflesWith g drain next
    | .mulliganDraw p n =>
      if g.stillInGame p then g.draw p n (cause := some (.gameRule .mulligan)) else g
    | .mulliganQueue p rest =>
      let g :=
        if g.stillInGame p then
          let handSz := ((g.findPlayer? p).map (·.startingHandSize)).getD 0
          g.draw p handSz (cause := some (.gameRule .mulligan))
        else g
      executeMulliganQueueWith g drain rest
    | .setStartingPlayer i =>
      let n := g.players.size
      let i := if n == 0 then 0 else i % n
      let sp0 : PlayerId := ((g.teamMembers ⟨i⟩).find? g.stillInGame).getD ⟨i⟩
      let sp := if g.stillInGame sp0 then sp0 else g.nextLiving sp0
      let g := g.changes #[.startingPlayer sp, .priority sp]
      let g := g.logMsg s!"Starting player: {g.playerName sp}"
      continueOpeningShufflesWith g drain 0
  else
    let after := g.afterRandom
    let g := g.change (.afterRandom .none)
    let g := g.runInGameAfterRandomWith drain after
    if grantPriority then finishHostRandomWith g drain else g

end

def autoResolveSingleChooseObjectWith (g : Game) (drain : TrampolineDrain) (id : ObjectId) : Game :=
  g.autoResolveSingleChooseObjectCoreWith drain id

/-- Execute the CR 601.2h payment step for a proposed spell (`prop.kind == .spell`)
whose mana-ability windows (and any CR 702.132a Assist payment) have finished.
Shared by `PriorityActions.finishProposedSpell`, `ResolutionChoices.Option`
(`.assistPay`), and `Continuations.stepPostStepWith` (`.resumeAssistPayAfterLeave`). -/
def payAndFinishProposedSpellWith (g : Game) (drain : TrampolineDrain)
    (prop : ProposedSpell) (alwaysGrantPriorityOnReverse : Bool := false) :
    Except String Game := do
  let spend := g.proposedManaSpend prop
  let doReverse : Except String Game :=
    if alwaysGrantPriorityOnReverse then
      pure (g.reverseProposedSpellWith drain (resumeContinuation := true) (alwaysGrantPriority := true))
    else
      g.reverseProposedSpell?With drain (resumeContinuation := true)
  if !(g.findPlayer? prop.caster).any (fun pl => pl.manaPool.canPay prop.cost spend) ||
      !g.sourceStillPayable prop ||
      !g.canPayLife prop.caster prop.payLife then
    return (← doReverse)
  let gSneak := g.probeAfterUnpaidSneak prop
  if prop.needsSacrificeOther then
    let excludeId := prop.sourceId.getD prop.spellId
    if (gSneak.sacrificeCreatureOrArtifactChoices prop.caster excludeId).isEmpty then
      return (← doReverse)
  if !gSneak.proposalDiscardPayable prop.caster prop then
    return (← doReverse)
  if prop.teamworkPaid && !prop.teamworkCreatures.isEmpty then
    let need? :=
      prop.teamworkNeed.orElse fun () =>
        ((g.findObject? prop.spellId).bind fun sp =>
          ({ g.baseCard sp with keywords := g.proposedSpellKeywords prop sp }).teamwork)
        |>.orElse fun () => (g.baseCard prop.original).teamwork
    let (teamworkOk, totalPower) := prop.teamworkCreatures.foldl (init := (true, (0 : Int)))
      fun (ok, acc) id =>
        match g.findObject? id with
        | some o =>
          if o.isOnBattlefield && g.isCreature o && g.controlledBy o prop.caster && !o.status.tapped then
            (ok, acc + g.power o)
          else (false, acc)
        | none => (false, acc)
    let powerOk := need?.all fun need => totalPower ≥ (need : Int)
    if !teamworkOk || !powerOk then
      return (← doReverse)
  if let some quality := prop.needsBehold then
    let hasPerm := (g.permanentsOf prop.caster).any (fun o => g.hasSubtype o quality)
    let hasHand :=
      (((g.findPlayer? prop.caster).map (·.hand)).getD #[]).any (fun id =>
        (g.findObject? id).any (fun card => isDiscardableCard card && g.hasSubtype card quality))
    if !(hasPerm || hasHand) then
      return (← doReverse)
  let riderMakesSpellUncounterable (r : SpellRiderSpec) : Bool :=
    match r with
    | .cantBeCountered => true
    | .cantBeCounteredIf pred =>
      prop.kind == .spell &&
        pred.satisfies spend.types spend.supertypes spend.subtypes spend.isCommander spend.manaValue spend.hasXInManaCost
          spend.spellIsColorless spend.spellHasFreerunning spend.spellHasDevoid spend.spellNotOwnedByCaster
          spend.spellIsFaceDown spend.spellIsMulticolored
    | _ => false
  let countCantBeCountered (g : Game) :=
    ((g.findPlayer? prop.caster).map (fun pl =>
      (pl.manaPool.units.filter (fun u => u.allRiders.any riderMakesSpellUncounterable)).size)).getD 0
  let g ← g.withProposalActionM .costAction fun g0 => do
    let paid ← g0.payCost prop.caster prop.cost spend (forObject := some prop.spellId)
      (forSource? := prop.sourceId) (isSpellCast := prop.kind == .spell)
    let paid ← paid.payLifeCost prop.caster prop.payLife (forObject := some prop.spellId)
    let spentCantBeCountered := countCantBeCountered paid < countCantBeCountered g0
    pure <|
      match paid.findObject? prop.spellId with
      | some o =>
        if spentCantBeCountered then
          paid.createEffect (.uncounterableThisCast o.id)
            |>.logMsg s!"{paid.name o} can't be countered (Delighted Halfling)"
        else paid
      | none => paid
  g.finishProposedSpellCostsWith drain .teamwork (!prop.resolutionCast)

end Game
end Mtg.Engine
