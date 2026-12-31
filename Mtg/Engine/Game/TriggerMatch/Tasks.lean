import Mtg.Engine.Game.Layers.ApplyChange

/-!
# Task Stack, Choice Delivery & Event Application (`Game.TriggerMatch.Tasks`)

Low-level engine-event application (`applyEngineEvent`, `change`, `changes`),
delimited `TaskFrame` stack primitives (`pushTask`, `chainTask`, `withFreshTaskScope*`,
`ensureControlOwner`, `pushProposalScope`), interpreter choice/outcome delivery
(`deliverBoolChoice`, `deliverObjectsChoice`, `deliverStepOutcomeToInterp?`,
`deliverInterpDecline`), and shared state-query helpers.
-/

namespace Mtg.Engine
namespace Game

/-- Resolve `cause` within an active batch `batchCause?`, sharing the batch's
minted `EffectId` across all one-shot events in the batch (CR 610). -/
def resolveCauseInBatch (g : Game) (batchCause? : Option EventCause) :
    EventCause → EventCause × Option EffectId × Option EventCause
  | .oneShotEffect none src ctrl =>
    match batchCause? with
    | some (.oneShotEffect (some bid) bsrc bctrl) =>
      let c' := EventCause.oneShotEffect (some bid) (src.orElse (fun _ => bsrc)) (ctrl.orElse (fun _ => bctrl))
      (c', some bid, batchCause?)
    | some (.oneShotEffect none bsrc bctrl) =>
      let (c', bumpId?) :=
        g.resolveOneShotCause (.oneShotEffect none (src.orElse (fun _ => bsrc)) (ctrl.orElse (fun _ => bctrl)))
      (c', bumpId?, some c')
    | _ =>
      let (c', bumpId?) := g.resolveOneShotCause (.oneShotEffect none src ctrl)
      (c', bumpId?, batchCause?.orElse (fun _ => some c'))
  | .oneShotEffect (some bid) src ctrl =>
    let (c', bumpId?) := g.resolveOneShotCause (.oneShotEffect (some bid) src ctrl)
    let nextBatchCause? :=
      match batchCause? with
      | some (.oneShotEffect none _ _) | none => some c'
      | some bc => some bc
    (c', bumpId?, nextBatchCause?)
  | .replaced rep orig =>
    let (orig', bumpId?, nextBatchCause?) := g.resolveCauseInBatch batchCause? orig
    (.replaced rep orig', bumpId?, nextBatchCause?)
  | c =>
    let (c', bumpId?) := g.resolveOneShotCause c
    (c', bumpId?, batchCause?)

/-- True while a CR 704.3 state-based action sweep is paused awaiting a
replacement or legend-rule choice. -/
def sbaPaused (g : Game) : Bool :=
  match g.pending with
  | .chooseReplacement .. | .chooseLegend .. => true
  | _ => false

/-- True while an open task, prompt, simultaneous player departure, or
`afterRandom` step remains in flight and may still remove another play-from-exile
permission or `mayCastExiledBySource` source before the transition completes. -/
def hasPendingPfeWork (g : Game) : Bool :=
  !g.tasks.isEmpty ||
    g.pending != .none ||
    g.players.any (fun pl => pl.lost && !pl.leftTheGame) ||
    g.continuations.any (fun f => f.afterRandom != .none)

/-- Process an `.engine` `GameEvent`, appending it to `g.events` and applying
its `GameChange` (preserving the first-materialization `isInitial` check). -/
def applyEngineEvent (g : Game) (e : GameEvent) : Game :=
  match e with
  | .engine t (.materializeObject obj libPos isInitial) b =>
    let isInit := isInitial && (g.findObject? obj.id).isNone
    let e' : GameEvent := .engine t (.materializeObject obj libPos isInit) b
    let evIdx := g.events.size
    let g := g.pushEvent e'
    g.applyChange e'.change (some evIdx)
  | _ =>
    let evIdx := g.events.size
    let g := g.pushEvent e
    g.applyChange e.change (some evIdx)

/-- Add and process an `EngineChange` on the current turn. -/
def change (g : Game) (c : EngineChange) : Game :=
  g.applyEngineEvent (GameEvent.engine g.turnNumber c)

private def findLastInterpIdx (tasks : Array TaskFrame) (i : Nat)
    (hi : i ≤ tasks.size) : Option (Fin tasks.size) :=
  match i with
  | 0 => none
  | i' + 1 =>
    match tasks[i']'(by omega) with
    | .interp _ => some ⟨i', by omega⟩
    | _ => findLastInterpIdx tasks i' (by omega)

/-- Replace the topmost `.interp` frame on `g.tasks` with `st'`. -/
def updateTopInterp (g : Game) (st' : InterpState) : Game :=
  match findLastInterpIdx g.tasks g.tasks.size (Nat.le_refl _) with
  | some idx => g.change (.setTasks (g.tasks.set idx.val (.interp st') idx.isLt))
  | none => g

/-- Drop the topmost `.interp` frame from `g.tasks`. -/
def dropTopInterp (g : Game) : Game :=
  match findLastInterpIdx g.tasks g.tasks.size (Nat.le_refl _) with
  | some idx => g.change (.setTasks (g.tasks.eraseIdx idx.val idx.isLt))
  | none => g

/-- Transform the topmost `InterpCont` of the topmost `.interp` frame on `g.tasks`. -/
def modifyTopInterpCont (g : Game) (f : InterpCont → Option InterpCont) : Game :=
  match g.topInterp? with
  | none => g
  | some st =>
    match st.stack.back?.bind f with
    | none => g
    | some c' => g.updateTopInterp { st with stack := st.stack.pop.push c' }

/-- Deliver a boolean answer (and optional repetition count) to the topmost `TaskFrame.interp`. -/
def deliverBoolChoice (g : Game) (ans : Bool) (times : Nat := 1) : Game :=
  g.modifyTopInterpCont fun
    | .onBoolChoice onYes onNo _ _ thenIf? => some (.onBoolChoice onYes onNo (some ans) times thenIf?)
    | .afterOptionalCost who cost onYes onNo sIdx maxEx _ _ =>
      some (.afterOptionalCost who cost onYes onNo sIdx maxEx (some ans) times)
    | .unlessPays payer ifUnpaid _ => some (.unlessPays payer ifUnpaid (some ans))
    | .whirlwindDenialStep cost rem unpaid cur? _ =>
      some (.whirlwindDenialStep cost rem unpaid cur? (some ans))
    | .afterSplitPilePick p1 p2 d1 d2 cause _ ch? =>
      some (.afterSplitPilePick p1 p2 d1 d2 cause (some ans) ch?)
    | .afterMayTransform oid cause _ =>
      some (.afterMayTransform oid cause (some ans))
    | .collectPlayersChoice mode cur rest ch dObj _ =>
      some (.collectPlayersChoice mode cur rest ch dObj (some ans))
    | .afterExileAsManyAsYouChoose p ex cause pt? _ =>
      some (.afterExileAsManyAsYouChoose p ex cause pt? (some ans))
    | .temptingOfferTokensStep cnt spec mods extraCtrs copyEnv opps idx accepted cause _ drawCards =>
      some (.temptingOfferTokensStep cnt spec mods extraCtrs copyEnv opps idx accepted cause (some ans) drawCards)
    | .afterSoulbondPair aId bId cause _ =>
      some (.afterSoulbondPair aId bId cause (some ans))
    | .vexingDevilStep srcId? srcSnap? amt opps idx anyAcc cause _ =>
      some (.vexingDevilStep srcId? srcSnap? amt opps idx anyAcc cause (some ans))
    | .killingWaveStep xLife entries idx paid toSac cause _ =>
      some (.killingWaveStep xLife entries idx paid toSac cause (some ans))
    | .ext (.revealAndMayTurnFaceUp oid cause _) =>
      some (.ext (.revealAndMayTurnFaceUp oid cause (some ans)))
    | .ext (.mayEnterFaceDown oid dstP fge mods cause _) =>
      some (.ext (.mayEnterFaceDown oid dstP fge mods cause (some ans)))
    | .ext (.temptingOfferSearchStep f dest mods opps idx acc searchers ph cause _ picked chosen ctrlRem) =>
      some (.ext (.temptingOfferSearchStep f dest mods opps idx acc searchers ph cause (some ans) picked chosen ctrlRem))
    | .ext (.eachPlayerMayDrawStep dc lpd pls idx drs ph db cause _) =>
      some (.ext (.eachPlayerMayDrawStep dc lpd pls idx drs ph db cause (some ans)))
    | .ext (.temptingOfferCopySpellStep sid opps idx acc cause _) =>
      some (.ext (.temptingOfferCopySpellStep sid opps idx acc cause (some ans)))
    | .ext (.eachMayExileHandAndDrawStep order idx optIn dc cause _) =>
      some (.ext (.eachMayExileHandAndDrawStep order idx optIn dc cause (some ans)))
    | .ext (.revealHandOrTopStep who pred cause _ ch) =>
      some (.ext (.revealHandOrTopStep who pred cause (some ans) ch))
    | .ext (.optionalSplitDestChoice sIds mIds sDest sMods dest mods cause _) =>
      some (.ext (.optionalSplitDestChoice sIds mIds sDest sMods dest mods cause (some ans)))
    | .ext (.inspectAltDestChoice ch ow hits flt cnt d m ad am st2 r c rev _ req) =>
      some (.ext (.inspectAltDestChoice ch ow hits flt cnt d m ad am st2 r c rev (some ans) req))
    | .ext (.sinProdderStep sId sSnap own cid ops idx cs dmg? _) =>
      some (.ext (.sinProdderStep sId sSnap own cid ops idx cs dmg? (some ans)))
    | .ext (.hostileNegotiationsTurnUp pA pB ch d1 d2 cs _) =>
      some (.ext (.hostileNegotiationsTurnUp pA pB ch d1 d2 cs (some ans)))
    | _ => none

/-- Deliver chosen object IDs to the topmost `TaskFrame.interp`. -/
def deliverObjectsChoice (g : Game) (ids : Array ObjectId) : Game :=
  g.modifyTopInterpCont fun
    | .onObjectsChoice act _ => some (.onObjectsChoice act (some ids))
    | .collectPlayersChoice mode cur rest ch _ dBool =>
      some (.collectPlayersChoice mode cur rest ch (some ids) dBool)
    | .desecrationDemonStep pred opps idx anySac cause _ =>
      some (.desecrationDemonStep pred opps idx anySac cause (some ids))
    | .ext (.eachMayDiscardOrSacrificeStep cp pp opps idx da cause sc dc _) =>
      some (.ext (.eachMayDiscardOrSacrificeStep cp pp opps idx da cause sc dc (some ids)))
    | .ext (.temptingOfferSearchStep f dest mods opps idx acc searchers ph cause ans picked _ ctrlRem) =>
      some (.ext (.temptingOfferSearchStep f dest mods opps idx acc searchers ph cause ans picked (some ids) ctrlRem))
    | .ext (.benthicAnomalyStep opps idx picked pickingTemplate cause _) =>
      some (.ext (.benthicAnomalyStep opps idx picked pickingTemplate cause (some ids)))
    | .ext (.revealHandOrTopStep who pred cause fh _) =>
      some (.ext (.revealHandOrTopStep who pred cause fh (some ids)))
    | .ext (.learnStep q idx ph db dl cause _) =>
      some (.ext (.learnStep q idx ph db dl cause (some ids)))
    | .ext (.drawThenDiscardCompareStep ctrl opp stage ctrlMv? cause _) =>
      some (.ext (.drawThenDiscardCompareStep ctrl opp stage ctrlMv? cause (some ids)))
    | .ext (.enterAsEnchantStep cardId dstP slot mods cause _) =>
      some (.ext (.enterAsEnchantStep cardId dstP slot mods cause (some ids)))
    | .ext (.collectEvidenceXStep payer onYes onNo cause cx _) =>
      some (.ext (.collectEvidenceXStep payer onYes onNo cause cx (some ids)))
    | .willOfTheCouncilVote cands cur rem votes cause _ secret upToOne destroyInstead _ curOpt dest? =>
      some (.willOfTheCouncilVote cands cur rem votes cause ids[0]? secret upToOne destroyInstead ids.isEmpty curOpt dest?)
    | _ => none

/-- Deliver a chosen branch index to the topmost `TaskFrame.interp`. -/
def deliverModeChoice (g : Game) (idx : Nat) : Game :=
  g.modifyTopInterpCont fun
    | .chooseBranch branches isLib _ recUnused =>
      some (.chooseBranch branches isLib (some idx) recUnused)
    | .afterLibraryTopBottom oid whose topPos verb mods cause _ =>
      some (.afterLibraryTopBottom oid whose topPos verb mods cause (some idx))
    | .councilsDilemmaVote v optA optB onA onB cur rem vA vB _ batched isVote maj secret curOpt deliv =>
      some (.councilsDilemmaVote v optA optB onA onB cur rem vA vB (some idx) batched isVote maj secret curOpt deliv)
    | .afterFaceDownFaceUpPileChoice ctrl fd fu cd ocp ord cause _ =>
      some (.afterFaceDownFaceUpPileChoice ctrl fd fu cd ocp ord cause (some idx))
    | .afterLilianaChoosePile victim p1 p2 cause _ =>
      some (.afterLilianaChoosePile victim p1 p2 cause (some idx))
    | .ext (.changeRoomDoorChoice opts cause _) =>
      some (.ext (.changeRoomDoorChoice opts cause (some idx)))
    | .ext (.auraSwapAttachAny srcId handCardId objHosts plHosts cause _) =>
      some (.ext (.auraSwapAttachAny srcId handCardId objHosts plHosts cause (some idx)))
    | _ => none

/-- Deliver a resolved random index (`RandomRequest.chooseIndex`) to the topmost `TaskFrame.interp`
or a pending `AfterRandom.chooseRandomTriggerMode`. -/
def deliverRandomIndex (g : Game) (idx : Nat) : Game :=
  match g.topInterp? with
  | some st =>
    match st.stack.back? with
    | some (.afterRandomIndex action _) =>
      g.updateTopInterp { st with stack := st.stack.pop.push (.afterRandomIndex action (some idx)) }
    | _ =>
      match g.afterRandom with
      | .chooseRandomTriggerMode p tid none elig =>
        g.change (.afterRandom (.chooseRandomTriggerMode p tid (some idx) elig))
      | _ => g
  | none =>
    match g.afterRandom with
    | .chooseRandomTriggerMode p tid none elig =>
      g.change (.afterRandom (.chooseRandomTriggerMode p tid (some idx) elig))
    | _ => g

/-- Deliver a chosen pay-any-life amount (`OptionChoiceKind.payLifeAmount`) to the topmost `TaskFrame.interp`. -/
def deliverPayLifeAmount (g : Game) (amt : Nat) : Game :=
  g.modifyTopInterpCont fun
    | .payAnyLifeStep payer onYes onNo cause _ =>
      some (.payAnyLifeStep payer onYes onNo cause (some amt))
    | .repeatPayLifeTokensRound spec order idx paidThisRound totals cause _ =>
      some (.repeatPayLifeTokensRound spec order idx paidThisRound totals cause (some amt))
    | _ => none

/-- Deliver a chosen pay-player-counters amount (`OptionChoiceKind.payPlayerCounters`)
to the topmost `TaskFrame.interp`. -/
def deliverPayPlayerCountersAmount (g : Game) (amt : Nat) : Game :=
  g.modifyTopInterpCont fun
    | .payPlayerCountersStep payer kind minAmt onYes onNo cause _ =>
      some (.payPlayerCountersStep payer kind minAmt onYes onNo cause (some amt))
    | _ => none

/-- Deliver a chosen pay-`{X}` decision (`OptionChoiceKind.payManaX`: `some x` = paid X,
`none` = declined) to the topmost `TaskFrame.interp`. -/
def deliverPayManaX (g : Game) (chosenX? : Option Nat) : Game :=
  g.modifyTopInterpCont fun
    | .payManaXStep payer mc onYes onNo cause _ =>
      some (.payManaXStep payer mc onYes onNo cause (some chosenX?))
    | .ext (.joinForcesPayManaStep order idx totalPaid cause _) =>
      some (.ext (.joinForcesPayManaStep order idx totalPaid cause (some chosenX?)))
    | _ => none

/-- Deliver a chosen `collect evidence X` decision (`OptionChoiceKind.collectEvidenceX`:
`some x` = chose X, `none` = declined) to the topmost `TaskFrame.interp`. -/
def deliverCollectEvidenceX (g : Game) (chosenX? : Option Nat) : Game :=
  g.modifyTopInterpCont fun
    | .ext (.collectEvidenceXStep payer onYes onNo cause _ cids) =>
      some (.ext (.collectEvidenceXStep payer onYes onNo cause (some chosenX?) cids))
    | _ => none

/-- Merge a new `StepOutcome` override into an existing `bindClose` override so
distinct fields (e.g. tracked `excessDamage` and a later color/subtype/parity/name/player
choice within the same bound step) preserve each other. When `appendObjects` is
`true`, non-empty `objects` are unioned (preserving order without duplicates) and
`movedCount` is summed across sequential per-player sub-steps (e.g. multi-player
Discover). -/
def mergeStepOutcomeOverride (prev? : Option StepOutcome) (ov : StepOutcome)
    (appendObjects : Bool := false) : StepOutcome :=
  match prev? with
  | none => ov
  | some prev =>
    let mergedObjects :=
      if ov.objects.isEmpty then prev.objects
      else if appendObjects then
        ov.objects.foldl (fun acc id => if acc.contains id then acc else acc.push id) prev.objects
      else ov.objects
    let mergedMoved :=
      if appendObjects then prev.movedCount + ov.movedCount
      else if ov.movedCount == 0 then prev.movedCount else ov.movedCount
    let mergedMovedCards? :=
      match prev.movedCardsCount?, ov.movedCardsCount? with
      | some a, some b => some (if appendObjects then a + b else b)
      | some a, none => some a
      | none, some b => some b
      | none, none => none
    { objects := mergedObjects
      players := if ov.players.isEmpty then prev.players else ov.players
      movedCount := mergedMoved
      movedCardsCount? := mergedMovedCards?
      createdCount := if ov.createdCount == 0 then prev.createdCount else ov.createdCount
      damageDealt := if ov.damageDealt == 0 then prev.damageDealt else ov.damageDealt
      excessDamage := max prev.excessDamage ov.excessDamage
      lifeChanged := if ov.lifeChanged == 0 then prev.lifeChanged else ov.lifeChanged
      countersChanged := if ov.countersChanged == 0 then prev.countersChanged else ov.countersChanged
      sumPower := if ov.sumPower == 0 then prev.sumPower else ov.sumPower
      chosenNumber := if ov.chosenNumber == 0 then prev.chosenNumber else ov.chosenNumber
      dieResult := if ov.dieResult == 0 then prev.dieResult else ov.dieResult
      chosenSubtype? := ov.chosenSubtype? <|> prev.chosenSubtype?
      chosenColor? := ov.chosenColor? <|> prev.chosenColor?
      chosenParity? := ov.chosenParity? <|> prev.chosenParity?
      chosenName? := ov.chosenName? <|> prev.chosenName?
      chosenKeywords := if ov.chosenKeywords.isEmpty then prev.chosenKeywords else ov.chosenKeywords
      succeeded := prev.succeeded || ov.succeeded
      maxMovedPerPlayer := max prev.maxMovedPerPlayer ov.maxMovedPerPlayer
      oddCount := max prev.oddCount ov.oddCount
      evenCount := max prev.evenCount ov.evenCount
      rolledSixCount := max prev.rolledSixCount ov.rolledSixCount
      matchingManaValueCount := max prev.matchingManaValueCount ov.matchingManaValueCount
      headsCount := max prev.headsCount ov.headsCount
      optACount := max prev.optACount ov.optACount
      optBCount := max prev.optBCount ov.optBCount
      secondaryPlayers := if ov.secondaryPlayers.isEmpty then prev.secondaryPlayers else ov.secondaryPlayers
      clashWon := prev.clashWon || ov.clashWon
      controllerLifeLost := if ov.controllerLifeLost == 0 then prev.controllerLifeLost else ov.controllerLifeLost
      chosenSubtypes := if ov.chosenSubtypes.isEmpty then prev.chosenSubtypes else ov.chosenSubtypes
      chosenLandOrNonland? := ov.chosenLandOrNonland? <|> prev.chosenLandOrNonland?
      chosenDirectionRight? := ov.chosenDirectionRight? <|> prev.chosenDirectionRight? }

private def deliverBindCloseInStack (stack : Array InterpCont) (ov : StepOutcome)
    (appendObjects : Bool) (si : Nat) (hsi : si ≤ stack.size) : Option (Array InterpCont) :=
  match si with
  | 0 => none
  | si' + 1 =>
    match stack[si']'(by omega) with
    | .bindClose v sIdx eid body prev? =>
      let merged := mergeStepOutcomeOverride prev? ov appendObjects
      some (stack.set si' (.bindClose v sIdx eid body (some merged)) (by omega))
    | _ => deliverBindCloseInStack stack ov appendObjects si' (by omega)

private def deliverStepOutcomeInTasks (g : Game) (ov : StepOutcome) (appendObjects : Bool)
    (ti : Nat) (hti : ti ≤ g.tasks.size) : Option Game :=
  match ti with
  | 0 => none
  | ti' + 1 =>
    match g.tasks[ti']'(by omega) with
    | .interp st =>
      match st.stack.back? with
      | some (.afterChoosePileSplitter pc looked d1 d2 cause none) =>
        match ov.players[0]? with
        | some sp =>
          let st' := { st with stack := st.stack.pop.push (.afterChoosePileSplitter pc looked d1 d2 cause (some sp)) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.afterChooseExtrapolateOpponent rev a b none) =>
        match ov.players[0]? with
        | some opp =>
          let st' := { st with stack := st.stack.pop.push (.afterChooseExtrapolateOpponent rev a b (some opp)) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.afterChooseSeqPickOpponent ch own rem picks byOpp rest cause none) =>
        match ov.players[0]? with
        | some opp =>
          let st' := { st with stack := st.stack.pop.push (.afterChooseSeqPickOpponent ch own rem picks byOpp rest cause (some opp)) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.ext (.selectiveObliterationStep order idx chosen cause none)) =>
        match ov.chosenColor? with
        | some col =>
          let st' := { st with stack := st.stack.pop.push (.ext (.selectiveObliterationStep order idx chosen cause (some col))) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.ext (.secretNumberMatchStep opp lo hi none none cause)) =>
        let pick := ov.chosenNumber.toNat
        let st' := { st with stack := st.stack.pop.push (.ext (.secretNumberMatchStep opp lo hi (some pick) none cause)) }
        some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
      | some (.ext (.secretNumberMatchStep opp lo hi (some cPick) none cause)) =>
        let pick := ov.chosenNumber.toNat
        let st' := { st with stack := st.stack.pop.push (.ext (.secretNumberMatchStep opp lo hi (some cPick) (some pick) cause)) }
        some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
      | some (.ext (.chooseSplitPileChooser p1 p2 d1 d2 cause none fd2)) =>
        match ov.players[0]? with
        | some opp =>
          let st' := { st with stack := st.stack.pop.push (.ext (.chooseSplitPileChooser p1 p2 d1 d2 cause (some opp) fd2)) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.ext (.gainControlChosenPlayer objs dur cause none)) =>
        match ov.players[0]? with
        | some picked =>
          let st' := { st with stack := st.stack.pop.push (.ext (.gainControlChosenPlayer objs dur cause (some picked))) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.ext (.auraSwapAttachPlayer srcId handCardId cause none)) =>
        match ov.players[0]? with
        | some picked =>
          let st' := { st with stack := st.stack.pop.push (.ext (.auraSwapAttachPlayer srcId handCardId cause (some picked))) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.ext (.eachPlayerChoosesCreatureTypeStep order idx chosen cause none)) =>
        match ov.chosenSubtype? with
        | some sub =>
          let st' := { st with stack := st.stack.pop.push (.ext (.eachPlayerChoosesCreatureTypeStep order idx chosen cause (some sub))) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | some (.ext (.chooseSecondPlayerStep first rem cause none)) =>
        match ov.players[0]? with
        | some p2 =>
          let st' := { st with stack := st.stack.pop.push (.ext (.chooseSecondPlayerStep first rem cause (some p2))) }
          some (g.change (.setTasks (g.tasks.set ti' (.interp st') (by omega))))
        | none =>
          match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
          | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
          | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
      | _ =>
        match deliverBindCloseInStack st.stack ov appendObjects st.stack.size (Nat.le_refl _) with
        | some stk' => some (g.change (.setTasks (g.tasks.set ti' (.interp { st with stack := stk' }) (by omega))))
        | none => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)
    | _ => deliverStepOutcomeInTasks g ov appendObjects ti' (by omega)

/-- Deliver an explicit `StepOutcome` override into the nearest enclosing
`InterpCont.bindClose` frame (or topmost pending `.afterChoosePileSplitter` frame)
across suspended `TaskFrame.interp` frames on `g.tasks`, merging with any existing
override and returning `some g'` when updated. -/
def deliverStepOutcomeToInterp? (g : Game) (ov : StepOutcome)
    (appendObjects : Bool := false) : Option Game :=
  deliverStepOutcomeInTasks g ov appendObjects g.tasks.size (Nat.le_refl _)

/-- Deliver a decline/empty answer to the topmost `TaskFrame.interp`, dropping the
frame if `departingPlayer?` is its controller and no decline work, multi-player
choice continuation, or outer frames remain. -/
def deliverInterpDecline (g : Game) (departingPlayer? : Option PlayerId := none) : Game :=
  match g.topInterp? with
  | none => g
  | some st =>
    let hasRemainingWork : Bool :=
      match st.stack.back? with
      | some (.onBoolChoice _ onNo _ _ _) => onNo != .noop
      | some (.afterOptionalCost _ _ _ onNo _ _ _ _) => onNo != .noop
      | some (.unlessPays _ ifUnpaid _) => ifUnpaid != .noop
      | some (.whirlwindDenialStep ..) => true
      | some (.collectPlayersChoice ..) => true
      | some (.councilsDilemmaVote ..) => true
      | some (.payAnyLifeStep _ _ onNo _ _) => onNo != .noop
      | some (.payPlayerCountersStep _ _ _ _ onNo _ _) => onNo != .noop
      | some (.payManaXStep _ _ _ onNo _ _) => onNo != .noop
      | some (.repeatPayLifeTokensRound ..) => true
      | some (.temptingOfferTokensStep ..)
      | some (.ext (.temptingOfferOppTokensBatch ..))
      | some (.ext (.temptingOfferSearchStep ..))
      | some (.ext (.temptingOfferSearchMoveBatch ..))
      | some (.ext (.eachPlayerMayDrawStep ..))
      | some (.ext (.temptingOfferDrawLoop ..))
      | some (.ext (.selectiveObliterationStep ..))
      | some (.ext (.benthicAnomalyStep ..))
      | some (.ext (.temptingOfferCopySpellStep ..))
      | some (.ext (.eachMayExileHandAndDrawStep ..))
      | some (.ext (.revealHandOrTopStep ..))
      | some (.ext (.learnStep ..))
      | some (.ext (.secretNumberMatchStep ..))
      | some (.ext (.drawThenDiscardCompareStep ..))
      | some (.ext (.enterAsEnchantStep ..))
      | some (.ext (.optionalSplitDestChoice ..))
      | some (.ext (.inspectAltDestChoice ..))
      | some (.ext (.chooseSplitPileChooser ..))
      | some (.ext (.gainControlChosenPlayer ..))
      | some (.ext (.auraSwapAttachPlayer ..))
      | some (.ext (.auraSwapAttachAny ..)) => true
      | some (.ext (.collectEvidenceXStep _ _ onNo _ _ _)) => onNo != .noop
      | some (.willOfTheCouncilVote ..)
      | some (.ext (.eachPlayerChoosesCreatureTypeStep ..))
      | some (.ext (.joinForcesPayManaStep ..))
      | some (.ext (.eachExileUntilNonlandLoop ..))
      | some (.ext (.eachExileUntilNonlandCastStep ..)) => true
      | some (.afterRepeatPayLifeTokens _ rem _) =>
        rem.any fun (pid, _) => departingPlayer? != some pid && g.stillInGame pid
      | some (.onObjectsChoice (.onePerTypeKeep _ victim ..) _) =>
        departingPlayer? != some victim && g.stillInGame victim
      | some (.onObjectsChoice (.onePerTypeMove chooser ..) _) =>
        departingPlayer? != some chooser && g.stillInGame chooser
      | some (.onObjectsChoice (.onePerPlayerKeepDestroyRest _ remainingPlayers allPoolIds ..) _) =>
        remainingPlayers.any (fun pid => departingPlayer? != some pid && g.stillInGame pid) ||
          allPoolIds.any fun oid =>
            (g.findObject? oid).any fun o =>
              o.isOnBattlefield && departingPlayer? != some o.owner &&
                o.controller.all (fun c => departingPlayer? != some c && g.stillInGame c)
      | some (.onObjectsChoice (.onePerPlayerChooseAndMove chooser ..) _)
      | some (.onObjectsChoice (.attachOnePerHost chooser ..) _) =>
        departingPlayer? != some chooser && g.stillInGame chooser
      | some (.afterBlightLoop rem _ _ blighted) =>
        !blighted.isEmpty || rem.any fun pid => departingPlayer? != some pid && g.stillInGame pid
      | some (.afterAddManaLoop rem ..)
      | some (.afterAmassLoop rem ..)
      | some (.afterScryLoop rem ..)
      | some (.afterSurveilLoop rem ..)
      | some (.afterFatesealLoop rem ..)
      | some (.afterProliferateLoop rem ..)
      | some (.afterTimeTravelLoop rem ..)
      | some (.afterDiscoverPlayersLoop rem ..)
      | some (.afterFlipCoinLoop rem ..)
      | some (.afterRollDieLoop rem ..)
      | some (.afterConjureLoop rem ..)
      | some (.afterPopulateLoop rem ..)
      | some (.afterCreateTokensLoop rem ..) =>
        rem.any fun pid => departingPlayer? != some pid && g.stillInGame pid
      | some (.afterExploreLoop cur? rem _) =>
        let allIds := match cur? with
          | some (oid, _) => #[oid] ++ rem
          | none => rem
        allIds.any fun oid =>
          (g.findObject? oid).any fun o =>
            let ctrl := (g.controllerOf o).getD o.owner
            departingPlayer? != some ctrl && g.stillInGame ctrl
      | some (.afterConniveLoop rem ..) =>
        rem.any fun (ctrl, _) => departingPlayer? != some ctrl && g.stillInGame ctrl
      | _ => false
    if departingPlayer? == some st.ctx.controller && !hasRemainingWork &&
        st.isQueueEmpty && st.stack.size <= 1 then
      g.dropTopInterp
    else
      match st.stack.back? with
      | some (.onBoolChoice onYes onNo _ _ thenIf?) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.onBoolChoice onYes onNo (some false) 0 thenIf?) }
      | some (.chooseBranch ..) =>
        g.updateTopInterp { st with stack := st.stack.pop }
      | some (.afterChoosePileSplitter ..) =>
        g.updateTopInterp { st with stack := st.stack.pop }
      | some (.afterChooseExtrapolateOpponent ..) =>
        g.updateTopInterp { st with stack := st.stack.pop }
      | some (.afterOptionalCost who cost onYes onNo sIdx maxEx _ _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterOptionalCost who cost onYes onNo sIdx maxEx (some false) 0) }
      | some (.unlessPays payer ifUnpaid _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.unlessPays payer ifUnpaid (some false)) }
      | some (.whirlwindDenialStep cost rem unpaid cur? _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.whirlwindDenialStep cost rem unpaid cur? (some false)) }
      | some (.afterSplitPilePick p1 p2 d1 d2 cause _ ch?) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterSplitPilePick p1 p2 d1 d2 cause (some false) ch?) }
      | some (.afterMayTransform oid cause _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterMayTransform oid cause (some false)) }
      | some (.temptingOfferTokensStep cnt spec mods extraCtrs copyEnv opps idx accepted cause _ drawCards) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.temptingOfferTokensStep cnt spec mods extraCtrs copyEnv opps idx accepted cause (some false) drawCards) }
      | some (.ext (.temptingOfferSearchStep f dest mods opps idx acc searchers ph cause ans picked _ ctrlRem)) =>
        let nextFrame :=
          if ph == 0 then
            .ext (.temptingOfferSearchStep f dest mods opps idx acc searchers ph cause (some false) picked none ctrlRem)
          else
            .ext (.temptingOfferSearchStep f dest mods opps idx acc searchers ph cause ans picked (some #[]) ctrlRem)
        g.updateTopInterp { st with stack := st.stack.pop.push nextFrame }
      | some (.ext (.eachPlayerMayDrawStep dc lpd pls idx drs ph db cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.eachPlayerMayDrawStep dc lpd pls idx drs ph db cause (some false))) }
      | some (.ext (.eachMayExileHandAndDrawStep order idx optIn dc cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.eachMayExileHandAndDrawStep order idx optIn dc cause (some false))) }
      | some (.ext (.revealHandOrTopStep who pred cause fh _)) =>
        let nextFrame :=
          if fh.isNone then .ext (.revealHandOrTopStep who pred cause (some false) none)
          else .ext (.revealHandOrTopStep who pred cause fh (some #[]))
        g.updateTopInterp { st with stack := st.stack.pop.push nextFrame }
      | some (.ext (.learnStep q idx ph db dl cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.learnStep q idx ph db dl cause (some #[]))) }
      | some (.willOfTheCouncilVote cands cur rem votes cause _ secret upToOne destroyInstead _ curOpt dest?) =>
        let cur' := if departingPlayer?.isSome && cur == departingPlayer? then none else cur
        let livingRem := rem.filter fun (pid, _) => departingPlayer? != some pid && g.stillInGame pid
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.willOfTheCouncilVote cands cur' livingRem votes cause none secret upToOne destroyInstead true curOpt dest?) }
      | some (.ext (.joinForcesPayManaStep order idx totalPaid cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.joinForcesPayManaStep order idx totalPaid cause (some none))) }
      | some (.ext (.eachPlayerChoosesCreatureTypeStep order idx chosen cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.eachPlayerChoosesCreatureTypeStep order (idx + 1) chosen cause none)) }
      | some (.ext (.chooseSecondPlayerStep ..)) =>
        g.updateTopInterp { st with stack := st.stack.pop }
      | some (.ext (.drawThenDiscardCompareStep ctrl opp stage ctrlMv? cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.drawThenDiscardCompareStep ctrl opp stage ctrlMv? cause (some #[]))) }
      | some (.ext (.enterAsEnchantStep cardId dstP slot mods cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.enterAsEnchantStep cardId dstP slot mods cause (some #[]))) }
      | some (.ext (.optionalSplitDestChoice sIds mIds sDest sMods dest mods cause _)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.optionalSplitDestChoice sIds mIds sDest sMods dest mods cause (some false))) }
      | some (.ext (.inspectAltDestChoice ch ow hits flt cnt d m ad am st2 r c rev _ req)) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.ext (.inspectAltDestChoice ch ow hits flt cnt d m ad am st2 r c rev (some false) req)) }
      | some (.ext (.chooseSplitPileChooser ..))
      | some (.ext (.gainControlChosenPlayer ..))
      | some (.ext (.auraSwapAttachPlayer ..))
      | some (.ext (.auraSwapAttachAny ..)) =>
        g.updateTopInterp { st with stack := st.stack.pop }
      | some (.ext (.collectEvidenceXStep payer onYes onNo cause cx _)) =>
        let nextFrame :=
          match cx with
          | none => .ext (.collectEvidenceXStep payer onYes onNo cause (some none) none)
          | some _ => .ext (.collectEvidenceXStep payer onYes onNo cause (some none) (some #[]))
        g.updateTopInterp { st with stack := st.stack.pop.push nextFrame }
      | some (.afterLibraryTopBottom oid whose topPos verb mods cause _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.afterLibraryTopBottom oid whose topPos verb mods cause (some 0)) }
      | some (.onObjectsChoice act _) =>
        g.updateTopInterp { st with stack := st.stack.pop.push (.onObjectsChoice act (some #[])) }
      | some (.collectPlayersChoice mode cur rest ch _ _) =>
        let cur' := if departingPlayer?.isSome && cur == departingPlayer? then none else cur
        let livingRest := rest.filter fun pid => departingPlayer? != some pid && g.stillInGame pid
        let livingCh := ch.filter fun (pid, _) => departingPlayer? != some pid && g.stillInGame pid
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.collectPlayersChoice mode cur' livingRest livingCh (some #[]) (some false)) }
      | some (.councilsDilemmaVote v optA optB onA onB cur rem vA vB _ batched isVote maj secret curOpt deliv) =>
        let cur' := if departingPlayer?.isSome && cur == departingPlayer? then none else cur
        let livingRem := rem.filter fun (pid, _) => departingPlayer? != some pid && g.stillInGame pid
        let choice? := if cur'.isSome then some (if curOpt then 2 else 0) else none
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.councilsDilemmaVote v optA optB onA onB cur' livingRem vA vB choice? batched isVote maj secret curOpt deliv) }
      | some (.afterExileAsManyAsYouChoose p ex cause pt? _) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.afterExileAsManyAsYouChoose p ex cause pt? (some false)) }
      | some (.afterFaceDownFaceUpPileChoice ctrl fd fu cd ocp ord cause _) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.afterFaceDownFaceUpPileChoice ctrl fd fu cd ocp ord cause (some 0)) }
      | some (.payAnyLifeStep payer onYes onNo cause _) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.payAnyLifeStep payer onYes onNo cause (some 0)) }
      | some (.payPlayerCountersStep payer kind minAmt onYes onNo cause _) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.payPlayerCountersStep payer kind minAmt onYes onNo cause (some 0)) }
      | some (.repeatPayLifeTokensRound spec order idx paidThisRound totals cause _) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.repeatPayLifeTokensRound spec order idx paidThisRound totals cause (some 0)) }
      | some (.payManaXStep payer mc onYes onNo cause _) =>
        g.updateTopInterp { st with
          stack := st.stack.pop.push (.payManaXStep payer mc onYes onNo cause (some none)) }
      | _ => g

/-- Record `EngineChange.pauseBatch` for `batchId` while keeping `snap` in
`Game.openBatch` without embedding board arrays in `Game.events` when
`snap.startIdx?` records the pre-batch event index. -/
def pauseBatchWithSnapshot (g : Game) (batchId : BatchId) (cause : Option EventCause)
    (snap : OpenBatchSnapshot) : Game :=
  match snap.startIdx? with
  | some sIdx =>
    ({ g with openBatch := snap }).change (.pauseBatch batchId cause (some sIdx) none)
  | none =>
    g.change (.pauseBatch batchId cause none (some snap))

/-- Push `frame` onto the top of the LIFO `g.tasks` stack. -/
def pushTask (g : Game) (frame : TaskFrame) : Game :=
  g.change (.pushTask frame)

/-- Push `frames` onto `g.tasks` so `frames[0]` runs first (LIFO order). -/
def pushTasks (g : Game) (frames : Array TaskFrame) : Game :=
  frames.foldr (fun f acc => acc.pushTask f) g

private def findTopWorkBase (tasks : Array TaskFrame) (i : Nat)
    (hi : i ≤ tasks.size) : Nat :=
  match i with
  | 0 => 0
  | i' + 1 =>
    match tasks[i']'(by omega) with
    | .work _ => findTopWorkBase tasks i' (by omega)
    | _ => i' + 1

/-- Chain `frame` to run AFTER any tasks already queued inside the current
synchronous pause chain (`g.taskInsertBase` when inside a trampoline step or
player action; otherwise right above the topmost non-`.work` boundary so direct
helper calls unwind in FIFO order while executing LIFO from the back). -/
def chainTask (g : Game) (frame : TaskFrame) : Game :=
  let base : Nat :=
    match g.taskInsertBase with
    | some b => min b g.tasks.size
    | none => findTopWorkBase g.tasks g.tasks.size (Nat.le_refl _)
  if base < g.tasks.size then g.change (.insertTask base frame)
  else g.change (.pushTask frame)

/-- Chain a `WorkStep` onto `g.tasks`. -/
def chainWork (g : Game) (step : WorkStep) : Game :=
  g.chainTask (.work step)

/-- Push a continuation onto the topmost `.interp` frame's stack so it executes
before any remaining queued instructions, or chain a fresh `.interp` frame when
no `.interp` frame is suspended on `g.tasks` (e.g., when a terminal instruction
opened a `ResolutionChoice` and then paused on a replacement/SBA). -/
def pushTopInterpCont (g : Game) (c : InterpCont) (fallbackCtrl : PlayerId := ⟨0⟩) : Game :=
  match g.topInterp? with
  | some st =>
    let stack' :=
      (if st.pc < st.queue.size then st.stack.push (.seqRest st.queue st.pc) else st.stack).push c
    g.updateTopInterp { st with queue := #[], pc := 0, stack := stack' }
  | none =>
    g.chainTask (.interp { ctx := { controller := fallbackCtrl }, queue := #[], pc := 0, stack := #[c] })

private def countSbaFixpointsLoop (tasks : Array TaskFrame) (i acc : Nat) : Nat :=
  if hi : i < tasks.size then
    let acc' := match tasks[i] with | .sbaFixpoint _ => acc + 1 | _ => acc
    countSbaFixpointsLoop tasks (i + 1) acc'
  else acc
termination_by tasks.size - i

/-- Count `.sbaFixpoint` frames queued at or above the active task-chaining base
(`g.taskInsertBase.getD g.tasks.size`). -/
def scopedSbaFixpointCount (g : Game) : Nat :=
  let base := min (g.taskInsertBase.getD g.tasks.size) g.tasks.size
  countSbaFixpointsLoop g.tasks base 0

private def isDeferredDrawTask : TaskFrame → Bool
  | .work (.runDrawReplacement ..) | .work (.draw ..)
  | .work (.drawOne ..) | .work (.drawSubDraws ..) => true
  | _ => false

private def countDrawReplTasksLoop (tasks : Array TaskFrame) (i acc : Nat) : Nat :=
  if hi : i < tasks.size then
    let acc' := if isDeferredDrawTask tasks[i] then acc + 1 else acc
    countDrawReplTasksLoop tasks (i + 1) acc'
  else acc
termination_by tasks.size - i

/-- Count deferred draw / draw-replacement frames queued at or above the active
task-chaining base (`g.taskInsertBase.getD g.tasks.size`). -/
def scopedDrawReplTaskCount (g : Game) : Nat :=
  let base := min (g.taskInsertBase.getD g.tasks.size) g.tasks.size
  countDrawReplTasksLoop g.tasks base 0

/-- Current active protected-prefix depth on `g.tasks` (`0` when no enclosing
trampoline or protected scope is active). -/
@[inline] def activeStopDepth (g : Game) : Nat :=
  g.taskStopDepths.back?.getD 0

/-- Push a protected-prefix depth onto `g.taskStopDepths`, clamped at or above
any enclosing `activeStopDepth` so nested drains can never lower an outer
trampoline's boundary. -/
def pushStopDepth (g : Game) (depth : Nat) : Game :=
  let eff := max g.activeStopDepth (min depth g.tasks.size)
  { g with taskStopDepths := g.taskStopDepths.push eff }

/-- Pop the topmost protected-prefix depth from `g.taskStopDepths`. -/
@[inline] def popStopDepth (g : Game) : Game :=
  { g with taskStopDepths := g.taskStopDepths.pop }

/-- Run `f` while tracking `g.tasks.size` live in `g.taskStopDepths`, returning
the updated game (with the pushed stop depth popped), the adjusted protected
prefix depth `stop`, and `f`'s result. -/
def withProtectedTaskPrefix {α : Type} (g : Game) (f : Game → Game × α) :
    Game × Nat × α :=
  let (g1, res) := f (g.pushStopDepth g.tasks.size)
  let stop := g1.activeStopDepth
  (g1.popStopDepth, stop, res)

/-- Monadic `Except` variant of `withProtectedTaskPrefix`. -/
def withProtectedTaskPrefixM {ε α : Type} (g : Game) (f : Game → Except ε (Game × α)) :
    Except ε (Game × Nat × α) := do
  let (g1, res) ← f (g.pushStopDepth g.tasks.size)
  let stop := g1.activeStopDepth
  return (g1.popStopDepth, stop, res)

/-- Insert a bottom-most `ControlDriver` at index `0` of `g.tasks`, shifting any
active `taskInsertBase` right by 1 so work chained in the current scope still
runs before the bottom-most driver. -/
def insertBottomDriver (g : Game) (d : ControlDriver) : Game :=
  let g' := g.change (.insertTask 0 (.driver d))
  match g.taskInsertBase with
  | some b => { g' with taskInsertBase := some (b + 1) }
  | none => g'

/-- Ensure `g.tasks` has a bottom-most control-flow owner; if none is present
(and `!g.over`), insert `.driver (.receivePriority (g.priorityInstead p))` at
index `0` so priority returns to `p` once all higher work completes (CR 117.3). -/
def ensureControlOwner (g : Game) (p : PlayerId) : Game :=
  if g.over || g.hasControlOwner then g
  else g.insertBottomDriver (.receivePriority (g.priorityInstead p))

private def findLeadingDriverEnd (tasks : Array TaskFrame) (i : Nat) : Nat :=
  if hi : i < tasks.size then
    match tasks[i] with
    | .driver _ => findLeadingDriverEnd tasks (i + 1)
    | _ => i
  else i
termination_by tasks.size - i

/-- Insert `.driver .finishResolution` right above any bottom `.driver` frames
(below all `.work` / `.interp` / `.sbaFixpoint` frames) if not already present,
shifting `taskInsertBase` whenever the insertion is at or below it. -/
def ensureFinishResolutionDriver (g : Game) : Game :=
  if g.tasks.any (· == .driver .finishResolution) then g
  else
    let idx := findLeadingDriverEnd g.tasks 0
    let g' :=
      if idx < g.tasks.size then g.change (.insertTask idx (.driver .finishResolution))
      else g.change (.pushTask (.driver .finishResolution))
    match g.taskInsertBase with
    | some b => if idx ≤ b then { g' with taskInsertBase := some (b + 1) } else g'
    | none => g'

/-- Run `f` with a fresh synchronous task-chaining scope anchored at `g.tasks.size`,
restoring any outer `taskInsertBase` adjusted for task-stack shifts on return
(always `none` at rest). -/
def withFreshTaskScope {α : Type} (g : Game) (f : Game → Game × α) : Game × α :=
  let prev := g.taskInsertBase
  let preTasks := g.tasks
  let (g1, res) := f { g with taskInsertBase := some g.tasks.size }
  ({ g1 with taskInsertBase := prev.map (remapTaskInsertBase preTasks g1.tasks) }, res)

/-- Run `f` inside an active synchronous task-chaining scope, initializing
`taskInsertBase := some g.tasks.size` only if none is active yet. -/
def withTaskScopeReturn {α : Type} (g : Game) (f : Game → Game × α) : Game × α :=
  match g.taskInsertBase with
  | some _ => f g
  | none => g.withFreshTaskScope f

def withTaskScope (g : Game) (f : Game → Game) : Game :=
  (g.withTaskScopeReturn (fun g => (f g, ()))).1

/-- Monadic variant of `withFreshTaskScope` returning a value alongside the
updated `Game`. -/
def withFreshTaskScopeReturnM {ε α : Type} (g : Game)
    (f : Game → Except ε (Game × α)) : Except ε (Game × α) := do
  let prev := g.taskInsertBase
  let preTasks := g.tasks
  let (g1, res) ← f { g with taskInsertBase := some g.tasks.size }
  return ({ g1 with taskInsertBase := prev.map (remapTaskInsertBase preTasks g1.tasks) }, res)

/-- Monadic variant of `withFreshTaskScope` for `Game → Except ε Game`. -/
def withFreshTaskScopeM {ε : Type} (g : Game) (f : Game → Except ε Game) : Except ε Game := do
  let (g1, _) ← g.withFreshTaskScopeReturnM fun g => do
    let g1 ← f g
    return (g1, ())
  return g1

/-- Push `frame` onto `g.tasks` and run `f` with a fresh task scope above it,
so any work chained by `f` runs before `frame`. -/
def withPushedTask (g : Game) (frame : TaskFrame) (f : Game → Game) : Game :=
  let g0 := g.pushTask frame
  (g0.withFreshTaskScope (fun g => (f g, ()))).1

/-- Push a delimited CR 734.1 `.proposalScope` frame paired with a captured
`ProposalCheckpoint` in `g.proposalCheckpoints`. -/
def pushProposalScope (g : Game) (caster : PlayerId) (onComplete : ProposalCompleteStep) : Game :=
  g.change (.pushProposalScope caster onComplete)

/-- Clear the topmost `.proposalScope` frame and its paired `ProposalCheckpoint`. -/
def clearProposalScope (g : Game) : Game :=
  g.change .clearProposalScope

/-- If the topmost `.proposalScope` is a nested mana-ability scope inside an
enclosing proposal, pop it once so reversal targets the enclosing proposal. -/
def popNestedManaProposalScope (g : Game) : Game :=
  if g.isNestedManaProposalScope then g.clearProposalScope else g

/-- Add and process a sequence of `EngineChange`s on the current turn. -/
def changes (g : Game) (cs : Array EngineChange) : Game :=
  cs.foldl Game.change g

/-- Remove any `ReplacementId`s that were applied during an event from
`g.replacementOrder` so player preferences apply only to the current event
and do not stick across subsequent events (CR 616.1). -/
def consumeReplacementOrder (g : Game) (applied : Array ReplacementId) : Game :=
  if g.replacementOrder.isEmpty || applied.isEmpty then g
  else
    let next := g.replacementOrder.filter fun prefId =>
      !applied.contains prefId &&
        !(prefId.counterKind.isNone &&
          applied.any (fun cid => { cid with counterKind := none } == prefId))
    if next == g.replacementOrder then g
    else g.change (.replacementOrder next)

/-- Open `Pending.chooseReplacement` for `chooser` over `choices` and chain
`step` onto `g.tasks` so `Action.chooseReplacement` can resume the event once
the player chooses (CR 616.1). -/
def promptChooseReplacement (g : Game) (chooser : PlayerId)
    (choices : Array ReplacementId) (step : WorkStep)
    (suppressInteractive : Bool := false) : Game :=
  if suppressInteractive || g.openBatchSuppressInteractive || g.over || g.suppressInteractiveReplay then
    g
  else
    (g.change (.pending (.chooseReplacement chooser choices))).chainWork step

/-- Add and process a `PlayerChange` for `p`. -/
def changePlayer (g : Game) (p : PlayerId) (c : PlayerChange) : Game :=
  g.change (.player p c)

/-- Add and process a `ProposalChange` on the current proposed spell or ability. -/
def changeProposal (g : Game) (c : ProposalChange) : Game :=
  g.change (.proposal c)

/-- Add and process multiple `ProposalChange`s on the current proposed spell or ability. -/
def changeProposals (g : Game) (cs : Array ProposalChange) : Game :=
  g.change (.proposalChanges cs)

def logMsg (g : Game) (msg : String) : Game :=
  g.change (.logMsg msg)

/-- Update `lastKnownPower` / `lastKnownToughness` on the `StackEntry` for `objectId`. -/
def setStackEntryLastKnown (g : Game) (objectId : ObjectId)
    (lastKnownPower : Option Int := none) (lastKnownToughness : Option Int := none) : Game :=
  if g.stack.any (·.objectId == objectId) &&
      (lastKnownPower.isSome || lastKnownToughness.isSome) then
    g.change (.stackEntry objectId (.lastKnownPT lastKnownPower lastKnownToughness))
  else g

/-- The object a continuous effect applies to (or the source for an object-scoped
permission/rule). `none` for effects on players or the whole game. -/
def effectObject? : ContinuousEffectSpec → Option ObjectId
  | .layered (.objects #[id]) _ _ => some id
  | .permission _ (.playFromExile id _) _
  | .permission _ (.flashback id _) _
  | .permission _ (.harmonize id) _
  | .permission _ (.colorlessGrant id _) _ => some id
  | .gameRule (.cantUntap id _) _
  | .gameRule (.cantBeBlockedByPlayer id _) _
  | .gameRule (.cantBeBlockedExceptByHaste id) _
  | .gameRule (.cantBlock id) _
  | .gameRule (.cantAttack id) _
  | .gameRule (.detained id) _
  | .gameRule (.mergedPermanent id) _
  | .gameRule (.cantActivateAbilitiesOf id _) _
  | .gameRule (.uncounterable id) _
  | .gameRule (.commandEmblem id) _
  | .gameRule (.cardRevealedInHand id) _ => some id
  | .replacement r _ => r.id.object
  | .prevention p _ => p.id.object
  | _ => none

/-- A continuous effect on an object that lasts until end of turn and ends in
the cleanup step (CR 514.2). -/
def effectEndsAtCleanup : ContinuousEffectSpec → Bool
  | .layered _ (.copy ..) _ | .layered _ (.control _) _ => false
  | .layered _ _ .untilEndOfTurn => true
  | .permission _ _ .untilEndOfTurn => true
  | .gameRule _ .untilEndOfTurn => true
  | .replacement _ .untilEndOfTurn | .prevention _ .untilEndOfTurn => true
  | _ => false

/-- The active continuous effect recorded under `eid`, if any. -/
def activeEffect? (g : Game) (eid : EffectId) : Option ContinuousEffect :=
  (g.activeEffects.find? (·.1 == eid)).map (·.2)

/-- Whether `id` is currently being attacked as a planeswalker or battle. -/
def isBeingAttacked (g : Game) (id : ObjectId) : Bool :=
  g.battlefield.any (fun x =>
    x.status.attacking &&
      (x.status.attackingTarget == some (.planeswalker id) ||
       x.status.attackingTarget == some (.battle id)))

private def removedFromCombatLoop (evs : Array GameEvent) (id : ObjectId) (idx : Nat)
    (hidx : idx ≤ evs.size) : Bool :=
  match idx with
  | 0 => false
  | idx' + 1 =>
    let ev := evs[idx']'(by omega)
    match ev.change with
    | .rules (.turn (.stepBegan .beginningOfCombat _))
    | .rules (.turn (.phaseBegan .combat))
    | .rules (.turn (.turnBegan _ _)) => false
    | .rules (.combat (.removedFromCombat snap)) =>
      if snap.id == some id then true
      else removedFromCombatLoop evs id idx' (by omega)
    | _ => removedFromCombatLoop evs id idx' (by omega)

/-- Whether `id` was removed from combat during the current combat phase (CR 506.4). -/
def removedFromCombatThisCombat (g : Game) (id : ObjectId) : Bool :=
  removedFromCombatLoop g.events id g.events.size (Nat.le_refl _)

/-- Capture lightweight per-battlefield-object controller state before a
control-changing transition so CR 800.4c / 506.4 reconciliation runs without
historical event replay. -/
def capturePreControlSnapshot (g : Game) : Array PreControlEntry :=
  (g.zoneObjects .battlefield).map fun o =>
    { id := o.id
      onBattlefield := o.isOnBattlefield
      controller? := g.controllerOf o
      phasedOutController? := o.status.phasedOutController
      hadControlEffect := !(g.appliedControlEffectIds o).isEmpty }

/-- Players currently tied for most life. -/
def playersWithMostLife (g : Game) : Array PlayerId :=
  let living := g.livingPlayers
  match living[0]? with
  | none => #[]
  | some first =>
    let best := living.foldl (fun acc pl => max acc pl.life) first.life
    living.filter (fun pl => pl.life == best) |>.map (·.id)

/-- `id` is a permanent that was cast for its impending cost (CR 702.176,
ruling 970). -/
def loggedCastForImpending (g : Game) (id : ObjectId) : Bool :=
  GameEvent.castForImpending g.events id

/-- Begin a `ResolutionChoice` for `p`, opening a `ContinuationFrame` if none is active. -/
def beginResolutionChoice (g : Game) (p : PlayerId) (choice : ResolutionChoice) (msg : String := "") : Game :=
  let g :=
    if g.continuations.isEmpty then g.change (.pushContinuationFrame {})
    else g
  let g := g.change (.pending (.resolutionChoice p choice))
  if msg.isEmpty then g else g.logMsg msg

/-- Append departed players `dep` to any `.restorePending`, `.sbaFixpoint`, or
`.concedeTail` frame on `g.tasks` so prompt restoration re-runs
`redirectPendingAfterLeave` after pauses finish (CR 616.1 / 800.4). -/
def appendDepartedManyToTasks (g : Game) (dep : Array PlayerId) : Game :=
  if dep.isEmpty then g
  else
    let nextTasks := g.tasks.map (TaskFrame.appendDepartedMany dep)
    if nextTasks == g.tasks then g
    else g.change (.setTasks nextTasks)

/-- Whether any triggered abilities are waiting to be placed onto the stack (CR 603.3b). -/
def hasWaitingTriggers (g : Game) : Bool :=
  !g.waitingTriggers.isEmpty

/-! ### Composable Tier-A `HasObject` & `HasPlayer` Lemmas -/

theorem change_materializeObject_hasObject (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition := none) (isInitial : Bool := true) :
    (g.change (.materializeObject obj libPos isInitial)).HasObject obj.id := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  exact applyChange_materializeObject_hasObject ..

theorem change_materializeObject_preserves_hasObject (g : Game) (obj : GameObject)
    (libPos : Option LibraryPosition) (isInitial : Bool) (id : ObjectId) (h : g.HasObject id) :
    (g.change (.materializeObject obj libPos isInitial)).HasObject id := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  exact applyChange_materializeObject_preserves_hasObject _ _ _ _ _ id ((g.pushEvent_hasObject_iff _ id).mpr h)

theorem change_logMsg_hasObject_iff (g : Game) (msg : String) (id : ObjectId) :
    (g.change (.logMsg msg)).HasObject id ↔ g.HasObject id := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_logMsg_hasObject_iff, pushEvent_hasObject_iff]

theorem logMsg_hasObject_iff (g : Game) (msg : String) (id : ObjectId) :
    (g.logMsg msg).HasObject id ↔ g.HasObject id :=
  g.change_logMsg_hasObject_iff msg id

theorem change_logMsg_hasPlayer_iff (g : Game) (msg : String) (p : PlayerId) :
    (g.change (.logMsg msg)).HasPlayer p ↔ g.HasPlayer p := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_logMsg_hasPlayer_iff]
  exact Iff.rfl

theorem logMsg_hasPlayer_iff (g : Game) (msg : String) (p : PlayerId) :
    (g.logMsg msg).HasPlayer p ↔ g.HasPlayer p :=
  g.change_logMsg_hasPlayer_iff msg p

theorem change_pending_hasObject_iff (g : Game) (pend : Pending) (id : ObjectId) :
    (g.change (.pending pend)).HasObject id ↔ g.HasObject id := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_pending_hasObject_iff, pushEvent_hasObject_iff]

theorem change_pending_hasPlayer_iff (g : Game) (pend : Pending) (p : PlayerId) :
    (g.change (.pending pend)).HasPlayer p ↔ g.HasPlayer p := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_pending_hasPlayer_iff]
  exact Iff.rfl

theorem change_nextEffectId_hasObject_iff (g : Game) (n : Nat) (id : ObjectId) :
    (g.change (.nextEffectId n)).HasObject id ↔ g.HasObject id := by
  unfold change applyEngineEvent
  dsimp only [GameEvent.change]
  rw [applyChange_nextEffectId_hasObject_iff, pushEvent_hasObject_iff]

end Game
end Mtg.Engine
