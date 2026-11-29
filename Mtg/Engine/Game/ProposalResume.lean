import Mtg.Engine.Game.Mulligans
import Mtg.Engine.Game.SpellResolution

/-!
# Proposal Resumption, Reversal, and Mid-Choice Continuation Helpers

CR 601.2 / 602.2 / 734.1 proposal cost continuation (`continueCostPicks`,
`finishProposedSpellCosts`, `beginActivationPayment`, `beginResolutionCastTargets`,
`castAsPartOfResolution`), proposal reversal (`reverseProposedSpell?`,
`reverseProposedSpell`, `proposalCostPromptStillPayable`), and post-prompt
continuation helpers (`finishLibraryLook`, `surveilMoveLoop`,
`finishProliferateLoop`, `finishChooseDiscardCard`, `afterTriggerTargetsChosen`,
`finishAfterRandom`).
-/

namespace Mtg.Engine
namespace Game

/-- Exile each remaining graveyard card in `remainingIds` to pay Baron Helmut
Zemo's boast cost inside the caller's batch, pausing and chaining
`.finishPostStep .exileZemoBoastCards` if a CR 616.1 replacement choice opens. -/
def exileZemoBoastCards (g : Game) (p : PlayerId) (abilityId : ObjectId)
    (remainingIds : Array ObjectId) : Game := Id.run do
  let cause := some (EventCause.costPayment .exile p (some abilityId))
  let mut g := g
  if g.sbaPaused then
    return g.chainWork
      (.finishPostStep (.exileZemoBoastCards p abilityId remainingIds))
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    if (g.player p).graveyard.contains id then
      let (g', _) := g.move id .exile none (actor := some p) (cause := cause)
      g := g'
      if g.sbaPaused then
        let rem := remainingIds.extract (i + 1) remainingIds.size
        if !rem.isEmpty then
          g := g.chainWork
            (.finishPostStep (.exileZemoBoastCards p abilityId rem))
        return g
  return g

/-- Return each remaining owned creature in `remainingIds` to its owner's hand
inside the caller's batch, pausing via `.finishPostStep (.returnOwnedCreaturesLoop ..)`
on a CR 616.1 replacement choice, and scheduling `returnedCount` Bird Soldier
tokens for the next upkeep when finished (The Eagles Are Coming!). -/
def returnOwnedCreaturesLoop (g : Game) (p : PlayerId)
    (remainingIds : Array ObjectId) (cause : EventCause) (srcId : Option ObjectId)
    (returnedCount : Nat := 0)
    (pendingCard : Option (ObjectId × PlayerId × String) := none) : Game := Id.run do
  let mut g := g
  let mut count := returnedCount
  if g.sbaPaused then
    return g.chainWork
      (.finishPostStep (.returnOwnedCreaturesLoop p remainingIds cause srcId count pendingCard))
  if let some (pid, owner, name) := pendingCard then
    if (g.followMovedToZone? pid (· == .hand owner)).isSome then
      g := g.logMsg s!"{name} is returned to {(g.player owner).name}'s hand"
      count := count + 1
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield && g.isCreature o && o.owner == p then
        let name := g.name o
        let owner := o.owner
        let (g', _) := g.move o.id (.hand owner) none (cause := some cause)
        g := g'
        if g.sbaPaused then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          return g.chainWork
            (.finishPostStep (.returnOwnedCreaturesLoop p rem cause srcId count
              (some (o.id, owner, name))))
        if (g.followMovedToZone? o.id (· == .hand owner)).isSome then
          g := g.logMsg s!"{name} is returned to {(g.player owner).name}'s hand"
          count := count + 1
    | none => pure ()
  if count > 0 then
    let src := srcId.bind g.damageSourceById?
    g := (g.registerDelayedTrigger
      { controller := p, source := src, kind := .eaglesBirds count, cause }).logMsg
      s!"At the beginning of the next upkeep, {count} Bird Soldier token(s) will be created"
  return g

/-- CR 103.3: shuffle remaining libraries, then draw opening hands. -/
partial def continueOpeningShuffles (g : Game) (next : Nat) : Game :=
  if next >= g.players.size then
    Id.run do
      let mut g := g.changes #[.pregameRandom .none, .pending .none]
      for pl in g.players do
        if g.stillInGame pl.id then
          g := g.draw pl.id (g.player pl.id).startingHandSize
            (cause := some (.gameRule .openingHandDraw))
      return g.beginMulliganRound
  else
    let p : PlayerId := ⟨next⟩
    if !g.stillInGame p then
      continueOpeningShuffles g (next + 1)
    else
      let g := (g.change (.pregameRandom (.openingShuffles (next + 1)))).shuffleLibrary p
      match g.pendingRandom? with
      | some _ => g
      | none =>
        let g := g.change (.pregameRandom .none)
        continueOpeningShuffles g (next + 1)

/-- Pop any trailing empty `ContinuationFrame` (`f == {}`, such as one pushed by
`promptChooseReplacement` or left after an aborted proposal) when no pending
decision or blocking resolution task is active (CR 800.4a / 800.4i). -/
def popEmptyContinuationFrames (g : Game) : Game := Id.run do
  let mut g := g
  while g.pending == .none && g.afterRandom == .none &&
      !g.tasks.any (fun | .work _ | .interp _ | .sbaFixpoint _ => true | _ => false) do
    match g.continuations.back? with
    | some f =>
      if f == {} then
        g := g.change .popContinuationFrame
      else
        break
    | none => break
  return g

/-- Pop any trailing empty `ContinuationFrame {}` on top of `g.continuations`
right before resuming a task frame (CR 616.1 / 800.4a). -/
def popEmptyTopContinuationFrames (g : Game) : Game := Id.run do
  let interpCount := (g.tasks.filter (fun | .interp _ => true | _ => false)).size
  let mut g := g
  while g.continuations.back? == some {} && g.continuations.size > interpCount do
    g := g.change .popContinuationFrame
  return g

/-- Whether a proposal-cost `Pending` prompt for `caster` still belongs to an
active `g.proposedSpell` of `caster` and still has enough live candidates to be
payable (CR 601.2f–h / 602.2b / 734.1 / 800.4a). -/
@[export mtg_game_proposal_cost_prompt_still_payable]
def proposalCostPromptStillPayable (g : Game) (caster : PlayerId) (p : Pending) : Bool :=
  !g.over && g.stillInGame caster &&
    match g.proposedSpell with
    | none => false
    | some prop =>
      prop.caster == caster &&
        (g.findObject? prop.spellId).any (fun o =>
          if prop.kind == .turnFaceUp then o.isOnBattlefield else o.zone == .stack) &&
        (prop.kind == .activatedAbility || g.sourceStillPayable prop) &&
        match p with
        | .resolutionChoice q (.costPicks sid picks _) =>
          let sacSrc :=
            prop.sacrificeSource ||
              prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
          let discSrc :=
            prop.discardSource ||
              prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
          let allPicks := costPicksWithSacrificeOther picks prop.needsSacrificeOther
          q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
            (allPicks.isEmpty ||
              g.costPicksPayable caster (some sid) allPicks
                (tapSource := prop.tapSource)
                (sacrificeOrExileSource := sacSrc)
                (discardOrExileHandSource := discSrc))
        | .resolutionChoice q (.chooseCostCounterKinds sid? picks _ tid kinds remIds chosen none) =>
          let sacSrc :=
            prop.sacrificeSource ||
              prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
          let discSrc :=
            prop.discardSource ||
              prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
          let allPicks := costPicksWithSacrificeOther picks prop.needsSacrificeOther
          let allIds := (chosen.map Prod.fst).push tid ++ remIds
          let pickOk : Bool :=
            match picks[0]? with
            | some pick =>
              match pick with
              | .custom (.removeCounters _ none _) =>
                !kinds.isEmpty &&
                  allIds.size == pick.count &&
                  allIds.all (fun id =>
                    (g.findObject? id).any (fun o =>
                      g.costPickAllows caster sid? pick o
                        (tapSource := prop.tapSource)
                        (sacrificeOrExileSource := sacSrc)
                        (discardOrExileHandSource := discSrc))) &&
                  allIds.toList.eraseDups.all (fun id =>
                    let needed := (allIds.filter (· == id)).size
                    (g.findObject? id).any (fun o =>
                      o.status.toCounterBag.foldl (fun acc (_, n) => acc + n) 0 >= needed)) &&
                  chosen.all (fun (id, k) =>
                    let usedK := (chosen.filter (fun (id', k') => id' == id && k' == k)).size
                    (g.findObject? id).any (fun o => o.status.counterCount k >= usedK)) &&
                  kinds.any (fun k =>
                    let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
                    (g.findObject? tid).any (fun o => o.status.counterCount k > usedK))
              | _ => false
            | none => false
          q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
            pickOk &&
            (allPicks.isEmpty ||
              g.costPicksPayable caster sid? allPicks
                (tapSource := prop.tapSource)
                (sacrificeOrExileSource := sacSrc)
                (discardOrExileHandSource := discSrc))
        | .resolutionChoice q (.crew _ vehicleId n) =>
          let sacSrc :=
            prop.sacrificeSource ||
              prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
          let discSrc :=
            prop.discardSource ||
              prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
          let allPicks :=
            costPicksWithSacrificeOther ((prop.activation.map costPicksOf).getD #[])
              prop.needsSacrificeOther
          let exclSelf :=
            (prop.activation.map (fun a => crewExcludesSelf a.cost)).getD true
          q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
            (g.firstPayableCrewSelection? caster vehicleId n allPicks
              (tapSource := prop.tapSource)
              (sacrificeOrExileSource := sacSrc)
              (discardOrExileHandSource := discSrc)
              (excludeSelf := exclSelf)).isSome
        | .resolutionChoice q (.zemoBoastExile _ sourceId) =>
          q == caster && g.sourceStillPayable prop && g.canPayLife caster prop.payLife &&
            let col :=
              match g.findObject? sourceId <|> some prop.original with
              | some src => TextChange.applyColor (g.evalLayer3 src) .black
              | none => .black
            let allCands := (g.player caster).graveyard.filter (fun id =>
              (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))
            g.canPayZemoBoast caster allCands col
        | .chooseTeamworkCreatures q need =>
          q == caster && g.canPayLife caster prop.payLife &&
            ((g.creaturesControlledBy caster).filter (fun c =>
              !c.status.tapped && g.power c > 0)).foldl
              (fun acc c => acc + g.power c) 0 ≥ (need : Int)
        | .sacrificePermanent q excludeId =>
          let loyaltyOk :=
            if prop.kind != .activatedAbility then true
            else
              let x := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
              match prop.activation.bind (·.cost.netLoyaltyDelta x) with
              | none => true
              | some k =>
                prop.loyaltyPaid ||
                  g.sourceCounterCostPaidFor excludeId (some prop.spellId) .loyalty
                    (some .loyalty) ((g.targetProposalCheckpoint?.map (·.eventsSize)).getD 0) ||
                  (g.findObject? excludeId).any (fun src =>
                    src.isOnBattlefield && g.controlledBy src caster &&
                      !g.loyaltyActivatedThisTurn src.id &&
                      (k ≥ 0 || (src.status.loyaltyCounters : Int) ≥ -k))
          q == caster && loyaltyOk && !(g.sacrificeCreatureOrArtifactChoices caster excludeId).isEmpty
        | .discardForAdditionalCost q =>
          q == caster && !(g.discardableHandIds caster).isEmpty
        | _ => false

/-- Resolve a `ReplacementId` for heuristic/idle agents, filling in open-ended
`*Prompt` replacement kinds with a legal creature type or nonland card name. -/
def defaultReplacementId (g : Game) (p : PlayerId) (choices : Array ReplacementId)
    (payLifeIfSafe : Bool := false) : Option ReplacementId :=
  let base? :=
    (if payLifeIfSafe then
      choices.find? (fun c =>
        match c.kind with
        | .entersUntappedPayLife n => (g.player p).life > (n : Int)
        | _ => false)
     else none)
    |>.orElse (fun _ =>
      choices.find? (fun c =>
        match c.kind with
        | .entersTappedDeclinePayLife | .entersTappedDeclineBehold | .declineEntersAsCopy => true
        | _ => false))
    |>.orElse (fun _ => choices[0]?)
  base?.map fun c =>
    match c.kind with
    | .asEntersChooseCreatureTypePrompt =>
      let yours :=
        (g.permanentsOf p).foldl (fun acc o =>
          (g.subtypes o).foldl (fun acc s =>
            if s.isCreatureType && !acc.contains s then acc.push s else acc) acc) #[]
      { c with kind := .asEntersChooseCreatureType (yours[0]?.getD .human) }
    | .asEntersChooseCardNamePrompt =>
      let opp := g.objects.find? (fun o => o.owner != p && !g.isLand o)
      let any := g.knownCardFaces.find? (fun card => !card.isLand)
      let nm := (opp.map (·.name)).getD ((any.map (·.name)).getD "Grizzly Bears")
      { c with kind := .asEntersChooseCardName nm }
    | _ => c

/-- Continue a discard chain. -/
def continueAfterDiscard (g : Game) (players : Array PlayerId)
    (samePlayer : Bool := false) (count : Nat := 1) : Game :=
  g.beginDiscardCards players (count := count) (samePlayer := samePlayer) (resuming := true)

/-- Reverse a proposed spell or activated ability to its pre-proposal checkpoint,
preserving CR 734.1 irreversible library actions, running any deferred post-cast
cleanup, and draining enclosing tasks on the trampoline when requested
(CR 601.2 / 602.2 / 734.1–734.2). -/
@[export mtg_game_reverse_proposed_spell_except]
def reverseProposedSpell? (g : Game) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Except String Game := do
  let (g, shouldDrain, _) ← g.reverseProposedSpellCore?
    (resumeContinuation := resumeContinuation) (extraLog := extraLog)
    (alwaysGrantPriority := alwaysGrantPriority)
    (skipDepartureReconcile := skipDepartureReconcile)
    (suppressPriorityGrant := suppressPriorityGrant)
  if !shouldDrain then
    return g
  else
    let g := if suppressPriorityGrant then g else g.ensureControlOwner g.activePlayer
    return g.runUntilIdleOrPromptFwd g.activeStopDepth

/-- Non-monadic wrapper around `reverseProposedSpell?`. -/
@[export mtg_game_reverse_proposed_spell]
def reverseProposedSpell (g : Game) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Game :=
  match g.reverseProposedSpell? (resumeContinuation := resumeContinuation)
      (extraLog := extraLog) (alwaysGrantPriority := alwaysGrantPriority)
      (skipDepartureReconcile := skipDepartureReconcile)
      (suppressPriorityGrant := suppressPriorityGrant) with
  | .ok g' => g'
  | .error msg => g.logMsg msg

/-- Drain queued tasks on the trampoline once a spell or ability finishes going
onto the stack without opening a new `Pending`. -/
@[export mtg_game_resume_after_become_cast]
def resumeAfterBecomeCast (g : Game) : Game :=
  if g.pending == .none && g.afterRandom == .none && !g.over then
    g.runUntilIdleOrPromptFwd g.activeStopDepth
  else g

/-- Ask `prop.caster` to choose what pays the first of `picks` (reversing under
CR 734.1 if unpayable), or finish the activation / face-up special action when
none remain. -/
def continueCostPicks (g : Game) (prop : ProposedSpell) (picks : Array CostPick)
    (paid : Bool) : Except String Game := do
  match picks[0]?, prop.sourceId with
  | some pick, some sid =>
    if let .chooseReplacement .. := g.pending then
      let nextPending := Pending.resolutionChoice prop.caster (.costPicks sid picks paid)
      return (g.change (.consecutivePasses 0)).chainWork
        (.restorePending nextPending
          (promptLog := some s!"{(g.player prop.caster).name} chooses how to {pick.phrase}"))
    else if !(g.sourceStillPayable prop && g.canPayLife prop.caster prop.payLife) ||
        !g.costPicksPayable prop.caster (some sid)
          (costPicksWithSacrificeOther picks prop.needsSacrificeOther)
          (tapSource := prop.tapSource)
          (sacrificeOrExileSource :=
            prop.sacrificeSource ||
              prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield))
          (discardOrExileHandSource :=
            prop.discardSource ||
              prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)) then
      g.reverseProposedSpell? (resumeContinuation := true)
    else
      let g := g.changes #[.pending (.resolutionChoice prop.caster (.costPicks sid picks paid)), .consecutivePasses 0]
      return g.logMsg s!"{(g.player prop.caster).name} chooses how to {pick.phrase}"
  | _, _ =>
    if prop.kind == .turnFaceUp then
      if let .chooseReplacement .. := g.pending then
        return (g.change (.consecutivePasses 0)).chainWork
          (.finishTurnFaceUp prop.caster prop.spellId)
      else if !(g.stillInGame prop.caster &&
          (g.findObject? prop.spellId).any (fun o =>
            o.isOnBattlefield && o.status.faceDown && g.controlledBy o prop.caster)) then
        g.reverseProposedSpell? (resumeContinuation := true)
      else
        return g.completeTurnFaceUp prop.caster prop.spellId
    else if let .chooseReplacement .. := g.pending then
      return (g.change (.consecutivePasses 0)).chainWork .completeActivation
    else
      match g.completeActivation prop with
      | .ok g' => return g'
      | .error _ => g.reverseProposedSpell? (resumeContinuation := true)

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
def finishLibraryLook (g : Game) : Game :=
  let g := g.finishLibraryLookCore
  (g.ensureControlOwner g.activePlayer).runUntilIdleOrPromptFwd 0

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
      let g := g.logMsg s!"{(g.player p).name} puts {g.name card} into their graveyard (surveil)"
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
                g'.logMsg s!"{(g'.player p).name} puts {g'.name card} into their hand"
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
        let g := g.logMsg s!"{(g.player p).name} proliferates {oName}"
        g.finishProliferateLoop p remainingTargets (permIds.push targetId) playerIds
          chosenEmpty remainingRounds cause
    else
      let oName := ((g.findObject? targetId).map g.name).getD "permanent"
      let g := g.logMsg s!"{(g.player p).name} proliferates {oName}"
      g.finishProliferateLoop p remainingTargets (permIds.push targetId) playerIds
        chosenEmpty remainingRounds cause

/-- Process remaining proliferate targets and emit `GameEvent.proliferated`. -/
partial def finishProliferateLoop (g : Game) (p : PlayerId)
    (remainingTargets : Array Target) (permIds : Array ObjectId)
    (playerIds : Array PlayerId) (chosenEmpty : Bool)
    (remainingRounds : Nat) (cause : Option EventCause) : Game :=
  let effCause := g.resolveOptionalCause cause (fallbackCtrl := some p)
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
      let pl := g.player pid
      let g :=
        if g.teamPoison pid > 0 && !playerIds.any (g.areTeammates pid ·) then
          let g := g.record (GameEvent.poisoned g.turnNumber pid 1 (byPlayer := some p) (cause := effCause))
          g.logMsg s!"{(g.player p).name} gives {pl.name} another poison counter"
        else g
      let g := pl.counters.foldl (fun acc (kind, cnt) =>
        if kind != .poison && cnt > 0 then
          let acc := acc.record (GameEvent.playerCounters acc.turnNumber pid kind (.put 1)
            (byPlayer := some p) (cause := effCause))
          acc.logMsg s!"{(acc.player p).name} gives {pl.name} another {kind.oracleName} counter"
        else acc) g
      g.finishProliferateLoop p restTargets permIds (playerIds.push pid) chosenEmpty
        remainingRounds cause
  | some (.card _) =>
    let restTargets := remainingTargets.extract 1 remainingTargets.size
    g.finishProliferateLoop p restTargets permIds playerIds chosenEmpty remainingRounds cause
  | none =>
    let g := g.record (GameEvent.proliferated g.turnNumber p
      (permanents := permIds) (players := playerIds) (cause := cause))
    if chosenEmpty then
      g.logMsg s!"{(g.player p).name} proliferates, choosing nothing"
    else g

end

/-- Finish the post-discard steps of `.mayDiscardDraw`. -/
def finishDiscardForDrawMay (g : Game) (p : PlayerId) (n : Nat) : Game :=
  g.draw p n

/-- Finish the post-discard steps of `.chooseDiscardCard`. -/
def finishChooseDiscardCard (g : Game) (p : PlayerId) (card : GameObject)
    (remaining : Array PlayerId) : Game :=
  let g := g.finishConniveDiscard card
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
    return g.logMsg s!"{(g.player prop.caster).name} pays a teamwork cost"

/-- Pay a deferred additional-cost behold (`CostItem.behold`) at CR
601.2h (CR 701.4 / 601.2h). -/
def payBeholdForProposed (g : Game) (prop : ProposedSpell) :
    Except String Game := do
  match prop.needsBehold with
  | none => return g
  | some quality =>
    let chosenPerm? := (g.permanentsOf prop.caster).find? (fun o => g.hasSubtype o quality) |>.map (·.id)
    let chosenHand? :=
      (g.player prop.caster).hand.find? (fun id =>
        (g.findObject? id).any (fun card => isDiscardableCard card && g.hasSubtype card quality))
    let some chosenId := chosenPerm?.orElse (fun _ => chosenHand?)
      | throw s!"{(g.player prop.caster).name} can no longer behold a {quality}"
    let cause := EventCause.costPayment .behold prop.caster (some prop.spellId)
    g.withProposalActionM .costAction fun g => do
      let g := g.record (GameEvent.announced g.turnNumber prop.spellId
        (costs := #[.behold chosenId]) (cause := some cause))
      return g.beholdQuality prop.caster quality (cause := some cause)

/-- Execute the sequential non-mana spell cost stages (`ProposedSpellCostStage`:
`.teamwork` → `.behold` → `.sneak` → `.finalize`), pausing across
`Pending.chooseReplacement` via `TaskFrame.work` strictly above the enclosing
`.proposalScope` (CR 601.2h / 616.1 / 734.1). -/
partial def finishProposedSpellCosts (g : Game) (stage : ProposedSpellCostStage)
    (grantPriority : Bool) : Except String Game := do
  let some prop := g.proposedSpell | return g
  if let .chooseReplacement .. := g.pending then
    return (g.change (.consecutivePasses 0)).chainWork
      (.finishProposedSpellCosts stage grantPriority)
  let prevBase := g.taskInsertBase
  let runStage (g : Game) : Except String Game := do
    match stage with
    | .teamwork =>
      if prop.teamworkPaid && !prop.teamworkCreatures.isEmpty then
        match g.tapTeamworkCreaturesForProposed prop with
        | .ok g =>
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .behold grantPriority)
          else
            g.finishProposedSpellCosts .behold grantPriority
        | .error _ =>
          g.reverseProposedSpell? (resumeContinuation := true)
      else
        g.finishProposedSpellCosts .behold grantPriority
    | .behold =>
      if prop.needsBehold.isSome then
        match g.payBeholdForProposed prop with
        | .ok g =>
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .sneak grantPriority)
          else
            g.finishProposedSpellCosts .sneak grantPriority
        | .error _ =>
          g.reverseProposedSpell? (resumeContinuation := true)
      else
        g.finishProposedSpellCosts .sneak grantPriority
    | .sneak =>
      match prop.sneakAttacker, prop.beamMeUpCreature with
      | some a, _ =>
        match g.withProposalActionM .costAction (fun g => g.paySneak prop.caster prop.spellId a) with
        | .ok g =>
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            g.finishProposedSpellCosts .finalize grantPriority
        | .error _ =>
          g.reverseProposedSpell? (resumeContinuation := true)
      | none, some cid =>
        match g.withProposalActionM .costAction (fun g => g.payBeamMeUp prop.caster prop.spellId cid) with
        | .ok g =>
          if let .chooseReplacement .. := g.pending then
            return g.chainWork (.finishProposedSpellCosts .finalize grantPriority)
          else
            g.finishProposedSpellCosts .finalize grantPriority
        | .error _ =>
          g.reverseProposedSpell? (resumeContinuation := true)
      | none, none =>
        g.finishProposedSpellCosts .finalize grantPriority
    | .finalize =>
      if prop.kind == .spell &&
          !(g.stillInGame prop.caster && (g.findObject? prop.spellId).any (fun sp =>
            sp.zone == .stack && prop.maxCastManaValue?.all (fun mx => g.objectManaValue sp ≤ mx))) then
        return (← g.reverseProposedSpell? (resumeContinuation := true))
      if prop.needsSacrificeOther then
        let excludeId := prop.sourceId.getD prop.spellId
        if (g.sacrificeCreatureOrArtifactChoices prop.caster excludeId).isEmpty then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let g := g.changes #[.pending (.sacrificePermanent prop.caster excludeId), .consecutivePasses 0]
        return g.logMsg s!"{(g.player prop.caster).name} must sacrifice an artifact or creature"
      else if prop.needsDiscardCard then
        if (g.discardableHandIds prop.caster).isEmpty then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let g := g.changes #[.pending (.discardForAdditionalCost prop.caster), .consecutivePasses 0]
        return g.logMsg s!"{(g.player prop.caster).name} must discard a card"
      else if prop.kind == .turnFaceUp then
        if !(g.stillInGame prop.caster &&
            (g.findObject? prop.spellId).any (fun o =>
              o.isOnBattlefield && o.status.faceDown && g.controlledBy o prop.caster)) then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let g := g.changes #[.pending .none, .consecutivePasses 0]
        return g.completeTurnFaceUp prop.caster prop.spellId
      else
        if !(g.stillInGame prop.caster && (g.findObject? prop.spellId).any (fun sp =>
            sp.zone == .stack && prop.maxCastManaValue?.all (fun mx => g.objectManaValue sp ≤ mx))) then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let isResCast := prop.resolutionCast
        let g := g.changes #[.pending .none, .consecutivePasses 0]
        let g := g.becomeCast prop.caster (g.object! prop.spellId) (grantPriority := grantPriority)
        if g.pending != .none || g.afterRandom != .none || g.over then
          return g
        else if isResCast then
          return (g.ensureControlOwner g.activePlayer).runUntilIdleOrPromptFwd 0
        else
          return g.resumeAfterBecomeCast
  let g1 ← runStage { g with taskInsertBase := prevBase.orElse (fun _ => some g.tasks.size) }
  return { g1 with taskInsertBase := prevBase.map (min · g1.tasks.size) }

/-- Announce `{X}`, modes, additional/optional costs, and targets of a spell
cast while an ability resolves (CR 601.2b–c), then finish casting it. A spell
that needs a target but has none can't be cast and returns to where it was
(CR 601.2c / 734.1). -/
def beginResolutionCastTargets (g : Game) (p : PlayerId) (prop : ProposedSpell) : Game :=
  let prop := { prop with resolutionCast := true }
  let g := g.change (.proposedSpell (some prop))
  let spell := g.object! prop.spellId
  let face := g.baseCard spell
  let kwFace := { face with keywords := g.proposedSpellKeywords prop spell }
  let hasMorphChoice := !prop.kickerAnnounced && g.proposalCanChooseMorph prop
  let needsKicker :=
    !prop.kickerAnnounced &&
      (kwFace.kicker.isSome || hasMorphChoice || g.proposalCanChooseImpending prop)
  if hasMorphChoice then
    g.change (.pending (.chooseKicker p))
      |>.logMsg s!"{(g.player p).name} may kick the spell (CR 702.33 / 601.2b)"
  else if prop.cost.containsX then
    g.change (.pending (.chooseX p))
      |>.logMsg s!"{(g.player p).name} must choose a value for X (CR 107.3a / 601.2b)"
  else if isModalSpellFace face then
    let tcs := g.evalLayer3 spell
    if !(effectiveSpellModes face).any (fun e =>
        let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
        g.spellModeIsChoosable p m (some prop.spellId)) &&
        !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
      g.reverseProposedSpell (resumeContinuation := true)
    else
      g.change (.pending (.chooseMode p))
        |>.logMsg s!"{(g.player p).name} must choose a mode (CR 601.2b)"
  else if face.announcesAdditionalCost then
    g.change (.pending (.chooseAdditionalCost p))
      |>.logMsg s!"{(g.player p).name} must choose an additional cost (CR 601.2b)"
  else if needsKicker then
    g.change (.pending (.chooseKicker p))
      |>.logMsg s!"{(g.player p).name} may kick the spell (CR 702.33 / 601.2b)"
  else if let some tag := nextRepeatableCostTag? kwFace prop then
    g.change (.pending (.chooseRepeatableCost p tag))
      |>.logMsg s!"{(g.player p).name} may announce how many times to pay the additional cost (CR 601.2b)"
  else if kwFace.hasGift && !prop.giftAnnounced then
    g.change (.pending (.chooseGift p))
      |>.logMsg s!"{(g.player p).name} may promise a gift (CR 702.174)"
  else if kwFace.teamwork.isSome && !prop.teamworkAnnounced then
    g.change (.pending (.chooseTeamwork p))
      |>.logMsg s!"{(g.player p).name} may pay a teamwork cost (CR 702.194)"
  else if g.proposedNeedsTarget prop then
    let zeroOk := face.allowsZeroTargets ||
      (g.currentSpellEffect spell).any (·.allowsZeroTargets) ||
      g.canSkipCurrentOptionalSlot spell
    let noLegal :=
      if g.isAura spell && (g.currentSpellEffect spell).isNone then
        (g.legalAuraTargetsOf p spell).isEmpty
      else
        (g.legalProposedTargets p spell).isEmpty ||
          (g.currentSpellEffect spell).any (fun eff =>
            eff.requiresTarget && !g.effectHasEnoughTargets p eff (some spell.id))
    if noLegal && !zeroOk then
      g.reverseProposedSpell (resumeContinuation := true)
        (extraLog := some s!"{face.name} has no legal target and can't be cast")
    else
      let what := if g.isAura spell then "a target to enchant" else "a target"
      g.change (.pending (.chooseTargets p))
        |>.logMsg s!"{(g.player p).name} must choose {what} (CR 601.2c)"
  else if prop.cost.includesManaPayment || prop.payLife > 0 || prop.needsSacrificeOther || prop.needsDiscardCard then
    g.change (.pending (.activateManaAbilities p))
      |>.logMsg s!"{(g.player p).name} may activate mana abilities (CR 601.2g)"
  else
    match g.tapTeamworkCreaturesForProposed prop with
    | .error _ => g.reverseProposedSpell (resumeContinuation := true)
    | .ok g1 =>
      if let .chooseReplacement .. := g1.pending then
        g1.chainWork (.finishProposedSpellCosts .behold false)
      else
        match g1.payBeholdForProposed prop with
        | .error _ => g.reverseProposedSpell (resumeContinuation := true)
        | .ok g =>
          let pausedPreCast := match g.pending with | .chooseReplacement .. => true | _ => false
          let g := if pausedPreCast then g else g.change (.pending .none)
          g.becomeCast p (g.object! prop.spellId) (grantPriority := false)

/-- Put a card onto the stack as an ability is resolving. Timing may be
ignored. The permission does not last after this ability finishes.
An Aura still announces a target to enchant (CR 601.2c / 303.4). -/
def castAsPartOfResolution (g : Game) (p : PlayerId) (id : ObjectId)
    (ignoreTiming := true) (withoutManaCost := true)
    (exileInstantSorceryInstead := false) (callerCheckpoint := false)
    (maxManaValue? : Option Nat := none) (onlyExplicitPerm : Bool := false)
    (grantHasteWhileControlled : Bool := false) : Game :=
  let clearCkpt (g : Game) : Game :=
    if g.hasProposalScope then g.change .clearProposalScope else g
  match g.findObject? id with
  | none => (clearCkpt g).logMsg "There is no card to cast"
  | some o =>
    if !isCastableObject o then
      (clearCkpt g).logMsg s!"{g.name o} can't be cast"
    else
    let rawFace := g.baseCard o
    let kwFace := { rawFace with keywords := g.currentKeywords o }
    let perms := g.playPermissionsFor p o
    let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
    let hasNonPayLifePerm :=
      perms.any (fun pm => !pm.payLifeEqualManaValue) ||
        (o.zone == .exile && g.mayCastExiledBySource p o)
    let rawPerm :=
      if withoutManaCost then none
      else g.paidResolutionOrigPerm? p o ignoreTiming (face? := some rawFace)
    let enforceExistingPerm := onlyExplicitPerm || o.isCopy
    let payLifeOnlyUnpayable :=
      !withoutManaCost && enforceExistingPerm && rawPerm.isNone && hasPayLifePerm && !hasNonPayLifePerm &&
        !g.canPayLife p (g.objectManaValue o)
    let forcedPerm :=
      withoutManaCost ||
        (enforceExistingPerm && hasPayLifePerm && !hasNonPayLifePerm) ||
        rawPerm.any (fun pm =>
          pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
    let hasZonePerms :=
      !perms.isEmpty || (o.zone == .exile && g.mayCastExiledBySource p o)
    let cleanPerms :=
      perms.filter (fun pm =>
        !pm.withoutManaCost && !pm.payLifeEqualManaValue && pm.prepareSource.isNone) ++
      (if o.zone == .exile && g.mayCastExiledBySource p o then
        #[{ player := p, anyMana := true }]
       else #[]) ++
      (if !withoutManaCost then
        #[{ player := p, ignoreTiming := ignoreTiming }]
       else #[])
    let morphTimingOk :=
      ignoreTiming ||
        (if hasZonePerms then
          cleanPerms.any (fun pm => pm.ignoreTiming || g.timingAllowsCast p morphSpellFace (ignorePending := true) (card? := some o))
         else
          g.timingAllowsCast p morphSpellFace (ignorePending := true) (card? := some o))
    let canMorph :=
      !forcedPerm && kwFace.morph.isSome && kwFace.kicker.isNone &&
        o.zone != .graveyard o.owner &&
        !g.spellNameForbidden "" &&
        morphTimingOk
    let frontTimingOk :=
      ignoreTiming || rawPerm.any (·.ignoreTiming) ||
        g.timingAllowsCast p rawFace (ignorePending := true) (card? := some o)
    let frontLegalExceptTiming :=
      !g.isLand o && !g.spellNameForbidden rawFace.name && g.graveyardCastThresholdMet p o.id rawFace
    if g.cantCastSpellsThisTurn p then
      (clearCkpt g).logMsg "You can't cast spells this turn (CR 101.2)"
    else if g.splitSecondOnStack then
      (clearCkpt g).logMsg s!"{g.name o} can't be cast while a spell with split second is on the stack (ruling 839)"
    else if g.combatLocksNonManaAbilities then
      (clearCkpt g).logMsg "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
    else if g.opponentsCantCastOnActiveTurn p then
      (clearCkpt g).logMsg "Opponents can't cast spells during that player's turn"
    else if payLifeOnlyUnpayable then
      (clearCkpt g).logMsg s!"{(g.player p).name} can't pay {g.objectManaValue o} life to cast {rawFace.name} (CR 119.4)"
    else if g.isLand o && !canMorph then
      (clearCkpt g).logMsg s!"{g.name o} can't be cast"
    else if !canMorph && maxManaValue?.any (fun mx => g.actualCastManaValue o rawFace > mx) then
      (clearCkpt g).logMsg s!"{rawFace.name}'s mana value exceeds {maxManaValue?.getD 0} (CR 701.57a)"
    else if !canMorph && g.spellNameForbidden rawFace.name then
      (clearCkpt g).logMsg s!"Spells named {rawFace.name} can't be cast"
    else if !canMorph && !g.graveyardCastThresholdMet p o.id rawFace then
      (clearCkpt g).logMsg s!"{rawFace.name} cannot be cast right now"
    else if !(if frontLegalExceptTiming then frontTimingOk || canMorph else canMorph) then
      (clearCkpt g).logMsg s!"{g.name o} cannot be cast now (timing)"
    else
      let name := g.name o
      let original := o
      let origSnap := g.snapshot o
      let fromGy := original.zone == .graveyard original.owner
      let freePerm? : Option PlayPermission :=
        (g.paidResolutionOrigPerm? p o ignoreTiming (face? := some rawFace)).filter (·.withoutManaCost)
      let origPerm : Option PlayPermission :=
        if withoutManaCost then
          match freePerm? with
          | some pm =>
            some { pm with
              withoutManaCost := true
              payLifeEqualManaValue := false
              ignoreTiming := pm.ignoreTiming || ignoreTiming }
          | none =>
            some { player := p, withoutManaCost := true, ignoreTiming := ignoreTiming }
        else
          some (rawPerm.getD { player := p, ignoreTiming := ignoreTiming })
      let altCostUsed :=
        withoutManaCost ||
          origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue)
      let wasCopy := original.isCopy
      let g :=
        if callerCheckpoint && g.hasProposalScope then g
        else g.pushProposalScope p (.spell false)
      (g.withFreshTaskScope fun g =>
        let (g, newId) := g.move id .stack (some p) (verb := some .cast) (actor := some p)
          (isCopy := some wasCopy)
        match (g.findObject? newId).filter (·.zone == .stack) with
        | none =>
          ((clearCkpt g).logMsg s!"{name} cannot be moved to the stack", ())
        | some spellObj =>
          let g :=
            if exileInstantSorceryInstead && fromGy then
              g.createEffect (.exileInstantSorceryInstead newId)
            else g
          let stackFace := g.baseCard spellObj
          let g := g.putStackEntry p newId
          let way : CastWay :=
            if withoutManaCost then .alternative "withoutManaCost"
            else if rawPerm.isSome then .alternative "permission"
            else .normal
          let g := g.record (GameEvent.proposed g.turnNumber newId p original.zone way)
          let g := g.logMsg s!"{(g.player p).name} casts {name} as the ability resolves"
          let preSpell := { spellObj with
            id := original.id
            zone := original.zone
            exiledBy := original.exiledBy
            controller := some p }
          -- CR 702.34a: casting as an ability resolves is never a Flashback cast, so a
          -- graveyard card (Bilbo's `mayCastFromGraveyard`) pays its normal mana cost.
          let cost := g.playManaCost preSpell stackFace (origPerm := origPerm)
            (flashback := some false)
            (explicitAltCost := false)
            (useImplicitPermissions := false)
          let lifeInstead :=
            if !withoutManaCost && origPerm.any (·.payLifeEqualManaValue) then
              g.objectManaValue spellObj
            else 0
          let needsSacrifice := (g.mandatorySacrificeFilterFor? spellObj stackFace).isSome
          (g.beginResolutionCastTargets p {
            caster := p
            cost
            spellId := newId
            original
            originalSnapshot := origSnap
            origPerm
            needsSacrificeOther := needsSacrifice
            payLife := lifeInstead
            alternativeCost := altCostUsed
            resolutionCast := true
            resolutionIgnoreTiming := ignoreTiming
            grantHasteWhileControlled
            maxCastManaValue? := maxManaValue?
          }, ())).1

/-- Cast one looked-at card as Cosmic Cube resolves, or decline (`none`). -/
def chooseCastFromLooked (g : Game) (p : PlayerId) (castId : Option ObjectId) :
    Except String Game := do
  match g.pending with
  | .mayCastFromLooked q ids maxMv =>
    if p != q then
      throw s!"Only {(g.player q).name} may choose whether to cast a spell"
    match castId with
    | none =>
      let (g, _) := g.withFreshTaskScope fun g =>
        let g := (g.change (.pending .none)).logMsg s!"{(g.player p).name} declines to cast a spell"
        let rest :=
          ids.filter (fun id =>
            match g.findObject? id with
            | some o => o.zone == .library p
            | none => false)
        let msg :=
          s!"{(g.player p).name} puts the rest on the bottom of their library in a random order"
        (if rest.isEmpty then g else g.requestOrderInto rest (.library p) msg, ())
      return (g.ensureControlOwner g.activePlayer).runUntilIdleOrPromptFwd 0
    | some id =>
      match g.mayCastFromLookedError p ids maxMv id with
      | some err => throw err
      | none =>
        -- CR 734.1 / 601.2: checkpoint while the Cosmic Cube choice is still pending, so
        -- reversing an illegal proposal restores `mayCastFromLooked`.
        let g := g.pushProposalScope p (.spell false)
        let g :=
          if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        let g := g.changes #[
          .postCastCleanup (some (.lookedBottom p id ids)),
          .pending .none
        ]
        let g := g.castAsPartOfResolution p id (callerCheckpoint := true)
        if g.pending != .none then
          return g
        else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
          let g := g.runPostCastCleanup
          return (g.ensureControlOwner g.activePlayer).runUntilIdleOrPromptFwd 0
        else if (g.followMovedToZone? id (· == .stack)).isSome then
          return (g.ensureControlOwner g.activePlayer).runUntilIdleOrPromptFwd 0
        else
          return g
  | _ => throw "Not time to choose a spell from among looked-at cards"

/-- After a trigger's targets (and any damage division) are fully announced,
prompt the next trigger that needs targets or continue the CR 603.3b
process (remaining waiting triggers, then SBAs). -/
def afterTriggerTargetsChosen (g : Game) : Game :=
  if g.over then
    let g :=
      if g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
        (if g.pending == .none || g.sbaPaused then g else g.change (.pending .none)).reverseProposedSpell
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
        (g.ensureControlOwner g.activePlayer).runUntilIdleOrPromptFwd 0
    else
      match g.triggerNeedingTargets with
      | some _ =>
        g.promptTriggerTargetsIfNeeded
      | none =>
        if g.proposedSpell.any (fun prop =>
            !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
          let g :=
            g.reverseProposedSpell (resumeContinuation := true) (alwaysGrantPriority := true)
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
          g.runUntilIdleOrPromptFwd 0

/-- Start paying the proposed activation's costs that need chosen objects,
reversing it if they can't be paid (CR 601.2h / 734.1). -/
def beginActivationPayment (g : Game) (prop : ProposedSpell) : Except String Game := do
  if g.over || !g.stillInGame prop.caster ||
      (prop.sourceId != some prop.spellId && !(g.findObject? prop.spellId).any (·.zone == .stack)) ||
      !g.sourceStillPayable prop || !g.canPayLife prop.caster prop.payLife then
    return (← g.reverseProposedSpell? (resumeContinuation := true))
  let picks := (prop.activation.map costPicksOf).getD #[]
  let allPicks := costPicksWithSacrificeOther picks prop.needsSacrificeOther
  let sacSrc :=
    prop.sacrificeSource ||
      prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
  let discSrc :=
    prop.discardSource ||
      prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
  let payable :=
    match prop.sourceId with
    | some sid =>
      allPicks.isEmpty ||
        g.costPicksPayable prop.caster (some sid) allPicks
          (tapSource := prop.tapSource)
          (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc)
    | none => true
  if !prop.choiceCostPaid then
    match prop.sourceId with
    | some sid =>
      if prop.activation.any (·.cost.exileManaSymbols?.isSome) then
        let col :=
          match g.findObject? sid <|> some prop.original with
          | some src => TextChange.applyColor (g.evalLayer3 src) .black
          | none => .black
        let allCands := (g.player prop.caster).graveyard.filter (fun id =>
          (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))
        if !payable || !g.canPayZemoBoast prop.caster allCands col then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let prompt := s!"{(g.player prop.caster).name} chooses black cards to exile from their graveyard"
        if let .chooseReplacement .. := g.pending then
          return (g.change (.consecutivePasses 0)).chainWork
            (.restorePending (.resolutionChoice prop.caster (.zemoBoastExile prop.spellId sid))
              (promptLog := some prompt))
        let g := g.changes #[
          .pending (.resolutionChoice prop.caster (.zemoBoastExile prop.spellId sid)),
          .consecutivePasses 0]
        return g.logMsg prompt
      else if let some n := prop.activation.bind (·.cost.crewPower?) then
        let exclSelf :=
          (prop.activation.map (fun a => crewExcludesSelf a.cost)).getD true
        let crewOk :=
          (g.firstPayableCrewSelection? prop.caster sid n allPicks
            (tapSource := prop.tapSource)
            (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc)
            (excludeSelf := exclSelf)).isSome
        if !payable || !crewOk then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let fallbackName :=
          if prop.originalSnapshot.name.isEmpty then g.name prop.original
          else prop.originalSnapshot.name
        let vName := ((g.findObject? sid).map g.name).getD fallbackName
        let prompt :=
          s!"{(g.player prop.caster).name} chooses untapped creatures with total power {n} or more to crew {vName}"
        if let .chooseReplacement .. := g.pending then
          return (g.change (.consecutivePasses 0)).chainWork
            (.restorePending (.resolutionChoice prop.caster (.crew prop.spellId sid n))
              (promptLog := some prompt))
        let g := g.changes #[
          .pending (.resolutionChoice prop.caster (.crew prop.spellId sid n)),
          .consecutivePasses 0]
        return g.logMsg prompt
    | none => pure ()
  if !payable then return (← g.reverseProposedSpell? (resumeContinuation := true))
  let g ← g.continueCostPicks prop picks (prop.cost.includesManaPayment || prop.choiceCostPaid)
  if g.proposedSpell.isNone && !(g.findObject? prop.spellId).any (fun o => o.zone == .stack) then
    return g
  return g.resumeAfterBecomeCast

/-- Continue after CR 601.2c: determine the total cost (601.2f), then mana
abilities (601.2g). Additional-cost *choices* are announced earlier, at 601.2b. -/
def afterTargetsChosen (g : Game) : Game :=
  match g.proposedSpell with
  | none => g
  | some _ =>
    let g := g.lockInTargetCostReduction
    match g.proposedSpell with
    | none => g
    | some prop =>
      if prop.cost.includesManaPayment || prop.payLife > 0 || prop.needsSacrificeOther ||
          prop.needsDiscardCard then
        (g.change (.pending (.activateManaAbilities prop.caster))).logMsg
          s!"{(g.player prop.caster).name} may activate mana abilities (CR 601.2g)"
      else if prop.kind == .activatedAbility then
        match g.beginActivationPayment prop with
        | .ok g => g
        | .error _ => g.reverseProposedSpell (resumeContinuation := true)
      else
        let isResCast := prop.resolutionCast
        match g.finishProposedSpellCosts .teamwork (!isResCast) with
        | .ok g => g
        | .error _ => g.reverseProposedSpell (resumeContinuation := true)

/-- After CR 601.2b additional-cost announcement, continue through optional
costs (kicker, gift, teamwork), then targets (601.2c) or cost determination (601.2f). -/
def afterAdditionalCostAnnounced (g : Game) : Game :=
  match g.proposedSpell, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
  | some prop, some spell =>
    let p := prop.caster
    let face := g.baseCard spell
    let kwFace := { face with keywords := g.proposedSpellKeywords prop spell }
    let needsKicker :=
      !prop.kickerAnnounced &&
        (kwFace.kicker.isSome || g.proposalCanChooseMorph prop || g.proposalCanChooseImpending prop)
    if needsKicker then
      (g.change (.pending (.chooseKicker p))).logMsg
        s!"{(g.player p).name} may kick the spell (CR 702.33 / 601.2b)"
    else if let some tag := nextRepeatableCostTag? kwFace prop then
      (g.change (.pending (.chooseRepeatableCost p tag))).logMsg
        s!"{(g.player p).name} may announce how many times to pay the additional cost (CR 601.2b)"
    else if kwFace.hasGift && !prop.giftAnnounced then
      (g.change (.pending (.chooseGift p))).logMsg
        s!"{(g.player p).name} may promise a gift (CR 702.174)"
    else if kwFace.teamwork.isSome && !prop.teamworkAnnounced then
      (g.change (.pending (.chooseTeamwork p))).logMsg
        s!"{(g.player p).name} may pay a teamwork cost (CR 702.194)"
    else if g.proposedNeedsTarget prop then
      let zeroOk := face.allowsZeroTargets ||
        (g.currentSpellEffect spell).any (·.allowsZeroTargets) ||
        g.canSkipCurrentOptionalSlot spell
      let noLegal :=
        if g.isAura spell && (g.currentSpellEffect spell).isNone then
          (g.legalAuraTargetsOf p spell).isEmpty
        else
          (g.legalProposedTargets p spell).isEmpty ||
            (g.currentSpellEffect spell).any (fun eff =>
              eff.requiresTarget && !g.effectHasEnoughTargets p eff (some spell.id))
      if prop.kind == .spell && noLegal && !zeroOk then
        g.reverseProposedSpell (resumeContinuation := true)
          (extraLog := some s!"{face.name} has no legal target and can't be cast")
      else
        let what := if g.isAura spell then "a target to enchant" else "a target"
        (g.change (.pending (.chooseTargets p))).logMsg
          s!"{(g.player p).name} must choose {what} (CR 601.2c)"
    else
      g.afterTargetsChosen
  | some prop, none =>
    if g.proposedNeedsTarget prop then
      (g.change (.pending (.chooseTargets prop.caster))).logMsg
        s!"{(g.player prop.caster).name} must choose a target (CR 601.2c)"
    else
      g.afterTargetsChosen
  | none, _ => g

/-- After the modes are chosen: additional costs, kicker, gift, and teamwork,
then targets (CR 601.2b–c). -/
def afterModesChosen (g : Game) (p : PlayerId) : Game :=
  match g.proposedSpell, g.proposedSpell.bind (fun prop => g.findObject? prop.spellId) with
  | some prop, some spell =>
    let face := g.baseCard spell
    let kwFace := { face with keywords := g.proposedSpellKeywords prop spell }
    let needsKicker :=
      !prop.kickerAnnounced &&
        (kwFace.kicker.isSome || g.proposalCanChooseMorph prop || g.proposalCanChooseImpending prop)
    if face.announcesAdditionalCost then
      (g.change (.pending (.chooseAdditionalCost p))).logMsg
        s!"{(g.player p).name} must choose an additional cost (CR 601.2b)"
    else if needsKicker then
      (g.change (.pending (.chooseKicker p))).logMsg
        s!"{(g.player p).name} may kick the spell (CR 702.33 / 601.2b)"
    else if let some tag := nextRepeatableCostTag? kwFace prop then
      (g.change (.pending (.chooseRepeatableCost p tag))).logMsg
        s!"{(g.player p).name} may announce how many times to pay the additional cost (CR 601.2b)"
    else if kwFace.hasGift && !prop.giftAnnounced then
      (g.change (.pending (.chooseGift p))).logMsg s!"{(g.player p).name} may promise a gift (CR 702.174)"
    else if kwFace.teamwork.isSome && !prop.teamworkAnnounced then
      (g.change (.pending (.chooseTeamwork p))).logMsg
        s!"{(g.player p).name} may pay a teamwork cost (CR 702.194)"
    else g.afterAdditionalCostAnnounced
  | _, _ => g

/-- Finish an in-game `--norandom` result: drain active tasks on the trampoline
and complete active resolutions once idle. -/
def finishHostRandom (g : Game) : Game :=
  if g.over then g.completeActiveResolutions
  else if !g.openingHandsPending && !g.players.isEmpty &&
      g.afterRandom == .none && g.pendingRandom?.isNone then
    let g := (g.ensureControlOwner g.activePlayer).runUntilIdleOrPromptFwd 0
    if g.over || (g.pending == .none && g.afterRandom == .none) then
      g.completeActiveResolutions
    else g
  else g

/-- Execute an in-game `AfterRandom` continuation (used by `finishAfterRandom`
and `PostStep.runAfterRandom`). -/
def runInGameAfterRandom (g : Game) (after : AfterRandom)
    (guardDeparted : Bool := false) : Game :=
  match after with
  | .none => g
  | .draw p n => if guardDeparted && !g.stillInGame p then g else g.draw p n
  | .gainLife p n => if guardDeparted && !g.stillInGame p then g else g.gainLife p n
  | .revealRandomCreatureThenBottom _ _ => g
  | .putOnTop p ids => g.putIdsOnTop p ids
  | .beholdUntap p landId subtype => g.beholdAndMaybeUntap p landId subtype
  | .discardRandom p =>
    if guardDeparted && !g.stillInGame p then g
    else
      let hand := g.discardableHandIds p
      if hand.isEmpty then g
      else if hand.size == 1 then g.discardFromHandRandomly p hand[0]!
      else g.changes #[.pending (.resolveRandom (.chooseObject hand)), .afterRandom (.discardRandom p)]
  | .continueInterpreter _ =>
    -- The suspended `TaskFrame.interp` frame is already on `g.tasks` and will be
    -- stepped by the enclosing trampoline once `afterRandom` is `.none`.
    g

mutual

/-- Resolve a single-object `--norandom` `.chooseObject` choice without host
priority wrapping (shared by `supplyOrder`, `.restorePending`, and
`Leaving.redirectPendingAfterLeave`). -/
partial def autoResolveSingleChooseObjectCore (g : Game) (id : ObjectId) : Game :=
  match g.afterRandom with
  | .revealRandomCreatureThenBottom controller revealed =>
    let g := g.changes #[.pending .none, .afterRandom .none]
    g.resolveRandomCreatureReveal controller revealed id
  | .discardRandom controller =>
    let g := g.changes #[.pending .none, .afterRandom .none]
    (g.discardFromHandRandomly controller id).finishAfterRandom false
  | _ =>
    (g.change (.pending .none)).finishAfterRandom false

/-- Run the stored after-action. `grantPriority` is true when the host just
supplied a `--norandom` result (the original caller is no longer on the
stack). -/
partial def finishAfterRandom (g : Game) (grantPriority : Bool) : Game :=
  if g.pregameRandom != .none then
    let pre := g.pregameRandom
    let g := g.change (.pregameRandom .none)
    match pre with
    | .none => g
    | .openingShuffles next => continueOpeningShuffles g next
    | .mulliganDraw p n =>
      if g.stillInGame p then g.draw p n (cause := some (.gameRule .mulligan)) else g
    | .mulliganQueue p rest =>
      let g :=
        if g.stillInGame p then
          g.draw p (g.player p).startingHandSize (cause := some (.gameRule .mulligan))
        else g
      executeMulliganQueue g rest
    | .setStartingPlayer i =>
      let n := g.players.size
      let i := if n == 0 then 0 else i % n
      let sp0 : PlayerId := ((g.teamMembers ⟨i⟩).find? g.stillInGame).getD ⟨i⟩
      let sp := if g.stillInGame sp0 then sp0 else g.nextLiving sp0
      let g := g.changes #[.startingPlayer sp, .priority sp]
      let g := g.logMsg s!"Starting player: {(g.player sp).name}"
      continueOpeningShuffles g 0
  else
    let after := g.afterRandom
    let g := g.change (.afterRandom .none)
    let g := g.runInGameAfterRandom after
    if grantPriority then finishHostRandom g else g

end

@[export mtg_game_auto_resolve_choose_object]
def autoResolveSingleChooseObject (g : Game) (id : ObjectId) : Game :=
  g.autoResolveSingleChooseObjectCore id

end Game
end Mtg.Engine
