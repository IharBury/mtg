import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.ActivationCosts
import Mtg.Engine.Game.ProposalReversal
import Mtg.Engine.Game.Entering

/-!
# Casting, Activation & Face-Up Completion (`Game.Casting.Completion`, CR 601 / 602 / 702.21 / 708 / 734.1)

Trampoline-draining proposal reversal (`reverseProposedSpell*With`), cost-pick
and activation extra-cost payment (`payCostPick*With`, `payActivationExtraCostsWith`),
ward driver (`stepAfterWardWith`, `afterWardResolvedWith`), face-up turning
(`turnPermanentFaceUp`, `turnPermanentsFaceUp`, `completeTurnFaceUpWith`), and
spell/ability completion (`becomeCastWith`, `becomeActivatedWith`,
`completeActivationWith`).
-/

namespace Mtg.Engine
namespace Game

/-- Core proposal reversal: unwinds the delimited `.proposalScope` checkpoint,
reapplies CR 734.1 irreversible library actions, runs deferred `postCastCleanup`,
and reports `(g, shouldDrainTasks, needsIdlePriority)` (CR 601.2 / 602.2 /
734.1–734.2). -/
def reverseProposedSpellCore?With (g : Game) (drain : TrampolineDrain) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Except String (Game × Bool × Bool) := do
  match g.proposedSpell with
  | none => return (g, false, false)
  | some prop =>
    let g := g.popNestedManaProposalScope
    let name := (g.playerName prop.caster)
    let ckpt? := g.currentProposalCheckpoint?
    let baseTriggers := (ckpt?.map (·.state.waitingTriggers.size)).getD 0
    let baseEventSize := (ckpt?.map (·.eventsSize)).getD g.events.size
    let allDeparted : Array PlayerId :=
      match ckpt? with
      | some ckpt => g.playersDepartedSinceCheckpoint ckpt
      | none => #[]
    let doReconcileDep := !skipDepartureReconcile && !allDeparted.isEmpty
    let ckptPending : Pending := (ckpt?.map (·.state.pending)).getD .none
    let postScopeDepFrames : Array TaskFrame :=
      if !doReconcileDep then #[]
      else
        match g.currentProposalScope? with
        | none => #[]
        | some (scopeEvSz, _, _) => Id.run do
          let mut scopeIdx := g.tasks.size
          for i in [0:g.tasks.size] do
            if let some f := g.tasks[i]? then
              if f.proposalScopeEventsSize? == some scopeEvSz then
                scopeIdx := i
          let mut out : Array TaskFrame := #[]
          for i in [scopeIdx + 1 : g.tasks.size] do
            if let some f := g.tasks[i]? then
              match f with
              | .sbaFixpoint _ | .driver (.concedeTail _) =>
                out := out.push (f.appendDepartedMany allDeparted)
              | _ => pure ()
          return out
    let reversed :=
      match prop.kind with
      | .spell => "the casting is reversed (CR 601.2 / 734.1)"
      | .activatedAbility => "the activation is reversed (CR 602.2 / 734.1)"
      | .turnFaceUp => "turning it face up is reversed (CR 116.2b / 702.37e / 734.1)"
      | .unlockDoor _ => "unlocking the door is reversed (CR 116.2m / 709.5 / 734.1)"
    let revKey : ReversedProposalKey :=
      match prop.kind with
      | .spell =>
        let stackSpell? := g.findObject? prop.spellId
        let baseCard := g.playBaseCard prop.original
        let isAdv := stackSpell?.any fun s =>
          s.adventurerCard.isSome &&
            (s.printed.subtypes.contains .adventure || baseCard.adventure.any (·.name == s.printed.name))
        let isOmen := !isAdv && stackSpell?.any fun s =>
          s.adventurerCard.isSome &&
            (s.printed.subtypes.contains .omen || baseCard.omenFace.any (·.name == s.printed.name))
        .spell prop.original.id isAdv isOmen
      | .activatedAbility =>
        .activatedAbility (prop.sourceId.getD prop.original.id) prop.abilityIdx
      | .turnFaceUp =>
        .turnFaceUp (prop.sourceId.getD prop.original.id)
      | .unlockDoor rightDoor =>
        .unlockDoor (prop.sourceId.getD prop.original.id) rightDoor
    let wasSuppressed := g.suppressInteractiveReplay
    let g ← g.reverseToProposalCheckpoint?With drain
    let quiet := wasSuppressed || g.suppressInteractiveReplay
    let hasUnreversedActions := g.events.size > baseEventSize
    let g := g.logMsg s!"{name} cannot pay {prop.cost}; {reversed}"
    let g :=
      if quiet || prop.resolutionCast then g
      else g.change (.proposalReversed prop.caster revKey)
    let g :=
      match extraLog with
      | some msg => g.logMsg msg
      | none => g
    let g := if g.over || quiet then g else g.runPostCastCleanup
    let g :=
      if !doReconcileDep || g.over then g
      else Id.run do
        let mut g := g
        if !g.over && g.afterRandom.player?.any (fun r => allDeparted.contains r || !g.stillInGame r) then
          g := g.change (.afterRandom .none)
        g := g.appendDepartedManyToTasks allDeparted
        let restoreCkpt := !g.sbaPaused && ckptPending != .none && g.pending == ckptPending
        if restoreCkpt then
          g := g.change (.pending .none)
          let ckptWasRandom : Bool :=
            match ckptPending with | .resolveRandom _ => true | _ => false
          if !quiet && (g.afterRandom == .none || ckptWasRandom) then
            let rBase := g.tasks.size
            g := drain (g.pushTask (.work (.restorePending ckptPending none allDeparted))) rBase
          else
            g := g.chainWork (.restorePending ckptPending none allDeparted)
        for f in postScopeDepFrames do
          g :=
            if g.sbaPaused then
              match g.currentBatch with
              | some (curBid, _) =>
                match g.indexBelowCloseBatch? curBid with
                | some _ => g.insertRestoreAfterOpenBatch f
                | none => g.chainTask f
              | none => g.chainTask f
            else g.pushTask f
        return g
    if quiet || g.suppressInteractiveReplay then
      return (g, false, false)
    let prio := g.priorityInstead prop.caster
    if g.over then
      return (if suppressPriorityGrant then g else g.completeActiveResolutions, false, false)
    if g.pending != .none || g.afterRandom != .none then
      let g :=
        if !suppressPriorityGrant && !prop.resolutionCast then g.ensureControlOwner prio else g
      return (g, false, false)
    if (resumeContinuation || doReconcileDep) && (!g.continuations.isEmpty || !g.tasks.isEmpty) then
      let g :=
        if !suppressPriorityGrant && !prop.resolutionCast then g.ensureControlOwner prio else g
      return (g, true, false)
    if g.continuations.isEmpty && g.tasks.isEmpty then
      let needsIdlePrio :=
        alwaysGrantPriority || g.waitingTriggers.size > baseTriggers ||
          hasUnreversedActions || (!g.over && g.triggerNeedingTargets.isSome)
      if suppressPriorityGrant then
        return (g, false, needsIdlePrio)
      else if needsIdlePrio then
        if !g.over && g.triggerNeedingTargets.isSome then
          let g := g.ensureControlOwner prio
          return (if alwaysGrantPriority then g else g.promptTriggerTargetsIfNeeded, false, false)
        else
          return (g.receivePriorityWith drain prio, false, false)
      else
        let g := if g.priority != prio then g.change (.priority prio) else g
        return (g, false, false)
    else
      return (g, false, false)

/-- Reverse a proposed spell or activated ability to its pre-proposal checkpoint,
preserving CR 734.1 irreversible library actions, running any deferred post-cast
cleanup, and draining enclosing tasks on the trampoline when requested
(CR 601.2 / 602.2 / 734.1–734.2). -/
def reverseProposedSpell?With (g : Game) (drain : TrampolineDrain) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Except String Game := do
  let (g, shouldDrain, _) ← g.reverseProposedSpellCore?With drain
    (resumeContinuation := resumeContinuation) (extraLog := extraLog)
    (alwaysGrantPriority := alwaysGrantPriority)
    (skipDepartureReconcile := skipDepartureReconcile)
    (suppressPriorityGrant := suppressPriorityGrant)
  if !shouldDrain then
    return g
  else
    let g := if suppressPriorityGrant then g else g.ensureControlOwner g.activePlayer
    return drain g g.activeStopDepth

/-- Non-monadic wrapper around `reverseProposedSpell?With`. -/
def reverseProposedSpellWith (g : Game) (drain : TrampolineDrain) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Game :=
  match g.reverseProposedSpell?With drain (resumeContinuation := resumeContinuation)
      (extraLog := extraLog) (alwaysGrantPriority := alwaysGrantPriority)
      (skipDepartureReconcile := skipDepartureReconcile)
      (suppressPriorityGrant := suppressPriorityGrant) with
  | .ok g' => g'
  | .error msg => g.logMsg msg

/-- Pay one or more already-validated `ids` for `pick` on `abilityId` / `sourceId`,
chaining `.payCostPickItems` if an earlier move or sacrifice pauses on
`Pending.chooseReplacement` (`pick.count >= 2`), reversing any active non-mana
proposal on failure, and returning whether every item in `ids` was paid or
queued across a replacement pause. -/
def payCostPickItemsCheckedWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (abilityId sourceId : Option ObjectId) (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game × Bool :=
  g.payCostPickItemsCheckedCore p abilityId sourceId pick ids
    (counterKinds := counterKinds)
    (onAbort := fun g0 =>
      if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
        g0.reverseProposedSpellWith drain (resumeContinuation := true)
      else g0)

/-- Pay one or more already-validated `ids` for `pick` on `abilityId` / `sourceId`,
chaining `.payCostPickItems` if an earlier move or sacrifice pauses on
`Pending.chooseReplacement` (`pick.count >= 2`) and reversing any active
non-mana proposal if payment fails. -/
def payCostPickItemsWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (abilityId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game :=
  (g.payCostPickItemsCheckedWith drain p abilityId sourceId pick ids
    (counterKinds := counterKinds)).1

/-- Whether `{Q}` (`untapSource`) has already been paid for `(sourceId, forObj)`, preferring
the explicit `ProposedSpell.untapSourcePaid` flag during an active proposal so an earlier
`CostItem.untapObjects` pick on `sourceId` (e.g. removing a stun counter on *Crackleburr*)
is never mistaken for `{Q}` itself (CR 107.6 / 701.26b / 122.1d / 601.2h). -/
private def untapSourceAlreadyPaid (g : Game) (sourceId : ObjectId)
    (forObj : Option ObjectId) (sinceIdx : Nat) : Bool :=
  match g.proposedSpell with
  | some prop =>
    if prop.sourceId == some sourceId && (forObj.isNone || forObj == some prop.spellId) then
      prop.untapSourcePaid
    else g.sourceUntappedForCost sourceId forObj sinceIdx
  | none => g.sourceUntappedForCost sourceId forObj sinceIdx

/-- Pay `pick` with `ids` for the ability `abilityId` of `sourceId`
(CR 601.2h). The power of a creature sacrificed for an ability that refers
to it is recorded on the ability (Tom, Bert, and William). -/
def payCostPickWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (abilityId sourceId : Option ObjectId) (pick : CostPick)
    (ids : Array ObjectId)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (exileGraveyardSource : Bool := false)
    (counterKinds : Array CounterKind := #[])
    (untapSource : Bool := false) : Except String Game :=
  g.withProposalActionM .costAction fun g =>
  g.withFreshTaskScopeM fun g => do
  if let .custom (.removeCounters _ kind? _ _ allowedKinds) := pick then
    g.validateRemoveCountersPick p sourceId pick kind? ids
      (tapSource := tapSource)
      (sacrificeOrExileSource := sacrificeOrExileSource)
      (discardOrExileHandSource := discardOrExileHandSource)
      (exileGraveyardSource := exileGraveyardSource)
      (counterKinds := counterKinds)
      (untapSource := untapSource)
      (allowedKinds := allowedKinds)
  else if let .custom .forage := pick then
    if ids.toList.eraseDups.length != ids.size then
      throw "Choose distinct cards to forage (CR 701.61a)"
    let allFood := ids.size == 1 && ids.all fun id =>
      (g.findObject? id).any fun o =>
        o.isOnBattlefield && g.controlledBy o p &&
          !(sacrificeOrExileSource && sourceId == some o.id) &&
          !g.cantSacrificeObject p o && g.hasSubtype o .food
    let allGy := ids.size == 3 && ids.all fun id =>
      (g.findObject? id).any fun o =>
        o.zone == .graveyard p &&
          !(exileGraveyardSource && sourceId == some o.id) &&
          isDiscardableCard o
    if !(allFood || allGy) then
      throw "To forage, exile three cards from your graveyard or sacrifice a Food (CR 701.61a)"
  else
    let countOk :=
      if pick.collectEvidenceMinMv? == some 0 then true
      else if let some (_, nonEmpty) := pick.exactTotalMv? then !nonEmpty || ids.size ≥ 1
      else if let some minN := pick.atLeastMin? then ids.size ≥ minN
      else if pick.isVariableCount then ids.size ≥ 1
      else ids.size == pick.count
    if !countOk || ids.toList.eraseDups.length != ids.size then
      let needStr :=
        if let some minN := pick.atLeastMin? then s!"{minN} or more"
        else if pick.isVariableCount then "one or more"
        else toString pick.count
      throw s!"Choose {needStr} to {pick.phrase}"
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      if !g.costPickAllows p sourceId pick o
          (tapSource := tapSource)
          (sacrificeOrExileSource := sacrificeOrExileSource)
          (discardOrExileHandSource := discardOrExileHandSource)
          (exileGraveyardSource := exileGraveyardSource)
          (untapSource := untapSource) then
        throw s!"{g.name o} can't be used to {pick.phrase}"
    if let some minMv := pick.collectEvidenceMinMv? then
      let totalMv := ids.foldl (fun s id => s + ((g.findObject? id).map g.objectManaValue).getD 0) 0
      if totalMv < minMv then
        throw s!"Collect evidence {minMv} requires cards with total mana value {minMv} or greater (got {totalMv}; CR 701.59a)"
    if let some (targetMv, nonEmpty) := pick.exactTotalMv? then
      let totalMv := ids.foldl (fun s id => s + ((g.findObject? id).map g.objectManaValue).getD 0) 0
      if (nonEmpty && ids.isEmpty) || totalMv != targetMv then
        throw s!"Choose {if nonEmpty then "one or more " else ""}objects with total mana value {targetMv} (got {totalMv})"
    if let some preds := pick.oneOfEachPreds? then
      if !g.matchesOneOfEachPreds { controller := p, sourceId } preds ids then
        throw s!"Choose {preds.size} distinct objects matching each required type to {pick.phrase}"
    if let some minTypes := pick.distinctCardTypesMin? then
      let distinctTys := ids.foldl (fun acc id =>
        match g.findObject? id with
        | some o => (g.types o).foldl (fun a ty => if a.contains ty then a else a.push ty) acc
        | none => acc) #[]
      if distinctTys.size < minTypes then
        throw s!"Choose cards with at least {minTypes} distinct card types among them (got {distinctTys.size})"
    if pick.requiresDistinctNames then
      let mut seenNames : Array String := #[]
      for id in ids do
        let nm := (g.findObject? id).map g.name |>.getD ""
        if nm.isEmpty || seenNames.contains nm then
          throw s!"Choose {pick.count} objects with different names to {pick.phrase} (CR 201.2a)"
        seenNames := seenNames.push nm
    if pick.requiresSharedCardType && ids.size ≥ 2 then
      let commonTys? : Option (Array CardType) := ids.foldl (fun acc id =>
        let tys := (g.findObject? id).map g.types |>.getD #[]
        match acc with
        | none => some tys
        | some cur => some (cur.filter (tys.contains ·))) none
      if commonTys?.all Array.isEmpty then
        throw s!"Choose {pick.count} objects that share a card type to {pick.phrase}"
    if pick.requiresSharedCreatureType && ids.size ≥ 2 then
      let commonSubs? : Option (Array CardSubtype) := ids.foldl (fun acc id =>
        let subs := ((g.findObject? id).map g.subtypes |>.getD #[]).filter CardSubtype.isCreatureType
        match acc with
        | none => some subs
        | some cur => some (cur.filter (subs.contains ·))) none
      if commonSubs?.all Array.isEmpty then
        throw s!"Choose {pick.count} creatures that share a creature type to {pick.phrase}"
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let abortMissingSource (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellWith drain (resumeContinuation := true)
    else g0
  let mut g := g
  if !sacrificeOrExileSource && pick.isBfSacRemoval then
    if let some sid := sourceId then
      if ids.contains sid then
        if let some src := g.findObject? sid then
          if src.isOnBattlefield then
            let effTap :=
              tapSource ||
                g.proposedSpell.any (fun prop =>
                  prop.sourceId == some sid &&
                    (abilityId.isNone || abilityId == some prop.spellId) && prop.tapSource)
            let effUntap :=
              g.proposedSpell.any (fun prop =>
                prop.sourceId == some sid &&
                  (abilityId.isNone || abilityId == some prop.spellId) && prop.untapSource)
            let effAb? :=
              g.proposedSpell.bind fun prop =>
                if prop.sourceId == some sid &&
                    (abilityId.isNone || abilityId == some prop.spellId) then
                  prop.activation
                else none
            let effX := (abilityId.bind g.findObject? |>.bind (·.chosenX)).getD 0
            let effRemovePlusOnes :=
              if g.proposedSpell.any (fun prop =>
                  prop.sourceId == some sid &&
                    (abilityId.isNone || abilityId == some prop.spellId) && prop.removePlusOneX) then
                effX
              else 0
            let forObj := abilityId <|> some sid
            let tapNeeded := effTap && !g.sourceTappedForCost sid forObj sinceIdx
            let untapNeeded := effUntap && !untapSourceAlreadyPaid g sid forObj sinceIdx
            let oppOnlyOk (g0 : Game) (cur : GameObject) : Bool :=
              effAb?.any (·.opponentsOnlyCanActivate) &&
                (g0.controllerOf cur).any fun ctrl => ctrl != p && !g0.areTeammates ctrl p
            let ctrlOk (g0 : Game) (cur : GameObject) : Bool :=
              g0.controlledBy cur p || effAb?.any (·.anyPlayerCanActivate) || oppOnlyOk g0 cur
            if !ctrlOk g src then
              throw "You don't control that permanent"
            if tapNeeded && untapNeeded then
              if !g.canPayBothTapAndUntapSelf src then
                throw s!"{g.name src} can't pay both \{T} and \{Q}"
            else if tapNeeded && src.status.tapped then
              throw s!"{g.name src} is already tapped"
            else if untapNeeded && !g.canUntapSelfForCost src then
              if !src.status.tapped then
                throw s!"{g.name src} is already untapped (CR 107.6)"
              else if g.hostCantBecomeUntapped src then
                throw s!"{g.name src} can't become untapped"
              else
                throw s!"{g.name src}'s stun counter can't be removed to pay \{Q}"
            if let some a := effAb? then
              g.validateSourceBattlefieldCounters p src forObj a effX effRemovePlusOnes sinceIdx
            let chainAfterUntapPause (g' : Game) (tapAfter : Bool) : Game := Id.run do
              let mut g' := g'
              let plan? := effAb?.map fun a =>
                g'.sourceCounterPlanForAbility sid forObj a effX effRemovePlusOnes sinceIdx
              if tapAfter || plan?.any (·.hasAny) then
                let p0 := plan?.getD {}
                g' := g'.chainWork
                  (.finishActivationExtraCosts p sid forObj false false p0.toExtraCostStage sinceIdx
                    p0.removeIndestructible p0.removePlusOnes? p0.loyaltyDelta? p0.putSelfCounter? tapAfter)
              return g'.chainWork (.payCostPickItems p abilityId sourceId pick ids counterKinds)
            if untapNeeded && tapNeeded && src.status.tapped then
              match g.findObject? sid with
              | some curSrc =>
                if !curSrc.isOnBattlefield || !ctrlOk g curSrc || !g.canPayBothTapAndUntapSelf curSrc then
                  return abortMissingSource g
                if g.proposedSpell.isSome then
                  g := g.changeProposal (.untapSourcePaid true)
                g := g.untapPermanent curSrc (logUntap := false) (cause := some (.costPayment .untap p forObj))
                if let .chooseReplacement .. := g.pending then
                  return chainAfterUntapPause g true
                match g.findObject? sid with
                | some curSrc2 =>
                  if !curSrc2.isOnBattlefield || !ctrlOk g curSrc2 || curSrc2.status.tapped then
                    return abortMissingSource g
                  g := g.becomeTapped curSrc2 (cause := some (.costPayment .tap p forObj))
                | none => return abortMissingSource g
              | none => return abortMissingSource g
            else
              if tapNeeded then
                match g.findObject? sid with
                | some curSrc =>
                  if !curSrc.isOnBattlefield || !ctrlOk g curSrc || curSrc.status.tapped then
                    return abortMissingSource g
                  g := g.becomeTapped curSrc (cause := some (.costPayment .tap p forObj))
                | none => return abortMissingSource g
              if untapNeeded then
                match g.findObject? sid with
                | some curSrc =>
                  if !curSrc.isOnBattlefield || !ctrlOk g curSrc || !g.canUntapSelfForCost curSrc then
                    return abortMissingSource g
                  if g.proposedSpell.isSome then
                    g := g.changeProposal (.untapSourcePaid true)
                  g := g.untapPermanent curSrc (logUntap := false) (cause := some (.costPayment .untap p forObj))
                  if let .chooseReplacement .. := g.pending then
                    return chainAfterUntapPause g false
                | none => return abortMissingSource g
            if let some a := effAb? then
              let plan := g.sourceCounterPlanForAbility sid forObj a effX effRemovePlusOnes sinceIdx
              match g.paySourceCounterSteps p sid forObj plan with
              | .done g' => g := g'
              | .failed g' _ => return abortMissingSource g'
              | .paused g' rem =>
                let mut g' := g'
                if rem.hasAny then
                  g' := g'.chainWork
                    (.finishActivationExtraCosts p sid forObj false false rem.toExtraCostStage sinceIdx
                      rem.removeIndestructible rem.removePlusOnes? rem.loyaltyDelta? rem.putSelfCounter?)
                g' := g'.chainWork (.payCostPickItems p abilityId sourceId pick ids counterKinds)
                return g'
  return g.payCostPickItemsWith drain p abilityId sourceId pick ids (counterKinds := counterKinds)

/-- Finish the remaining steps of `payActivationExtraCosts` after an earlier
counter or sacrifice step paused on `Pending.chooseReplacement` or `sbaPaused`. -/
def finishActivationExtraCostsWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (sacrificeSource exileSource : Bool)
    (stage : ActivationExtraCostStage := .sacrificeAndExile)
    (sinceIdx : Nat := 0)
    (removeIndestructible : Bool := false)
    (removePlusOnes : Option Nat := none)
    (loyaltyDelta : Option Int := none)
    (putSelfCounter? : Option CounterKind := none)
    (tapSourceAfterUntap : Bool := false) : Game := Id.run do
  if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    return g.chainWork
      (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource stage sinceIdx
        removeIndestructible removePlusOnes loyaltyDelta putSelfCounter? tapSourceAfterUntap)
  let abortOrNoop (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellWith drain (resumeContinuation := true)
    else g0
  if g.over || !g.stillInGame p then
    return abortOrNoop g
  let mut g := g
  if tapSourceAfterUntap && !g.sourceTappedForCost sourceId forObject sinceIdx then
    match g.findObject? sourceId with
    | some curSrc =>
      if !curSrc.isOnBattlefield || curSrc.status.tapped then
        return abortOrNoop g
      g := g.becomeTapped curSrc (cause := some (.costPayment .tap p forObject))
    | none => return abortOrNoop g
  let counterPlan : SourceCounterPlan :=
    match stage with
    | .removeCounters =>
      { removeIndestructible
        removePlusOnes? := removePlusOnes
        logZeroPlusOnes := true
        loyaltyDelta? := loyaltyDelta
        putSelfCounter?
        checkAlreadyPaidSince? := some sinceIdx }
    | .stunAndSacrifice =>
      { putSelfCounter? := putSelfCounter?.orElse (fun _ => some .stun), checkAlreadyPaidSince? := some sinceIdx }
    | .sacrificeAndExile | .exileOnly => {}
  if counterPlan.hasAny then
    match g.paySourceCounterSteps p sourceId forObject counterPlan with
    | .done g' => g := g'
    | .failed g' _ => return abortOrNoop g'
    | .paused g' rem =>
      if rem.hasAny || sacrificeSource || exileSource then
        return g'.chainWork
          (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource
            rem.toExtraCostStage sinceIdx rem.removeIndestructible rem.removePlusOnes?
            rem.loyaltyDelta? rem.putSelfCounter?)
      return g'
  if g.over || !g.stillInGame p then
    return abortOrNoop g
  if (stage == .removeCounters || stage == .stunAndSacrifice || stage == .sacrificeAndExile) && sacrificeSource then
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .sacrificeBf
    if !ok then return abortOrNoop g'
    g := g'
    if let .chooseReplacement .. := g.pending then
      if exileSource then
        g := g.chainWork
          (.finishActivationExtraCosts p sourceId forObject false exileSource .exileOnly sinceIdx)
      return g
  if g.over || !g.stillInGame p then
    return abortOrNoop g
  if exileSource then
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileBf
    if !ok then
      return if !sacrificeSource then abortOrNoop g' else g'
    g := g'
  return g

private def payActivationPlayerCounterCosts (g : Game) (p : PlayerId)
    (forObject : Option ObjectId) (ab : Option ActivatedAbility) : Except String Game := do
  match ab with
  | none => return g
  | some a =>
    let mut g := g
    for (k, n) in a.cost.fixedPlayerCounterCosts do
      g ← g.payPlayerCountersCost p k n (forObject := forObject)
    return g

private def activationMillCostCount (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (ab : Option ActivatedAbility) : Nat :=
  match ab with
  | none => 0
  | some a =>
    let chosenX := ((forObject.bind g.findObject?).bind (·.chosenX)).getD 0
    a.cost.items.foldl (fun acc item =>
      match item with
      | .mill v => acc + (EvalExpr.evalValue g { controller := p, sourceId := some sourceId, chosenX } v).toNat
      | _ => acc) 0

private def checkActivationMillCostPayable (g : Game) (p : PlayerId) (millReq : Nat) :
    Except String Unit := do
  if millReq > 0 && ((g.findPlayer? p).map (·.library.size)).getD 0 < millReq then
    throw s!"{g.playerName p} doesn't have {millReq} card(s) in library to mill (CR 701.17b)"

private def payActivationMillCards (g : Game) (p : PlayerId)
    (forObject : Option ObjectId) (millReq : Nat) : Except String Game := do
  if millReq == 0 then return g
  checkActivationMillCostPayable g p millReq
  let mut g := g
  for _ in [0:millReq] do
    if let some topId := (g.findPlayer? p).bind (·.library.back?) then
      let (g', _) := g.move topId (.graveyard p) none
        (verb := some .mill) (actor := some p)
        (cause := some (.costPayment .mill p forObject))
      g := g'
  return g.logMsg s!"{g.playerName p} mills {millReq} card(s) as a cost"

private def payActivationMillCost (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (ab : Option ActivatedAbility) : Except String Game :=
  payActivationMillCards g p forObject (activationMillCostCount g p sourceId forObject ab)

/-- Pay any `CostItem.discard _ .entireHand` ("Discard your hand") activation cost
(CR 701.9c: legal even if the player's hand is empty). -/
private def payActivationDiscardHandCost (g : Game) (p : PlayerId) (forObject : Option ObjectId)
    (ab : Option ActivatedAbility) : Game :=
  let hasEntireHand := ab.any fun a =>
    a.cost.items.any fun | .discard _ .entireHand => true | _ => false
  if !hasEntireHand then g
  else
    let handIds := g.discardableHandIds p
    if handIds.isEmpty then
      g.logMsg s!"{g.playerName p} discards their hand (empty)"
    else
      let discCause := EventCause.costPayment .discard p forObject
      g.withBatch (some discCause) fun g => Id.run do
        let mut g := g
        for id in handIds do
          if let some o := g.findObject? id then
            let oName := g.name o
            let (g', _) := g.move id (.graveyard o.owner) none
              (verb := some .discard) (actor := some p) (cause := some discCause)
            g := g'.logMsg s!"{g'.playerName p} discards {oName}"
        return g

@[noinline] private def payActivationNonBfExtraCosts (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (sourceId : ObjectId) (src : GameObject) (forObject : Option ObjectId)
    (payLife : Nat) (discardSource rawFromGy rawFromHand rawFromExile needsBfSource
      alreadyDiscardedFromHandForCost : Bool)
    (ab : Option ActivatedAbility) : Except String (Option Game) := do
  let abortMissingSource (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellWith drain (resumeContinuation := true)
    else g0
  if ab.any (·.cost.exileSourceFromHand) then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    let millReq := activationMillCostCount g p sourceId forObject ab
    checkActivationMillCostPayable g p millReq
    -- CR 601.2h / 602.2b: pay non-library costs (incl. self-exile) before phase-2 library mill.
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let g ← payActivationPlayerCounterCosts g p forObject ab
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileHand
    if !ok then return some (abortMissingSource g')
    return some (← payActivationMillCards g' p forObject millReq)
  if discardSource then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    let millReq := activationMillCostCount g p sourceId forObject ab
    checkActivationMillCostPayable g p millReq
    -- CR 601.2h / 602.2b: pay non-library costs (incl. self-discard) before phase-2 library mill.
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let g ← payActivationPlayerCounterCosts g p forObject ab
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject (.discardHand (ab.any (·.isCycling)))
    if !ok then return some (abortMissingSource g')
    return some (← payActivationMillCards g' p forObject millReq)
  let fromGraveyardAb := rawFromGy && !rawFromHand && !rawFromExile && !needsBfSource
  if fromGraveyardAb then
    if !(src.zone == .graveyard src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your graveyard"
    let millReq := activationMillCostCount g p sourceId forObject ab
    checkActivationMillCostPayable g p millReq
    -- CR 601.2h / 602.2b: pay all non-library costs (incl. self-exile from graveyard) first,
    -- then pay library-to-public-zone costs (mill) after the source has already been exiled.
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let g ← payActivationPlayerCounterCosts g p forObject ab
    let g := payActivationDiscardHandCost g p forObject ab
    let g ←
      if ab.any (·.cost.exileSourceFromGraveyard) then
        let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileGraveyard
        if !ok then return some (abortMissingSource g')
        pure g'
      else pure g
    return some (← payActivationMillCards g p forObject millReq)
  let fromCmdAb :=
    !discardSource && !ab.any (·.cost.exileSourceFromHand) &&
      ab.any (·.activeZones.contains .command) && !rawFromGy && !rawFromExile && !needsBfSource
  let fromHandAb :=
    !discardSource && !ab.any (·.cost.exileSourceFromHand) &&
      ab.any (·.isFromHand) && !rawFromGy && !rawFromExile && !needsBfSource
  if (fromHandAb || fromCmdAb) && !alreadyDiscardedFromHandForCost then
    let inHandOk := fromHandAb && src.zone == .hand src.owner && src.owner == p && isDiscardableCard src
    let inCmdOk := fromCmdAb && src.zone == .command && src.owner == p &&
      (!fromHandAb || !(g.baseCard src).types.isEmpty) && isDiscardableCard src
    if !inHandOk && !inCmdOk then
      throw s!"{g.name src} is not in a legal activation zone"
    if !g.canPayLife p payLife then
      throw s!"{g.playerName p} cannot pay {payLife} life"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let g ← payActivationPlayerCounterCosts g p forObject ab
    return some (← payActivationMillCost g p sourceId forObject ab)
  let fromExileAb := rawFromExile && !rawFromGy && !rawFromHand && !needsBfSource
  if fromExileAb then
    if !(src.zone == .exile && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in exile"
    if !g.canPayLife p payLife then
      throw s!"{g.playerName p} cannot pay {payLife} life"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let g ← payActivationPlayerCounterCosts g p forObject ab
    return some (← payActivationMillCost g p sourceId forObject ab)
  return none

@[noinline] private def payActivationBfExtraCosts (g : Game) (drain : TrampolineDrain)
    (p : PlayerId) (sourceId : ObjectId) (src : GameObject) (forObject : Option ObjectId)
    (sinceIdx : Nat) (tapSource untapSource sacrificeSource exileSource alreadySacrificedForCost
      alreadyDiscardedFromHandForCost : Bool)
    (payLife removePlusOnes : Nat) (ab : Option ActivatedAbility) : Except String Game := do
  let abortMissingSource (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellWith drain (resumeContinuation := true)
    else g0
  if !src.isOnBattlefield then
    if alreadySacrificedForCost || alreadyDiscardedFromHandForCost then
      if !g.canPayLife p payLife then
        throw s!"{g.playerName p} cannot pay {payLife} life"
      let g ← g.payLifeCost p payLife (forObject := forObject)
      return (← payActivationPlayerCounterCosts g p forObject ab)
    throw "The source is no longer on the battlefield"
  let oppOnlyOk (g0 : Game) (cur : GameObject) : Bool :=
    ab.any (·.opponentsOnlyCanActivate) &&
      (g0.controllerOf cur).any fun ctrl => ctrl != p && !g0.areTeammates ctrl p
  let ctrlOk (g0 : Game) (cur : GameObject) : Bool :=
    g0.controlledBy cur p || ab.any (·.anyPlayerCanActivate) || oppOnlyOk g0 cur
  if !ctrlOk g src && !alreadySacrificedForCost then
    throw "You don't control that permanent"
  let tapNeeded := tapSource && !g.sourceTappedForCost sourceId forObject sinceIdx
  let untapNeeded := untapSource && !untapSourceAlreadyPaid g sourceId forObject sinceIdx
  if tapNeeded && untapNeeded then
    if !g.canPayBothTapAndUntapSelf src then
      throw s!"{g.name src} can't pay both \{T} and \{Q}"
  else if tapNeeded && src.status.tapped then
    throw s!"{g.name src} is already tapped"
  else if untapNeeded && !g.canUntapSelfForCost src then
    if !src.status.tapped then
      throw s!"{g.name src} is already untapped (CR 107.6)"
    else if g.hostCantBecomeUntapped src then
      throw s!"{g.name src} can't become untapped"
    else
      throw s!"{g.name src}'s stun counter can't be removed to pay \{Q}"
  if !g.canPayLife p payLife then
    throw s!"{g.playerName p} cannot pay {payLife} life"
  if let some a := ab then
    for (k, n) in a.cost.fixedPlayerCounterCosts do
      if !g.canPayPlayerCounters p k n then
        throw s!"{g.playerName p} cannot pay {k.countersPhrase n}"
  let chosenX := ((forObject.bind g.findObject?).bind (·.chosenX)).getD 0
  if let some a := ab then
    g.validateSourceBattlefieldCounters p src forObject a chosenX removePlusOnes sinceIdx
  let millReq := activationMillCostCount g p sourceId forObject ab
  checkActivationMillCostPayable g p millReq
  let mut g := g
  g := (← g.payLifeCost p payLife (forObject := forObject))
  g := (← payActivationPlayerCounterCosts g p forObject ab)
  if let some a := ab then
    if a.cost.exileGrantor then
      match g.proposedSpell.bind (·.grantorId?) with
      | some gid =>
        let (g', ok) := g.paySourceZoneRemoval p gid forObject .exileBf
        if !ok then return abortMissingSource g'
        g := g'
      | none => return abortMissingSource g
    if a.cost.tapGrantor then
      match g.proposedSpell.bind (·.grantorId?) with
      | some gid =>
        match g.findObject? gid with
        | some go =>
          if !go.isOnBattlefield || !g.controlledBy go p || go.status.tapped then
            return abortMissingSource g
          g := g.becomeTapped go (cause := some (.costPayment .tap p forObject))
        | none => return abortMissingSource g
      | none => return abortMissingSource g
    g := payActivationDiscardHandCost g p forObject ab
  let chainAfterUntapPause (g' : Game) (tapAfter : Bool) : Game :=
    let plan? := ab.map fun a =>
      g'.sourceCounterPlanForAbility sourceId forObject a chosenX removePlusOnes sinceIdx
    if tapAfter || plan?.any (·.hasAny) || sacrificeSource || exileSource then
      let p0 := plan?.getD {}
      g'.chainWork
        (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource
          p0.toExtraCostStage sinceIdx p0.removeIndestructible p0.removePlusOnes?
          p0.loyaltyDelta? p0.putSelfCounter? tapAfter)
    else g'
  if untapNeeded && tapNeeded && src.status.tapped then
    match g.findObject? sourceId with
    | some curSrc =>
      if !curSrc.isOnBattlefield || !ctrlOk g curSrc || !g.canPayBothTapAndUntapSelf curSrc then
        return abortMissingSource g
      if g.proposedSpell.isSome then
        g := g.changeProposal (.untapSourcePaid true)
      g := g.untapPermanent curSrc (logUntap := false) (cause := some (.costPayment .untap p forObject))
      if let .chooseReplacement .. := g.pending then
        return chainAfterUntapPause g true
      match g.findObject? sourceId with
      | some curSrc2 =>
        if !curSrc2.isOnBattlefield || !ctrlOk g curSrc2 || curSrc2.status.tapped then
          return abortMissingSource g
        g := g.becomeTapped curSrc2 (cause := some (.costPayment .tap p forObject))
      | none => return abortMissingSource g
    | none => return abortMissingSource g
  else
    if tapNeeded then
      match g.findObject? sourceId with
      | some curSrc =>
        if !curSrc.isOnBattlefield || !ctrlOk g curSrc || curSrc.status.tapped then
          return abortMissingSource g
        g := g.becomeTapped curSrc (cause := some (.costPayment .tap p forObject))
      | none => return abortMissingSource g
    if untapNeeded then
      match g.findObject? sourceId with
      | some curSrc =>
        if !curSrc.isOnBattlefield || !ctrlOk g curSrc || !g.canUntapSelfForCost curSrc then
          return abortMissingSource g
        if g.proposedSpell.isSome then
          g := g.changeProposal (.untapSourcePaid true)
        g := g.untapPermanent curSrc (logUntap := false) (cause := some (.costPayment .untap p forObject))
        if let .chooseReplacement .. := g.pending then
          return chainAfterUntapPause g false
      | none => return abortMissingSource g
  if let some a := ab then
    g := (← payActivationMillCards g p forObject millReq)
    let plan := g.sourceCounterPlanForAbility sourceId forObject a chosenX removePlusOnes sinceIdx
    if plan.hasAny then
      match g.paySourceCounterSteps p sourceId forObject plan with
      | .done g' => g := g'
      | .failed g' _ => return abortMissingSource g'
      | .paused g' rem =>
        if rem.hasAny || sacrificeSource || exileSource then
          g := g'.chainWork
            (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource
              rem.toExtraCostStage sinceIdx rem.removeIndestructible rem.removePlusOnes?
              rem.loyaltyDelta? rem.putSelfCounter?)
        else
          g := g'
        return g
  return g.finishActivationExtraCostsWith drain p sourceId forObject sacrificeSource exileSource
    .sacrificeAndExile (sinceIdx := sinceIdx)

/-- Pay `{T}`, `{Q}`, life, discard, and/or sacrifice the source, and the source's
counter costs, as part of an activation cost (CR 107.6 / 601.2h / 118.3b / 702.29).
Costs paid with chosen objects are paid by `payCostPickWith`. -/
def payActivationExtraCostsWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceId : ObjectId)
    (tapSource sacrificeSource : Bool) (payLife : Nat := 0)
    (discardSource : Bool := false)
    (ab : Option ActivatedAbility := none) (removePlusOnes : Nat := 0)
    (forObject? : Option ObjectId := none)
    (untapSource : Bool := false) :
    Except String Game :=
  g.withProposalActionM .costAction fun g =>
  g.withFreshTaskScopeM fun g => do
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let forObject := forObject? <|> g.proposedSpell.map (·.spellId) <|> some sourceId
  let exileSource := ab.any (·.cost.exileSourceFromBattlefield)
  let sacrificeOrExileSource :=
    sacrificeSource || exileSource || ab.any (·.cost.sacrificeSource)
  let rawFromGy := ab.any (·.isFromGraveyard)
  let rawFromHand := discardSource || ab.any (·.isFromHand)
  let rawFromExile := ab.any (·.isFromExile)
  let needsBfSource :=
    tapSource || untapSource || sacrificeOrExileSource || removePlusOnes > 0 || ab.any (·.needsBattlefieldSource)
  if (rawFromGy && rawFromHand) || (rawFromGy && rawFromExile) || (rawFromHand && rawFromExile) ||
      ((rawFromGy || rawFromHand || rawFromExile) && needsBfSource) then
    throw "Ability cost cannot be paid from that zone"
  let hasUnpaidBfSourceCost : Bool :=
    (tapSource && !g.sourceTappedForCost sourceId forObject sinceIdx) ||
      (untapSource && !untapSourceAlreadyPaid g sourceId forObject sinceIdx) ||
      (ab.any (·.cost.exertsSelf) && !g.sourceExertedForCost sourceId forObject sinceIdx) ||
      (sacrificeOrExileSource && !g.sourceSacrificedForCost sourceId forObject sinceIdx) ||
      exileSource ||
      (ab.any (·.cost.isLoyalty) &&
        !(g.proposedSpell.any (·.loyaltyPaid) ||
          g.sourceCounterCostPaidFor sourceId forObject .loyalty (some .loyalty) sinceIdx)) ||
      ((removePlusOnes > 0 || ab.any (fun a => a.cost.removeAnyNumberPlusOne || a.cost.removeOneOrMorePlusOne)) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .plusOnePlusOne) sinceIdx) ||
      (ab.any (·.cost.removeStoryCounter) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .story) sinceIdx) ||
      (ab.any (·.cost.removeIndestructibleCounter) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .indestructible) sinceIdx) ||
      ab.any (fun a =>
        a.cost.otherSelfCounterRemovals.any fun (k, _) =>
          !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some k) sinceIdx) ||
      (ab.any (fun a =>
        match a.cost.putSelfCounterOnSource? with
        | some k => !g.sourceCounterCostPaidFor sourceId forObject .putCounters (some k) sinceIdx
        | none => false))
  let alreadySacrificedForCost :=
    !sacrificeOrExileSource && !discardSource && !rawFromGy && !rawFromHand && !rawFromExile &&
      (g.sourceSacrificedForCost sourceId forObject sinceIdx ||
        (!hasUnpaidBfSourceCost && g.sourceRemovedByCostSince p sourceId sinceIdx))
  let alreadyDiscardedFromHandForCost :=
    !sacrificeOrExileSource && !discardSource && !rawFromGy && !rawFromExile && !needsBfSource &&
      ab.any (·.isFromHand) &&
      !ab.any (·.cost.exileSourceFromHand) &&
      g.sourceDiscardedFromHandForCost sourceId forObject sinceIdx
  let some src := g.findObject? sourceId | do
    if alreadySacrificedForCost || alreadyDiscardedFromHandForCost then
      if !g.canPayLife p payLife then
        throw s!"{g.playerName p} cannot pay {payLife} life"
      let g ← g.payLifeCost p payLife (forObject := forObject)
      return (← payActivationPlayerCounterCosts g p forObject ab)
    throw "The source is no longer in play"
  if let some g' ← payActivationNonBfExtraCosts g drain p sourceId src forObject payLife
      discardSource rawFromGy rawFromHand rawFromExile needsBfSource
      alreadyDiscardedFromHandForCost ab then
    return g'
  payActivationBfExtraCosts g drain p sourceId src forObject sinceIdx tapSource untapSource sacrificeSource
    exileSource alreadySacrificedForCost alreadyDiscardedFromHandForCost payLife removePlusOnes ab

private def insertAfterWardDriver (g : Game) : Game :=
  let scopeFloor : Nat := Id.run do
    let mut i := g.tasks.size
    while i > 0 do
      i := i - 1
      if (g.tasks[i]?).any (·.isProposalScope) then return i + 1
    return 0
  let hasAfterWardAboveScope : Bool :=
    (g.tasks.extract scopeFloor g.tasks.size).any fun
      | .driver .afterWard => true
      | _ => false
  if hasAfterWardAboveScope then g
  else
    let insertAt : Nat := Id.run do
      for i in [scopeFloor : g.tasks.size] do
        if (g.tasks[i]?).any (!·.isDriver) then return i
      return g.tasks.size
    let g' := g.change (.insertTask insertAt (.driver .afterWard))
    match g.taskInsertBase with
    | some b => if insertAt <= b then { g' with taskInsertBase := some (b + 1) } else g'
    | none => g'

/-- Trampoline step for `ControlDriver.afterWard` (CR 702.21a / 608.2n):
complete active resolutions, reopen deferred exile/free-copy casts, reverse any
orphaned proposal, prompt trigger targets, and hand off to priority once idle. -/
def stepAfterWardWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g :=
    match g.pending with
    | .payWard .. => g.change (.pending .none)
    | _ => g
  if g.over then
    let g :=
      if g.proposedSpell.any (fun prop =>
          !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
        (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
          (resumeContinuation := true) (alwaysGrantPriority := true)
      else g
    g.completeActiveResolutions
  else if g.pending != .none || g.afterRandom != .none then
    if g.proposedSpell.isSome then g.insertAfterWardDriver
    else if g.hasControlOwner then g else g.insertBottomDriver .afterWard
  else if g.proposedSpell.isNone &&
      (g.pendingMayCastFromExile.isSome || g.pendingFreeCopies.isSome) then
    let g := g.reopenDeferredExileCasts
    if g.over then g.completeActiveResolutions
    else g.chainTask (.driver .afterWard)
  else
    let g := g.completeActiveResolutions
    if g.over then g
    else if g.pending != .none || g.afterRandom != .none || !g.continuations.isEmpty then
      if g.proposedSpell.isSome then g.insertAfterWardDriver
      else if g.hasControlOwner then g else g.insertBottomDriver .afterWard
    else if g.triggerNeedingTargets.isSome then
      let g := g.ensureControlOwner g.activePlayer
      g.promptTriggerTargetsIfNeeded
    else if g.proposedSpell.any (fun prop =>
        !g.stillInGame prop.caster || (g.findObject? prop.spellId).isNone) then
      let g :=
        (if g.pending == .none then g else g.change (.pending .none)).reverseProposedSpellWith drain
          (resumeContinuation := true) (alwaysGrantPriority := true)
      if !g.over && g.pending == .none && g.continuations.isEmpty &&
          g.triggerNeedingTargets.isSome then
        g.promptTriggerTargetsIfNeeded
      else g
    else if g.proposedSpell.isSome then g
    else
      g.ensureControlOwner g.activePlayer

/-- Clear `.payWard` once a ward cost is paid or declined, queueing
`ControlDriver.afterWard` above any active `.proposalScope` boundary and below
active `.work`/`.interp` frames, then draining the trampoline (CR 702.21a / 608.2n). -/
def afterWardResolvedWith (g : Game) (drain : TrampolineDrain) : Game :=
  let g :=
    match g.pending with
    | .payWard .. => g.change (.pending .none)
    | _ => g
  let g := g.insertAfterWardDriver
  drain g 0

/-- Run post-cast cleanup, offer any remaining `pendingMayCastFromExile` or
`pendingFreeCopies` casts, and ensure an enclosing priority driver runs when
`grantPriority` is true (CR 601.2i / 117.3c). -/
def finishPostCastWith (g : Game) (drain : TrampolineDrain) (p : PlayerId)
    (grantPriority : Bool := true) : Game :=
  let g := g.runPostCastCleanup
  -- Reopen multi-cast resolution offer after this cast finishes (preserving saved spec).
  let g : Game := g.reopenPendingMayCastFromExile (restrictToPlayer? := some p)
  -- Uldaros Theorix: offer the remaining copies until none can be cast.
  let g : Game := g.reopenPendingFreeCopies (restrictToPlayer? := some p)
  if !grantPriority || g.over then g
  else g.ensureControlOwnerAndDrainIfIdleWith drain p

def becomeCastWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (spell : GameObject)
    (grantPriority : Bool := true) : Game :=
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishBecomeCast p spell.id grantPriority)
  else
    let grantSuspendHaste :=
      g.proposedSpell.any (fun prop => prop.spellId == spell.id && prop.grantHasteWhileControlled)
    let grantStragoHasteSac :=
      g.proposedSpell.any (fun prop => prop.spellId == spell.id &&
        (prop.grantCreatureHasteAndEndStepSacrifice || prop.origPerm.any (·.grantCreatureHasteAndEndStepSacrifice)))
    let ownerDrawPerm :=
      g.proposedSpell.any (fun prop => prop.spellId == spell.id &&
        prop.origPerm.any (·.ownerDrawsOnPlay))
    let dealDamageEachPlayerPerm? : Option (Nat × Option ObjectId) :=
      g.proposedSpell.bind fun prop =>
        if prop.spellId == spell.id then
          prop.origPerm.bind fun pm =>
            if pm.dealDamageToEachPlayerOnPlay > 0 then
              some (pm.dealDamageToEachPlayerOnPlay, pm.dealDamageSourceId?)
            else none
        else none
    let permEntersTapped :=
      g.proposedSpell.any (fun prop => prop.spellId == spell.id &&
        (prop.permEntersTapped || prop.origPerm.any (·.entersTapped)))
    let staticGrantHaste :=
      g.proposedSpell.any (fun prop => prop.spellId == spell.id && prop.staticGrantHaste)
    let staticGyOnceSrc? :=
      g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.staticGyOnceSourceId? else none)
    let grantDieExileGainLife? :=
      g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.grantDieExileGainLife? else none)
    let staticEnterCounter? :=
      g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.staticEnterCounter? else none)
    let staticEnterAddSubtype? :=
      g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.staticEnterAddSubtype? else none)
    let consumedGyRuleEffectId? :=
      g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.consumedGyRuleEffectId? else none)
    let reflexiveFoodSrc? : Option GameObject :=
      g.proposedSpell.bind fun prop =>
        if prop.spellId == spell.id && prop.original.zone == .library p then
          g.staticPlayReflexiveFoodSource? p prop.original .library
        else none
    let grantExileOnLeave : Bool :=
      g.proposedSpell.any fun prop =>
        prop.spellId == spell.id && prop.original.zone == .graveyard p &&
          g.staticPlayExileOnLeave? p prop.original .graveyard
    let muldrothaSlot? :=
      g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.muldrothaSlot? else none)
    let paidWaterbend :=
      g.proposedSpell.any (fun prop => prop.spellId == spell.id && prop.waterbendActive)
    let auguryUsedSlotId? : Option ObjectId :=
      (g.proposedSpell.bind fun prop => if prop.spellId == spell.id then prop.augurySlot? else none).orElse fun _ =>
        match g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.origPerm.bind (·.onePerNonlandCardTypeGroup?) else none) with
        | none => none
        | some base =>
          (g.types spell).findSome? fun ct =>
            if ct != .land && !g.optionalOnceUsedThisTurn ⟨base + Game.cardTypeSlotOffset ct⟩ then
              some ⟨base + Game.cardTypeSlotOffset ct⟩
            else none
    let freeCopiesBudget? : Option Nat :=
      g.proposedSpell.bind (fun prop => if prop.spellId == spell.id then prop.freeCopiesBudget? else none)
    let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
    let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
    let g := g.changes (clearProp ++ clearCkpt ++ #[EngineChange.castingFromTop false])
    let g :=
      match freeCopiesBudget?, g.pendingFreeCopies with
      | some preBudget, some (q, rest, savedBudget, castsLeft) =>
        let actualMv := g.objectManaValue ((g.findObject? spell.id).getD spell)
        let remainingBudget := preBudget - actualMv
        if remainingBudget != savedBudget then
          let nextSpec? :=
            g.pendingFreeCopiesSpec.map fun bs =>
              nextFreeCopiesSpec (some bs) rest remainingBudget castsLeft
          g.change (.pendingFreeCopies (some (q, rest, remainingBudget, castsLeft)) nextSpec?)
        else g
      | _, _ => g
    let g :=
      match auguryUsedSlotId? with
      | some slotId => g.record (GameEvent.optionalOnceActed g.turnNumber p slotId)
      | none => g
    let g :=
      if paidWaterbend then
        g.record (GameEvent.bent g.turnNumber p .waterbend (.costPayment .waterbend p (some spell.id)))
      else g
    let g :=
      match staticGyOnceSrc? with
      | some srcId => g.record (GameEvent.optionalOnceActed g.turnNumber p srcId)
      | none => g
    let g :=
      match consumedGyRuleEffectId? with
      | some eid => g.expireEffectById eid (cause := some (.gameRule .spellCast))
      | none => g
    let g :=
      match muldrothaSlot? with
      | some (mId, ct) => g.record (GameEvent.muldrothaTypeUsed g.turnNumber p mId ct)
      | none => g
    let g :=
      match grantDieExileGainLife? with
      | some lifeGain =>
        g.createEffect
          (.layered (.objects #[spell.id])
            (.abilities { triggeredAbilities := #[serraParagonDieTrigger lifeGain] } .none)
            (.whileInZone spell.id .stack))
          (cause := some (.gameRule .spellCast))
      | none => g
    let g :=
      if grantExileOnLeave then
        g.createEffect
          (.replacement
            { id := { kind := .exileIfLeavesBattlefield, object := some spell.id }
              source := some spell.id
              affectedPlayer := p
              kind := .exileIfLeavesBattlefield spell.id }
            (.whileInZone spell.id .stack))
          (cause := some (.gameRule .spellCast))
      else g
    let g :=
      match reflexiveFoodSrc? with
      | some srcObj =>
        if g.stillInGame p then
          let foodEff : Effect := { body := Instruction.createTokensFixed .food 1 }
          let foodAb : TriggeredAbility := TriggeredAbility.ofPattern .thisEnters foodEff.body (word := .when)
          g.recordReflexiveTrigger {
            controller := p
            source := srcObj
            ability := foodAb
            pattern := foodAb.pattern
            causeId := some spell.id
            cause := some spell
            causeController := some p
            eventCause := some (.gameRule .spellCast)
            abilityEffect := some foodEff
            isReflexive := true
            checked := true }
        else g
      | none => g
    let g :=
      match staticEnterCounter? with
      | some ck =>
        g.createEffect
          (.replacement
            { id := { kind := .entersWithExtraCounters, object := some spell.id }
              source := some spell.id
              affectedPlayer := p
              kind := .entersWithExtraCounters (some spell.id) ck 1 }
            (.whileInZone spell.id .stack))
          (cause := some (.gameRule .spellCast))
      | none => g
    let g :=
      match staticEnterAddSubtype? with
      | some sub =>
        g.createEffect
          (.layered (.objects #[spell.id]) (.types .add #[] #[sub] #[])
            (.whileInZone spell.id .stack))
          (cause := some (.gameRule .spellCast))
      | none => g
    let g :=
      if grantSuspendHaste && g.isCreature spell then
        g.createEffect
          (.layered (.objects #[spell.id]) (.abilities { keywords := #[Keyword.haste] } .none)
            (.whileControlledBy spell.id p))
          (cause := some (.gameRule .spellCast))
      else g
    let g :=
      if grantStragoHasteSac && g.isCreature spell then
        g.createEffect
          (.layered (.objects #[spell.id])
            (.abilities { keywords := #[Keyword.haste], triggeredAbilities := #[endStepSacrificeThisTrigger] } .none)
            (.whileInZone spell.id .stack))
          (cause := some (.gameRule .spellCast))
      else g
    let g :=
      if ownerDrawPerm && g.stillInGame p then
        let drawEff : Effect := { body := .player (.drawCards (.ownerOf .triggerSubject) (.const 1)) }
        let drawAb : TriggeredAbility := TriggeredAbility.ofPattern .thisEnters drawEff.body (word := .whenever)
        g.recordReflexiveTrigger {
          controller := p
          source := spell
          ability := drawAb
          pattern := drawAb.pattern
          causeId := some spell.id
          cause := some spell
          causeController := some spell.owner
          eventCause := some (.gameRule .spellCast)
          abilityEffect := some drawEff
          isReflexive := true
          checked := true }
      else g
    let g :=
      match dealDamageEachPlayerPerm? with
      | some (dmgAmt, srcId?) =>
        if g.stillInGame p then
          let srcObj := (srcId?.bind g.damageSourceById?).getD spell
          let dmgEff : Effect := { body := .damage (.deal .this (.players .eachPlayer) (.const (Int.ofNat dmgAmt))) }
          let dmgAb : TriggeredAbility := TriggeredAbility.ofPattern .thisEnters dmgEff.body (word := .when)
          g.recordReflexiveTrigger {
            controller := p
            source := srcObj
            ability := dmgAb
            pattern := dmgAb.pattern
            causeId := some spell.id
            cause := some spell
            causeController := some p
            eventCause := some (.gameRule .spellCast)
            abilityEffect := some dmgEff
            isReflexive := true
            checked := true }
        else g
      | none => g
    let g :=
      if staticGrantHaste && g.isCreature spell then
        g.createEffect
          (.layered (.objects #[spell.id]) (.abilities { keywords := #[Keyword.haste] } .none)
            .untilEndOfTurn)
          (cause := some (.gameRule .spellCast))
      else g
    let g :=
      if permEntersTapped then
        g.createEffect
          (.replacement
            { id := { kind := .entersTappedSelf, object := some spell.id }
              source := some spell.id
              affectedPlayer := p
              kind := .entersTappedSelf spell.id }
            (.whileInZone spell.id .stack))
          (cause := some (.gameRule .spellCast))
      else g
    -- CR 601.2 (Lifestream's Blessing / Steer Clear): snapshot greatest power among creatures
    -- and all subtypes among permanents caster controlled as this spell was cast.
    let g :=
      if !GameEvent.isUncastStackCopy g.events spell.id then
        let maxPow : Int := g.battlefield.foldl (fun acc o =>
          if g.controlledBy o p && g.isCreature o then max acc (g.power o) else acc) 0
        let ctrlSubs : Array CardSubtype := g.battlefield.foldl (fun acc o =>
          if g.controlledBy o p then
            (g.subtypes o).foldl (fun a s => if a.contains s then a else a.push s) acc
          else acc) #[]
        let g := g.changeObject spell.id (.castTimeMaxPower (some maxPow))
        g.changeObject spell.id (.castTimeControlledSubtypes ctrlSubs)
      else g
    let g := g.logMsg s!"{g.playerName p} casts {g.name spell}"
    -- Emrakul, the Exigent Doom: the granted mana ability lasts until the card
    -- is cast from exile, so it can help pay for that spell (ruling 729).
    let g := g.battlefield.foldl (fun g land =>
      (g.colorlessGrantUntilCast land).foldl (fun g cid =>
        if g.followMoved cid == spell.id then
          g.expireEffect (.colorlessGrantUntilCast land.id cid)
        else g) g) g
    -- Theorist's Proxy: the next spell this player casts this turn.
    let g :=
      if g.nextSpellCantBeCountered p && !GameEvent.isUncastStackCopy g.events spell.id then
        let g := g.expireEffect (.nextSpellCantBeCounteredThisTurn p)
        (g.createEffect (.uncounterableThisCast spell.id)).logMsg
          s!"{g.name spell} can't be countered"
      else g
    -- Progenitor's Icon / Scout's Warning (ruling 4925): consume all matching
    -- next-spell-has-flash effects on the very next matching spell cast.
    let g :=
      if !GameEvent.isUncastStackCopy g.events spell.id then
        let matchingFlashIds := g.activeEffects.filterMap fun (eid, eff) =>
          match eff with
          | .playerRule q (.nextSpellHasFlash spellPred) d =>
            if q == p && g.durationActive d &&
              (match spellPred with
               | .anyObject => true
               | _ => EvalExpr.evalObjectPred g { controller := p } (.live spell) spellPred) then
              some eid
            else none
          | _ => none
        matchingFlashIds.foldl (fun g eid => g.expireEffectById eid (cause := some (.gameRule .spellCast))) g
      else g
    -- Mutated Cultist / Marshland Bloodcaster: consume matching next-spell-cost-less
    -- and next-spell-pay-life-equal-MV effects on the very next matching spell cast (OTC ruling 10896).
    let g :=
      if !GameEvent.isUncastStackCopy g.events spell.id then
        let matchingCostIds := g.activeEffects.filterMap fun (eid, eff) =>
          match eff with
          | .playerRule q (.nextSpellCostLess spellPred _) d
          | .playerRule q (.nextSpellFree spellPred) d
          | .playerRule q (.nextSpellPayLifeEqualManaValue spellPred) d =>
            if q == p && g.durationActive d &&
              (match spellPred with
               | .anyObject => true
               | _ => EvalExpr.evalObjectPred g { controller := p } (.live spell) spellPred) then
              some eid
            else none
          | _ => none
        matchingCostIds.foldl (fun g eid => g.expireEffectById eid (cause := some (.gameRule .spellCast))) g
      else g
    let g := g.putCastTriggersOnStack p spell
    -- Study Hall: "When you spend this mana to cast your commander, scry X, where X is
    -- the number of times it's been cast from the command zone this game" (CR 603.7 / 903.8).
    let g :=
      if spell.isCommander && spell.owner == p then
        let studyUnits := GameEvent.riderManaUnitCountSpentOn g.currentGameEvents spell.id .onCommanderCastScryCount
        let cmdCasts := GameEvent.commanderCastCountFromCommand g.currentGameEvents p
        if studyUnits > 0 && cmdCasts > 0 then
          let scryAb : TriggeredAbility :=
            { word := .when
              pattern := .castSpell .you .anyObject
              effect := { body := .player (.scry .you (.const cmdCasts)) } }
          let fakeSrc : GameObject :=
            { id := noSourceSentinelId, owner := p, controller := some p, zone := .battlefield,
              printed := { name := "Study Hall" } }
          (List.range studyUnits).foldl (fun g _ =>
            g.putTriggeredAbilityOnStack p fakeSrc scryAb "triggered ability"
              (eventCause := some (.gameRule .triggeredAbility))) g
        else g
      else g
    -- Sunken Palace: "When you spend this mana to cast a spell or activate an ability,
    -- copy that spell or ability. You may choose new targets for the copy." (CR 106.6 / 603.7).
    let g :=
      let sunkenUnits := GameEvent.riderManaUnitCountSpentOn g.events spell.id .copySpellOrAbility
      if sunkenUnits > 0 then
        let copyAb : TriggeredAbility :=
          { word := .when
            pattern := .castSpell .you .anyObject
            effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true none false false none none true #[] none) } }
        let fakeSrc : GameObject :=
          { id := noSourceSentinelId, owner := p, controller := some p, zone := .battlefield,
            printed := { name := "Sunken Palace" } }
        (List.range sunkenUnits).foldl (fun g _ =>
          g.putTriggeredAbilityOnStack p fakeSrc copyAb "triggered ability"
            (cause := some spell) (causeId := some spell.id)
            (eventCause := some (.gameRule .triggeredAbility))) g
      else g
    -- Forger's Foundry: "When you spend this mana to cast an instant or sorcery spell with
    -- mana value 3 or less, you may exile that spell instead of putting it into its owner's
    -- graveyard as it resolves." (CR 106.6 / 603.7 / OTC rulings 11023, 11052).
    let g :=
      let foundryRiders := GameEvent.onCastMayExileRidersSpentOn g.events spell.id
      if foundryRiders.isEmpty then g
      else
        let spTypes := g.types spell
        let spSupers := g.supertypes spell
        let spSubs := g.subtypes spell
        let spMv := g.objectManaValue spell
        let spHasX := (g.baseCard spell).manaCost.containsX
        let spColorless := (g.colors spell).isColorless
        foundryRiders.foldl (fun g (srcId?, pred) =>
          if pred.satisfies spTypes spSupers spSubs spell.isCommander spMv spHasX spColorless then
            let exileAb : TriggeredAbility :=
              { word := .when
                pattern := .castSpell .you .anyObject
                effect := {
                  body := .optional .you none
                    (.installEffect (.applyReplacement .untilEndOfTurn
                      (.exileSpellOnResolve .triggerSubject none false))) .noop 1
                } }
            let srcObj : GameObject :=
              match srcId?.bind g.findObject? with
              | some o => o
              | none =>
                { id := srcId?.getD noSourceSentinelId, owner := p, controller := some p,
                  zone := .battlefield, printed := { name := "Forger's Foundry" } }
            g.putTriggeredAbilityOnStack p srcObj exileAb "triggered ability"
              (cause := some spell) (causeId := some spell.id)
              (eventCause := some (.gameRule .triggeredAbility))
          else g) g
    let liveCmds := g.objects.filter (fun o => o.owner == p && o.isCommander)
    let cmdTypes :=
      if !liveCmds.isEmpty then
        liveCmds.foldl (fun acc o => acc ++ (g.subtypes o).filter CardSubtype.isCreatureType) #[]
      else
        ((g.findPlayer? p).map (·.commanderCreatureTypes)).getD #[]
    let g :=
      if g.pending == .none && g.isCreature spell &&
          g.ancestryManaSpentOn spell.id &&
          (g.subtypes spell).any (fun sub => sub.isCreatureType && cmdTypes.contains sub) then
        g.beginScry p 1
      else g
    if let .scry .. := g.pending then
      let g := if grantPriority then g.ensureControlOwner p else g
      let needsDeferredPostCast :=
        g.postCastCleanup.isSome || g.pendingMayCastFromExile.isSome ||
          g.pendingFreeCopies.isSome
      if needsDeferredPostCast then
        g.chainWork (.finishPostCast p grantPriority)
      else g
    else
      g.finishPostCastWith drain p grantPriority

/-- Finish the post-loyalty steps (`clearProposalScope`, `abilityActivated`,
and priority / control-flow resumption) of `becomeActivated`. -/
def finishPostLoyaltyActivatedWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceName : String)
    (sourceId : Option ObjectId := none) (activation : Option ActivatedAbility := none)
    (abilityId : Option ObjectId := none)
    (sourceSnap : Option EventObject := none)
    (srcObj? : Option GameObject := none) : Game :=
  if g.over || !g.stillInGame p ||
      !abilityId.all (fun aid =>
        sourceId == some aid || (g.findObject? aid).any (·.zone == .stack)) then
    if g.proposedSpell.isSome && g.hasProposalScope then
      g.reverseProposedSpellWith drain (resumeContinuation := true)
    else
      let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
      let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
      let g := g.changes (clearProp ++ clearCkpt)
      if !g.over && g.pending == .none && g.afterRandom == .none then
        g.ensureControlOwnerAndDrainIfIdleWith drain p
      else g
  else
    let chosenX :=
      ((abilityId.bind g.findObject?).bind (·.chosenX)).getD 0
    let isEquip := activation.any (·.isEquip)
    let source : EventObject :=
      match (sourceId.bind g.findObject?).map g.snapshot <|> sourceSnap with
      | some src => src
      | none =>
        if isEquip then
          { id := sourceId, name := sourceName, controller := some p, owner := p,
            types := #[.artifact], subtypes := #[.equipment] }
        else
          { id := sourceId, name := sourceName, controller := some p, owner := p }
    let abilityObjId := abilityId.orElse (fun _ => sourceId) |>.getD noSourceSentinelId
    let loyaltyDelta : Option Int :=
      activation.bind (·.cost.netLoyaltyDelta chosenX)
    let isPowerUp : Bool :=
      match activation with
      | some ab => ab.isPowerUp
      | none => srcObj?.any (fun src => (g.baseCard src).activatedAbilities.any (·.isPowerUp))
    let isBoast :=
      activation.any (·.isBoast)
    let abilityIdx : Option Nat :=
      (g.proposedSpell.bind (·.abilityIdx)).orElse fun _ =>
        match srcObj?, activation with
        | some src, some ab => (g.activatedAbilitiesOf src).findIdx? (· == ab)
        | _, _ => none
    let isExhaust : Bool := activation.any (·.isExhaust)
    let hasXInManaCost : Bool := activation.any (·.cost.mana.containsX)
    let paidWaterbend : Bool :=
      g.proposedSpell.any (·.waterbendActive) || activation.any (·.cost.waterbendExpr?.isSome)
    let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
    let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
    let g := g.changes (clearProp ++ clearCkpt)
    let g :=
      if paidWaterbend then
        g.record (GameEvent.bent g.turnNumber p .waterbend (.costPayment .waterbend p abilityId))
      else g
    let actEv := GameEvent.abilityActivated g.turnNumber abilityObjId source p
      (.nonMana loyaltyDelta isEquip isPowerUp isBoast abilityIdx isExhaust hasXInManaCost)
    let actTargets := ((g.stackEntry? abilityObjId).map (·.targets)).getD #[]
    let g :=
      if g.targetsCommitCrime p actTargets then
        g.withBatchCore (some (.gameRule .abilityActivated)) fun g =>
          (g.record actEv).recordCrimeIfCommitted p actTargets (.gameRule .abilityActivated)
      else
        g.record actEv
    let g := g.logMsg s!"{g.playerName p} activates {sourceName}"
    let g :=
      if activation.any (fun a => a.cost.items.contains .revealSecretPlayer) then
        match srcObj?.bind (·.status.chosenPlayer) with
        | some chosenP =>
          g.logMsg s!"{g.playerName p} reveals {g.playerName chosenP} as the secretly chosen player for {sourceName}"
        | none => g
      else g
    let g :=
      if activation.any (fun a => a.cost.items.contains .revealSecretChoice) then
        match srcObj?.bind (·.status.chosenCreatureType) with
        | some chosenCt =>
          g.logMsg s!"{g.playerName p} reveals {chosenCt} as the secretly chosen creature type for {sourceName}"
        | none => g
      else g
    -- Sunken Palace: "When you spend this mana to cast a spell or activate an ability,
    -- copy that spell or ability. You may choose new targets for the copy." (CR 106.6 / 603.7).
    let g :=
      if abilityObjId != noSourceSentinelId then
        let sunkenUnits := GameEvent.riderManaUnitCountSpentOnActivation g.events abilityObjId .copySpellOrAbility
        if sunkenUnits > 0 then
          let copyAb : TriggeredAbility :=
            { word := .when
              pattern := .activateAbility .you .anyObject
              effect := { body := .stack (.copyStackObject .triggerSubject (.const 1) true none false false none none true #[] none) } }
          let fakeSrc : GameObject :=
            { id := noSourceSentinelId, owner := p, controller := some p, zone := .battlefield,
              printed := { name := "Sunken Palace" } }
          let abObj? := g.findObject? abilityObjId
          (List.range sunkenUnits).foldl (fun g _ =>
            g.putTriggeredAbilityOnStack p fakeSrc copyAb "triggered ability"
              (cause := abObj?) (causeId := some abilityObjId)
              (eventCause := some (.gameRule .triggeredAbility))) g
        else g
      else g
    g.ensureControlOwnerAndDrainIfIdleWith drain p

/-- Turn face-down permanent `id` face up and reconcile control/linked-exile
state without touching proposal or priority state (CR 708.8 / 708.10). -/
def turnPermanentFaceUp (g : Game) (actor : PlayerId) (id : ObjectId)
    (cause : EventCause := .specialAction .turnFaceUp actor) (putMegamorphCounter : Bool := false)
    (chosenX : Nat := 0) : Game :=
  match (g.findObject? id).filter (fun o => o.isOnBattlefield && o.status.faceDown) with
  | none => g
  | some o =>
    let unmasked := g.unmaskedCopiableValues o
    if cardFaceIsInstantOrSorcery unmasked then
      let ctrl := (g.controllerOf o).getD actor
      let crRef := if o.status.faceDownWard then "CR 701.58g" else "CR 701.40g"
      -- Record with `.gameRule .faceDownReveal` so CR 701.40g / 701.58g reveals are journaled
      -- without falsely marking enclosing `StepOutcome`s (e.g. Etrata's "If you can't, ...")
      -- as having succeeded in turning the permanent face up.
      (g.record (GameEvent.revealed g.turnNumber ctrl #[o.id] (cause := some (.gameRule .faceDownReveal)))).logMsg
        s!"{g.playerName ctrl} reveals {unmasked.name} (an instant or sorcery card can't be turned face up, {crRef})"
    else if g.cantBeTurnedFaceUp o then
      g.logMsg s!"{g.name o} can't be turned face up"
    else
      let pre := g
      let g := g.change (.object id (.chosenX (some chosenX)))
      let oCur := (g.findObject? id).getD o
      let g := g.record (GameEvent.turnedFaceUp g.turnNumber (g.snapshot oCur) (cause := cause) (chosenX := chosenX))
      let g :=
        if putMegamorphCounter then
          match g.findObject? id with
          | some live => g.addPlusOnePlusOneTo live 1 (byPlayer := some actor) (cause := some cause)
          | none => g
        else g
      let g :=
        match g.findObject? id with
        | some live =>
          let ctrl := (g.controllerOf live).getD actor
          let env : EvalEnv := { controller := ctrl, sourceId := some live.id, chosenX }
          (g.staticAbilities live).foldl (fun g (ab : StaticAbility) =>
            match ab with
            | .replacement cond? spec =>
              if cond?.all (EvalExpr.evalCondition g env) then
                spec.flatten.foldl (fun g (sp : StaticReplacementSpec) =>
                  match sp with
                  | .asTurnedFaceUpWithCounters kind cnt _ =>
                    let n := (EvalExpr.evalValue g env cnt).toNat
                    if n > 0 then
                      g.putCountersCore live.id kind n (byPlayer := some ctrl) (cause := some cause)
                    else g
                  | _ => g) g
              else g
            | _ => g) g
        | none => g
      let objName := (g.findObject? id).map g.name |>.getD (g.name o)
      let g := g.logMsg s!"{g.playerName actor} turns {objName} face up"
      (reconcileControlAfterTransition pre g (cause := some cause)).flushQueuedLinkedExile

/-- Unlock a locked door of Room `id` and reconcile control/linked-exile state
without touching proposal or priority state (CR 116.2m / 709.5e–f). -/
def unlockPermanentDoor (g : Game) (actor : PlayerId) (id : ObjectId) (rightDoor : Bool)
    (cause : EventCause := .specialAction .unlockDoor actor) : Game :=
  match (g.findObject? id).filter (fun o => o.isOnBattlefield && !o.status.faceDown) with
  | none => g
  | some o =>
    let full := g.copiableValues o
    if !full.isRoomCard then g
    else
      let alreadyUnlocked := if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked
      if alreadyUnlocked then g
      else
        let otherUnlocked := if rightDoor then o.status.leftDoorUnlocked else o.status.rightDoorUnlocked
        let doorName := (full.roomDoorCardDef? rightDoor).map (·.name) |>.getD "door"
        let pre := g
        let g := g.record (GameEvent.doorChanged g.turnNumber (g.snapshot o) rightDoor true
          (fullyUnlocked := otherUnlocked) (actor := some actor) (cause := cause))
        let g := g.logMsg s!"{g.playerName actor} unlocks {doorName}"
        (reconcileControlAfterTransition pre g (cause := some cause)).flushQueuedLinkedExile

/-- Lock an unlocked door of Room `id` and reconcile control/linked-exile state (CR 709.5g). -/
def lockPermanentDoor (g : Game) (actor : PlayerId) (id : ObjectId) (rightDoor : Bool)
    (cause : EventCause) : Game :=
  match (g.findObject? id).filter (fun o => o.isOnBattlefield && !o.status.faceDown) with
  | none => g
  | some o =>
    let full := g.copiableValues o
    if !full.isRoomCard then g
    else
      let isUnlocked := if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked
      if !isUnlocked then g
      else
        let doorName := (full.roomDoorCardDef? rightDoor).map (·.name) |>.getD "door"
        let pre := g
        let g := g.record (GameEvent.doorChanged g.turnNumber (g.snapshot o) rightDoor false
          (fullyUnlocked := false) (actor := some actor) (cause := cause))
        let g := g.logMsg s!"{g.playerName actor} locks {doorName}"
        (reconcileControlAfterTransition pre g (cause := some cause)).flushQueuedLinkedExile

/-- Finish unlocking a Room's locked door once its unlock cost has been paid,
clearing proposal state and granting priority across `Pending.chooseReplacement`
(CR 116.2m / 709.5e). -/
def completeUnlockDoorWith (g : Game) (drain : TrampolineDrain) (caster : PlayerId)
    (spellId : ObjectId) (rightDoor : Bool) : Game :=
  if g.over || !g.stillInGame caster then
    if !g.over && g.proposedSpell.isSome && g.hasProposalScope then
      g.reverseProposedSpellWith drain (resumeContinuation := true)
    else if g.over then
      g
    else
      let clearPending : Array EngineChange :=
        if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
      let clearProp : Array EngineChange :=
        if g.proposedSpell.isSome then #[.proposedSpell none] else #[]
      let clearCkpt : Array EngineChange :=
        if g.hasProposalScope then #[.clearProposalScope] else #[]
      let changes := clearPending ++ clearProp ++ clearCkpt
      let g := if changes.isEmpty then g else g.changes changes
      if g.over || g.pending != .none || g.afterRandom != .none then g
      else g.ensureControlOwnerAndDrainIfIdleWith drain caster
  else if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishUnlockDoor caster spellId rightDoor)
  else
    match (g.findObject? spellId).filter (fun o =>
        o.isOnBattlefield && !o.status.faceDown && g.controlledBy o caster &&
        (g.copiableValues o).isRoomCard &&
        !(if rightDoor then o.status.rightDoorUnlocked else o.status.leftDoorUnlocked)) with
    | none =>
      if g.proposedSpell.isSome && g.hasProposalScope then
        g.reverseProposedSpellWith drain (resumeContinuation := true)
      else
        let clearPending : Array EngineChange :=
          if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
        let clearCkpt : Array EngineChange :=
          if g.hasProposalScope then #[.clearProposalScope] else #[]
        let g := g.changes (clearPending ++ #[.proposedSpell none, .consecutivePasses 0] ++ clearCkpt)
        if g.over || g.pending != .none || g.afterRandom != .none then g
        else g.ensureControlOwnerAndDrainIfIdleWith drain caster
    | some _ =>
      let clearPending : Array EngineChange :=
        if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
      let clearCkpt : Array EngineChange :=
        if g.hasProposalScope then #[.clearProposalScope] else #[]
      let g := g.changes (clearPending ++ #[.proposedSpell none, .consecutivePasses 0] ++ clearCkpt)
      let g := g.unlockPermanentDoor caster spellId rightDoor (cause := .specialAction .unlockDoor caster)
      g.ensureControlOwnerAndDrainIfIdleWith drain caster

/-- Turn each face-down permanent in `ids` face up in order, pausing and
chaining `.finishPostStep (.turnPermanentsFaceUp ...)` if a CR 616.1
replacement is already open or opens during the loop (CR 708.8 / 708.10). -/
def turnPermanentsFaceUp (g : Game) (actor : PlayerId) (ids : Array ObjectId)
    (cause : EventCause) : Game :=
  let run (g : Game) : Game := Id.run do
    let mut g := g
    for i in [0:ids.size] do
      if g.over then return g
      if g.sbaPaused then
        let rem := ids.extract i ids.size
        return g.chainWork (.finishPostStep (.turnPermanentsFaceUp actor rem cause))
      let prevPending := g.pending
      if let some oid := ids[i]? then
        g := g.turnPermanentFaceUp actor oid (cause := cause)
      if g.sbaPaused || (g.pending != prevPending && g.pending != .none) then
        let rem := ids.extract (i + 1) ids.size
        if !rem.isEmpty then
          g := g.chainWork (.finishPostStep (.turnPermanentsFaceUp actor rem cause))
        return g
    return g
  if ids.size > 1 && g.currentBatch.isNone then g.withBatch (some cause) run else run g

/-- Finish turning a face-down permanent face up once all morph/megamorph/disguise
costs have been paid, deferring `GameEvent.turnedFaceUp`, clearing proposal state,
and granting priority across `Pending.chooseReplacement` (CR 116.2b / 708.8). -/
def completeTurnFaceUpWith (g : Game) (drain : TrampolineDrain) (caster : PlayerId) (spellId : ObjectId) : Game :=
  if g.over || !g.stillInGame caster then
    if !g.over && g.proposedSpell.isSome && g.hasProposalScope then
      g.reverseProposedSpellWith drain (resumeContinuation := true)
    else if g.over then
      g
    else
      let clearPending : Array EngineChange :=
        if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
      let clearProp : Array EngineChange :=
        if g.proposedSpell.isSome then #[.proposedSpell none] else #[]
      let clearCkpt : Array EngineChange :=
        if g.hasProposalScope then #[.clearProposalScope] else #[]
      let changes := clearPending ++ clearProp ++ clearCkpt
      let g := if changes.isEmpty then g else g.changes changes
      if g.over || g.pending != .none || g.afterRandom != .none then g
      else g.ensureControlOwnerAndDrainIfIdleWith drain caster
  else if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishTurnFaceUp caster spellId)
  else
    match (g.findObject? spellId).filter (fun o =>
        o.isOnBattlefield && o.status.faceDown && g.controlledBy o caster) with
    | none =>
      if g.proposedSpell.isSome && g.hasProposalScope then
        g.reverseProposedSpellWith drain (resumeContinuation := true)
      else
        let clearPending : Array EngineChange :=
          if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
        let clearCkpt : Array EngineChange :=
          if g.hasProposalScope then #[.clearProposalScope] else #[]
        let g := g.changes (clearPending ++ #[.proposedSpell none, .consecutivePasses 0] ++ clearCkpt)
        if g.over || g.pending != .none || g.afterRandom != .none then g
        else g.ensureControlOwnerAndDrainIfIdleWith drain caster
    | some oFaceDown =>
      let isMega := g.proposedSpell.any (fun pr => pr.spellId == spellId && pr.isMegamorphTurnUp)
      let turnX := oFaceDown.chosenX.getD 0
      let clearPending : Array EngineChange :=
        if isProposalPromptFor caster g.pending then #[.pending .none] else #[]
      let clearCkpt : Array EngineChange :=
        if g.hasProposalScope then #[.clearProposalScope] else #[]
      let g := g.changes (clearPending ++ #[.proposedSpell none, .consecutivePasses 0] ++ clearCkpt)
      let g := g.turnPermanentFaceUp caster spellId (cause := .specialAction .turnFaceUp caster)
        (putMegamorphCounter := isMega) (chosenX := turnX)
      g.ensureControlOwnerAndDrainIfIdleWith drain caster

def becomeActivatedWith (g : Game) (drain : TrampolineDrain) (p : PlayerId) (sourceName : String)
    (sourceId : Option ObjectId := none) (activation : Option ActivatedAbility := none)
    (abilityId : Option ObjectId := none)
    (sourceSnapshot : Option EventObject := none)
    (sourceOriginal : Option GameObject := none) : Game :=
  let activation := activation <|> g.proposedSpell.bind (·.activation)
  let abilityId := abilityId <|> g.proposedSpell.map (·.spellId) <|> g.stack.back?.map (·.objectId)
  let sourceSnap :=
    (sourceId.bind g.findObject?).map g.snapshot <|> sourceSnapshot <|>
      g.proposedSpell.map (·.originalSnapshot)
  let srcObj? : Option GameObject :=
    (sourceId.bind g.findObject?) <|> sourceOriginal <|> g.proposedSpell.map (·.original)
  if let .chooseReplacement .. := g.pending then
    g.chainWork (.finishBecomeActivated p sourceName sourceId activation
      abilityId sourceSnap srcObj?)
  else
    let chosenX :=
      ((abilityId.bind g.findObject?).bind (·.chosenX)).getD 0
    let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD 0
    let unpaidLoyaltyUnpayable : Bool :=
      match activation.bind (·.cost.netLoyaltyDelta chosenX) with
      | none => false
      | some k =>
        if g.proposedSpell.any ProposedSpell.loyaltyPaid ||
            sourceId.any (fun sid =>
              g.sourceCounterCostPaidFor sid abilityId .loyalty (some .loyalty) sinceIdx) then
          false
        else
          match sourceId.bind g.findObject? with
          | none => true
          | some src =>
            !src.isOnBattlefield || !g.controlledBy src p ||
              g.loyaltyActivationLimitReached p src ||
              (k < 0 && (src.status.loyaltyCounters : Int) < -k)
    if unpaidLoyaltyUnpayable then
      if g.proposedSpell.isSome && g.hasProposalScope then
        g.reverseProposedSpellWith drain (resumeContinuation := true)
      else
        let clearProp := if g.proposedSpell.isSome then #[EngineChange.proposedSpell none] else #[]
        let clearCkpt := if g.hasProposalScope then #[EngineChange.clearProposalScope] else #[]
        let g := g.changes (clearProp ++ clearCkpt)
        if !g.over && g.pending == .none && g.afterRandom == .none then
          g.ensureControlOwnerAndDrainIfIdleWith drain p
        else g
    else
      (g.withFreshTaskScope fun g =>
        let g :=
          match activation.bind (·.cost.netLoyaltyDelta chosenX) with
          | some k =>
            match sourceId.bind g.findObject? with
            | some src =>
              if !(g.proposedSpell.any ProposedSpell.loyaltyPaid) &&
                  !g.sourceCounterCostPaidFor src.id abilityId .loyalty (some .loyalty) sinceIdx then
                g.payLoyaltyDelta p src k (forObject := abilityId)
              else g
            | none => g
          | none => g
        if let .chooseReplacement .. := g.pending then
          (g.chainWork (.finishPostLoyaltyActivated p sourceName sourceId
            activation abilityId sourceSnap srcObj?), ())
        else
          (g.finishPostLoyaltyActivatedWith drain p sourceName sourceId activation abilityId sourceSnap
            srcObj?, ())).1

/-- Finish paying the proposed activation once its mana is paid and every
chosen cost is paid: tap, life, and the source's own costs, then put it on
the stack (CR 601.2h–i / 602.2b). -/
def completeActivationWith (g : Game) (drain : TrampolineDrain) (prop : ProposedSpell) : Except String Game := do
  if let .chooseReplacement .. := g.pending then
    return (g.change (.consecutivePasses 0)).chainWork .completeActivation
  let some sid := prop.sourceId | throw "The ability has no source"
  let x := ((g.findObject? prop.spellId).bind (·.chosenX)).getD 0
  let srcSnap := (g.findObject? sid).map g.snapshot |>.orElse (fun _ => some prop.originalSnapshot)
  let fallbackName :=
    if prop.originalSnapshot.name.isEmpty then g.name prop.original
    else prop.originalSnapshot.name
  let srcName := (g.findObject? sid).map g.name |>.getD fallbackName
  let prevBase := g.taskInsertBase
  let runBody (g : Game) : Except String Game := do
    let g ← g.payActivationExtraCostsWith drain prop.caster sid prop.tapSource prop.sacrificeSource
      prop.payLife prop.discardSource prop.activation (if prop.removePlusOneX then x else 0)
      (untapSource := prop.untapSource)
    if g.proposedSpell.isNone then
      return g
    if prop.needsSacrificeOther then
      let prompt := s!"{g.playerName prop.caster} must sacrifice another creature or artifact"
      let sacPending := Pending.resolutionChoice prop.caster (.payProposalCost sid .sacrificeArtifactOrCreature)
      if let .chooseReplacement .. := g.pending then
        return (g.change (.consecutivePasses 0)).chainWork
          (.restorePending sacPending (promptLog := some prompt))
      else
        if (g.sacrificeCreatureOrArtifactChoices prop.caster sid).isEmpty then
          throw "No creature or artifact to sacrifice"
        let g := g.changes #[.pending sacPending, .consecutivePasses 0]
        return g.logMsg prompt
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let clearPending : Array EngineChange :=
      if paused then #[] else #[.pending .none]
    let g := g.changes (clearPending ++ #[.consecutivePasses 0])
    let finalSrcSnap :=
      (g.findObject? sid).map g.snapshot |>.orElse (fun _ => g.lastKnownBefore? sid) |>.orElse (fun _ => srcSnap)
    return g.becomeActivatedWith drain prop.caster srcName prop.sourceId prop.activation
      (abilityId := some prop.spellId)
      (sourceSnapshot := finalSrcSnap)
      (sourceOriginal := some prop.original)
  let g1 ← runBody { g with taskInsertBase := some g.tasks.size }
  return { g1 with taskInsertBase := prevBase.map (min · g1.tasks.size) }

end Game
end Mtg.Engine
