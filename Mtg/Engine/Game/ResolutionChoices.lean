import Mtg.Engine.Game.PriorityActions

/-!
# Interactive resolution choices

Answers to `Pending.resolutionChoice`: cards or permanents chosen with
`Action.choosePermanents`, `Action.accept` / `Action.decline` for optional
actions, `Action.chooseTop` / `Action.chooseBottom` for library placement,
and `Action.chooseMode` for the modes of a modal triggered ability
(CR 603.3c / 700.2).
-/

namespace Mtg.Engine
namespace Game

/-- An answer to a `ResolutionChoice`. -/
inductive ChoiceAnswer where
  | accept
  | decline
  | objects (ids : Array ObjectId)
  | mode (idx : Nat)
  | name (name : String)
deriving Repr, BEq

private def applyOrChainInstr (g : Game) (p : PlayerId) (next : Instruction)
    (sourceId : Option ObjectId) : Game :=
  if let .chooseReplacement .. := g.pending then
    g.chainPendingReplacement (.continueInterpreter {
      ctx := { controller := p, sourceId }
      queue := #[next]
      stack := #[] })
  else
    g.runInstruction { controller := p, sourceId } next

private def bindInterpChoiceOverride? (g : Game) (ov : StepOutcome) : Option Game :=
  match g.currentInterpWait? with
  | some st =>
    match st.stack.back? with
    | some (.bindClose v sIdx eid body _) =>
      let st' := { st with stack := st.stack.pop.push (.bindClose v sIdx eid body (some ov)) }
      some (g.change (.interpWait? (some st')))
    | _ => none
  | none => none

/-- Cast one of the copies of a pending “cast copies without paying their mana
costs” choice (Uldaros Theorix). X is 0 (ruling 806). -/
def castFreeCopy (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  let .resolutionChoice q (.castCopiesFree ids budget castsLeft) := g.pending | throw "No copy may be cast now"
  if p != q then throw s!"Only {(g.player q).name} may cast the copies"
  if castsLeft == 0 then throw "No copy casts remain"
  if !ids.contains id then throw "That isn't one of the copies"
  let some card := g.findObject? id | throw "no such object"
  if !isCastableObject card then
    throw s!"{g.name card} can't be cast"
  let origSnap := g.snapshot card
  let face := g.baseCard card
  if g.cantCastSpellsThisTurn p then
    throw "You can't cast spells this turn (CR 101.2)"
  if g.splitSecondOnStack then
    throw "A spell with split second is on the stack (CR 702.61a)"
  if g.combatLocksNonManaAbilities then
    throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
  if g.opponentsCantCastOnActiveTurn p then
    throw "Opponents can't cast spells during that player's turn"
  let mv := g.objectManaValue card
  if mv > budget then
    throw s!"{face.name} has mana value {mv}; only {budget} is left"
  let perms := g.playPermissionsFor p card
  let isFree := perms.isEmpty || perms.any (·.withoutManaCost)
  let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
  let hasNonPayLifePerm :=
    perms.any (fun pm => !pm.payLifeEqualManaValue) ||
      (card.zone == .exile && g.mayCastExiledBySource p card)
  let rawPerm :=
    if isFree then none
    else g.paidResolutionOrigPerm? p card (face? := some face)
  let payLifeOnlyUnpayable :=
    !isFree && rawPerm.isNone && hasPayLifePerm && !hasNonPayLifePerm &&
      !g.canPayLife p mv
  if payLifeOnlyUnpayable then
    throw s!"{(g.player p).name} can't pay {mv} life to cast {face.name} (CR 119.4)"
  let freePerm? : Option PlayPermission :=
    (g.paidResolutionOrigPerm? p card (face? := some face)).filter (·.withoutManaCost)
  let origPerm : Option PlayPermission :=
    if isFree then
      match freePerm? with
      | some pm => some { pm with withoutManaCost := true, payLifeEqualManaValue := false, ignoreTiming := true }
      | none => some { player := p, withoutManaCost := true, ignoreTiming := true }
    else
      some (rawPerm.getD { player := p, ignoreTiming := true })
  let lifeInstead := !isFree && origPerm.any (·.payLifeEqualManaValue)
  let forcedPerm :=
    isFree || (hasPayLifePerm && !hasNonPayLifePerm) || origPerm.any (fun pm =>
      pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
  let kwFace := { face with keywords := g.currentKeywords card }
  let canMorph :=
    !forcedPerm && kwFace.morph.isSome && kwFace.kicker.isNone &&
      !g.spellNameForbidden ""
  if g.isLand card && !canMorph then throw "A land can't be cast"
  if !canMorph then
    if g.spellNameForbidden face.name then
      throw s!"Spells named {face.name} can't be cast"
    if let some err := g.castRestrictionError? p card.id face then
      throw err
    let tcs := g.evalLayer3 card
    if isModalSpellFace face &&
        !(effectiveSpellModes face).any (fun e =>
          let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
          g.spellModeIsChoosable p m (some card.id)) &&
        !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
      throw s!"{face.name} requires a target"
    if !isModalSpellFace face && (face.requiresTarget || face.isAura) &&
        !g.castFaceHasLegalTarget p face tcs (some card.id) && !face.allowsZeroTargets then
      throw s!"{face.name} requires a target"
    if let some err := g.mandatorySacrificeError? p card.id face then
      throw err
  if lifeInstead && !g.canPayLife p mv then
    throw s!"{(g.player p).name} can't pay {mv} life to cast {face.name} (CR 119.4)"
  let rest := ids.filter (· != id)
  let g := g.change .saveProposalCheckpoint
  let g :=
    match g.pendingReplacement with
    | some outer =>
      let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
      g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
    | none => g
  let (g, newId) := g.move id .stack (some p) (verb := some .cast) (actor := some p)
    (isCopy := some true) (cause := some (.gameRule .spellCast))
  if !(g.findObject? newId).any (·.zone == .stack) then
    throw s!"{face.name} cannot be moved to the stack"
  let g := g.putStackEntry p newId
  let way : CastWay :=
    if isFree then .alternative "free copy"
    else if lifeInstead then .alternative "pay life"
    else .normal
  let g := g.record (GameEvent.proposed g.turnNumber newId p card.zone way)
  let g := g.changes #[.pending .none, .pendingFreeCopies (some (p, rest, budget - mv, castsLeft - 1))]
  let g := g.logMsg
    (if isFree then
      s!"{(g.player p).name} casts a copy of {face.name} without paying its mana cost"
     else
      s!"{(g.player p).name} casts a copy of {face.name}")
  let cost := g.playManaCost { card with controller := some p } face
    (origPerm := origPerm) (flashback := some false)
    (explicitAltCost := false) (useImplicitPermissions := false)
  let needsSacrifice := (g.mandatorySacrificeFilterFor? card face).isSome
  let altCostUsed :=
    isFree || origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue)
  let payLife := if lifeInstead then mv else 0
  let prop : ProposedSpell := {
    caster := p, cost, payLife, spellId := newId, original := card
    originalSnapshot := origSnap, origPerm
    needsSacrificeOther := needsSacrifice
    alternativeCost := altCostUsed, resolutionCast := true
    maxCastManaValue? := some budget }
  let g' := g.beginResolutionCastTargets p prop
  return if g'.pending == .none && (g'.findObject? newId).any (·.zone == .stack) then
    g'.finishResolutionChoice
  else g'

/-- Reveal the face-up pile, then let an opponent choose which pile goes to hand. -/
def continueRiddlesSplit (g : Game) (controller : PlayerId)
    (faceUp faceDown : Array ObjectId) : Game :=
  let g :=
    if faceUp.isEmpty then g
    else g.record (GameEvent.revealed g.turnNumber controller faceUp
      (cause := some (g.resolvingOrRuleCause controller)))
  let g :=
    faceUp.foldl (fun acc id =>
      match acc.findObject? id with
      | some o => acc.logMsg s!"{(acc.player controller).name} reveals {acc.name o}"
      | none => acc) g
  match (g.livingOpponents controller)[0]? with
  | some opp =>
    g.beginResolutionChoice opp.id (.riddlesChoosePile controller faceUp faceDown)
      s!"{opp.name} chooses which pile goes to {(g.player controller).name}'s hand"
  | none =>
    g.applyRiddlesPiles controller faceUp faceDown false (alreadyRevealed := true)

/-- Convert a retargeting `ChoiceAnswer` (`.objects #[id]` or `.mode playerIdx`) to a `Target`. -/
private def retargetAnswerToTarget? (g : Game) : ChoiceAnswer → Option Target
  | .objects #[id] =>
    match g.findObject? id with
    | some o => some (if o.isOnBattlefield then Target.permanent id else Target.card id)
    | none => some (Target.permanent id)
  | .mode idx =>
    if idx < g.players.size then some (Target.player ⟨idx⟩) else none
  | _ => none

/-- Advance to the next target slot of `copies[0]` (`slotIdx + 1`), or commit
`staged` onto `copies[0]` and move on to `copies[1:]` once all slots of `copies[0]`
have been answered (CR 707.10c / 115.3 / 115.7d). -/
private def advanceCopyRetarget (g : Game) (p : PlayerId) (copies : Array ObjectId)
    (slotIdx slotCount : Nat) (staged : Array Target) : Game :=
  if slotIdx + 1 < slotCount then
    g.change (.pending (.resolutionChoice p (.newTargetsForCopySlot copies (slotIdx + 1) staged)))
  else
    let g :=
      match copies[0]? with
      | some c =>
        match g.stackEntry? c, g.findObject? c with
        | some e, some obj =>
          if staged.isEmpty || staged == e.targets then g
          else
            let spec := g.targetSpecOf obj
            if g.validTargetArrayForEntry e obj spec staged (allowUnchangedIllegal := true) then
              g.setStackEntryTargets c staged (dividedDamage := e.dividedDamage)
            else
              g.logMsg "Those targets stay unchanged"
        | _, _ => g
      | none => g
    let rest := copies.extract 1 copies.size
    if rest.isEmpty then g.finishResolutionChoice
    else g.change (.pending (.resolutionChoice p (.newTargetsForCopies rest)))

/-- Handle `.newTargetsForCopies` (`slotIdx = 0`) and `.newTargetsForCopySlot` (`slotIdx > 0`)
per-slot retargeting (CR 707.10c / 115.3 / 115.7d). -/
private def retargetCopyAtSlot (g : Game) (p : PlayerId) (copies : Array ObjectId)
    (slotIdx : Nat) (staged : Array Target) (answer : ChoiceAnswer) : Except String Game := do
  let some c := copies[0]? | return g.finishResolutionChoice
  let curTargets := (g.stackEntry? c).map (fun e => e.targets) |>.getD #[]
  let baseStaged := if staged.isEmpty then curTargets else staged
  match answer with
  | .decline =>
    return advanceCopyRetarget g p copies slotIdx curTargets.size baseStaged
  | .objects ids =>
    if slotIdx == 0 && ids.size > 1 then
      let some obj := g.findObject? c | throw "The copy left the stack"
      let some e := g.stackEntry? c | throw "The copy left the stack"
      if ids.size != e.targets.size then
        throw "Choose a new target for the copy, or decline to keep it"
      let cand := ids.map fun id =>
        match g.findObject? id with
        | some o => if o.isOnBattlefield then Target.permanent id else Target.card id
        | none => Target.permanent id
      let spec := g.targetSpecOf obj
      if !g.validTargetArrayForEntry e obj spec cand (allowUnchangedIllegal := true) then
        throw "Illegal target (CR 601.2c)"
      let g := g.setStackEntryTargets c cand (dividedDamage := e.dividedDamage)
      let g := g.logMsg s!"{(g.player p).name} chooses new targets for the copy"
      let rest := copies.extract 1 copies.size
      if rest.isEmpty then return g.finishResolutionChoice
      return g.change (.pending (.resolutionChoice p (.newTargetsForCopies rest)))
    else
      let some t := retargetAnswerToTarget? g answer
        | throw "Choose a new target for the copy, or decline to keep it"
      let some obj := g.findObject? c | throw "The copy left the stack"
      let some e := g.stackEntry? c | throw "The copy left the stack"
      if slotIdx >= e.targets.size then
        return advanceCopyRetarget g p copies slotIdx e.targets.size baseStaged
      let spec := g.targetSpecOf obj
      let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
      let selfStackId := if obj.zone == .stack then some obj.id else none
      let totalPos := e.targets.size + e.skippedOptionalSlots.size
      let posIndices : Array Nat :=
        if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
        else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
      let actualPos := posIndices[slotIdx]?.getD slotIdx
      if !(g.legalTargetsForSlot e.controller (spec.slotAtPos actualPos) selfSource selfStackId).contains t then
        throw "Illegal target (CR 601.2c)"
      let nextStaged := baseStaged.set! slotIdx t
      if slotIdx + 1 >= e.targets.size &&
          !g.validTargetArrayForEntry e obj spec nextStaged (allowUnchangedIllegal := true) then
        throw "Illegal target (CR 601.2c)"
      let g := g.logMsg s!"{(g.player p).name} chooses {g.targetLogName t} as the copy's new target"
      return advanceCopyRetarget g p copies slotIdx e.targets.size nextStaged
  | .mode _ =>
    let some t := retargetAnswerToTarget? g answer | throw "Illegal target (CR 601.2c)"
    let some obj := g.findObject? c | throw "The copy left the stack"
    let some e := g.stackEntry? c | throw "The copy left the stack"
    if slotIdx >= e.targets.size then
      return advanceCopyRetarget g p copies slotIdx e.targets.size baseStaged
    let spec := g.targetSpecOf obj
    let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
    let selfStackId := if obj.zone == .stack then some obj.id else none
    let totalPos := e.targets.size + e.skippedOptionalSlots.size
    let posIndices : Array Nat :=
      if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
      else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
    let actualPos := posIndices[slotIdx]?.getD slotIdx
    if !(g.legalTargetsForSlot e.controller (spec.slotAtPos actualPos) selfSource selfStackId).contains t then
      throw "Illegal target (CR 601.2c)"
    let nextStaged := baseStaged.set! slotIdx t
    if slotIdx + 1 >= e.targets.size &&
        !g.validTargetArrayForEntry e obj spec nextStaged (allowUnchangedIllegal := true) then
      throw "Illegal target (CR 601.2c)"
    let g := g.logMsg s!"{(g.player p).name} chooses {g.targetLogName t} as the copy's new target"
    return advanceCopyRetarget g p copies slotIdx e.targets.size nextStaged
  | _ => throw "Choose a new target for the copy, or decline to keep it"

/-- Walk `remIds` in order, auto-resolving any object whose remaining counter
removal is unambiguous (only one counter kind left, or all remaining counters
on that object are being removed) and pausing with `.inl` at the first
ambiguous object so the player can choose which counter kind to remove. -/
private def resolveCostCounterKinds (g : Game) (remIds : Array ObjectId)
    (chosen : Array (ObjectId × CounterKind) := #[]) :
    Sum (ObjectId × Array CounterKind × Array ObjectId × Array (ObjectId × CounterKind))
        (Array (ObjectId × CounterKind)) := Id.run do
  let mut acc := chosen
  for i in [0:remIds.size] do
    let tid := remIds[i]!
    let tail := remIds.extract (i + 1) remIds.size
    let bag :=
      match g.findObject? tid with
      | some o => o.status.toCounterBag
      | none => #[]
    let remBag := bag.filterMap fun (k, n) =>
      let used := (acc.filter (fun (id, ck) => id == tid && ck == k)).size
      if n > used then some (k, n - used) else none
    let remTotal := remBag.foldl (fun s (_, n) => s + n) 0
    let remNeedOnTid := 1 + (tail.filter (· == tid)).size
    if remBag.isEmpty then
      return .inr acc
    else if remBag.size == 1 || remTotal ≤ remNeedOnTid then
      acc := acc.push (tid, remBag[0]!.1)
    else
      return .inl (tid, remBag.map Prod.fst, tail, acc)
  return .inr acc

/-- Execute `payCostPick` for a proposal `.costPicks` step (either directly or
after `.chooseCostCounterKinds` resolves ambiguous counter kinds) and continue
or complete the proposed activation. -/
private def finishProposalCostPick (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (sourceId : ObjectId) (picks : Array CostPick) (pick : CostPick)
    (ids : Array ObjectId) (counterKinds : Array CounterKind)
    (tapSrc sacSrc discSrc : Bool) : Except String Game := do
  let outerCont? := g.pendingReplacement
  let openCont := g.proposalHadOpenContinuation
  let g0 := if outerCont?.isSome then g.change (.pendingReplacement none) else g
  let g ← g0.payCostPick p (some prop.spellId) (some sourceId) pick ids
    (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
    (discardOrExileHandSource := discSrc)
    (callerOuter? := outerCont?)
    (counterKinds := counterKinds)
  if g.proposedSpell.isNone then
    return g
  let completedAfterContinue (gCur : Game) : Bool :=
    if prop.kind == .turnFaceUp then
      (gCur.findObject? prop.spellId).any (fun o => o.isOnBattlefield && !o.status.faceDown)
    else
      (gCur.findObject? prop.spellId).any (·.zone == .stack)
  let restPicks := picks.extract 1 picks.size
  let pausedBeforeContinue := match g.pending with | .chooseReplacement .. => true | _ => false
  if !g.propHasRemainingExtraCosts prop (remainingPicks := restPicks) then
    let g :=
      if !pausedBeforeContinue then
        match outerCont? with
        | some outer => g.chainProposalOuterCont p outer (openCont := openCont)
        | none => g
      else g
    let fallbackName :=
      if prop.originalSnapshot.name.isEmpty then g.name prop.original
      else prop.originalSnapshot.name
    let srcName := ((g.findObject? sourceId).map g.name).getD fallbackName
    let g := (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivated p
      srcName (some sourceId) prop.activation
      (abilityId := some prop.spellId)
      (sourceSnapshot := some prop.originalSnapshot)
      (sourceOriginal := some prop.original)
      (hadOuterReplacement := outerCont?.isSome)
      (hadOpenContinuation := some openCont)
    if g.proposedSpell.isNone && !completedAfterContinue g then
      return g
    let g :=
      if pausedBeforeContinue then
        match outerCont? with
        | some outer => g.chainProposalOuterCont p outer (openCont := openCont)
        | none => g
      else g
    return g.resumeAfterBecomeCast
  else if restPicks.isEmpty && !pausedBeforeContinue then
    let g :=
      match outerCont? with
      | some outer => g.chainPendingReplacement outer
      | none => g
    let g ← g.continueCostPicks prop restPicks true
      (hadOuterReplacement := false)
      (hadOpenContinuation := some openCont)
    if g.proposedSpell.isNone && !completedAfterContinue g then
      return g
    return g.resumeAfterBecomeCast
  else
    let g ← g.continueCostPicks prop restPicks true
      (hadOuterReplacement := outerCont?.isSome)
      (hadOpenContinuation := some openCont)
    if g.proposedSpell.isNone && !completedAfterContinue g then
      return g
    let g :=
      match outerCont? with
      | some outer =>
        if restPicks.isEmpty && !prop.needsSacrificeOther then
          g.chainProposalOuterCont p outer (openCont := openCont)
        else g.chainPendingReplacement outer
      | none => g
    return g.resumeAfterBecomeCast

def answerResolutionChoice (g : Game) (p : PlayerId) (answer : ChoiceAnswer) : Except String Game := do
  let .resolutionChoice q choice := g.pending | throw "Nothing to choose now"
  if p != q then
    throw s!"Only {(g.player q).name} may choose"
  let isProposalOrAcceptCast : Bool :=
    match choice with
    | .crew .. | .costPicks .. | .zemoBoastExile ..
    | .chooseCostCounterKinds _ _ _ _ _ _ _ none => true
    | .mayCastCascade .. | .mayCastGrima .. | .mayCastCopy ..
    | .mayCastInstantSorceryFromHand .. | .mayCastUpToFromExile ..
    | .mayCastSuspended ..
    | .mayCastCards .. | .mayCastFromGraveyard .. => answer != .decline
    | _ => false
  let gPre := g
  let g := g.change (.pending .none)
  let g :=
    if !isProposalOrAcceptCast then
      match g.pendingReplacement with
      | some outer =>
        g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    else g
  let resolvingForObj :=
    g.resolvingAbility <|>
      g.resolvingSpell <|>
      (g.currentResolvingContext?.bind Prod.fst)
  match choice, answer with
  | .discardFromRevealedHand victim permanentOnly, .objects #[id] =>
    if !(g.revealedHandChoices victim permanentOnly).contains id then
      throw "That card can't be chosen"
    return (g.discardFromHand victim id (chooser := some p)).finishResolutionChoice
  | .discardFromRevealedHand victim permanentOnly, .decline =>
    if (g.revealedHandChoices victim permanentOnly).isEmpty then return g.finishResolutionChoice
    else throw "Choose one card from the revealed hand"
  | .discardFromRevealedHand .., _ => throw "Choose one card from the revealed hand"
  | .mayWheel n rest accepted, .accept | .mayWheel n rest accepted, .decline =>
    let accepted' := if answer == .accept then accepted.push p else accepted
    let g :=
      if answer == .decline then g.logMsg s!"{(g.player p).name} keeps their hand"
      else g
    let g := g.runPostStep (.wheelOfferNext n rest accepted')
    return g.finishResolutionChoice
  | .mayWheel .., _ => throw "Answer accept or decline"
  | .maySacrificePlaneswalker, .objects #[id] =>
    let some pw := g.findObject? id | throw "no such object"
    if !pw.isOnBattlefield || !g.controlledBy pw p || !g.isPlaneswalker pw then
      throw "Choose a planeswalker you control"
    let g := g.sacrificeToGraveyard pw s!"{(g.player p).name} sacrifices {g.name pw}"
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.searchLibraryPlaneswalker p))
      else
        g.runPostStep (.searchLibraryPlaneswalker p)
    return g.finishResolutionChoice
  | .maySacrificePlaneswalker, .decline =>
    return (g.logMsg s!"{(g.player p).name} doesn't sacrifice a planeswalker").finishResolutionChoice
  | .maySacrificePlaneswalker, _ => throw "Choose a planeswalker to sacrifice, or decline"
  | .topOrBottomDamage id damage sid, .accept | .topOrBottomDamage id damage sid, .decline =>
    match g.findObject? id with
    | none => return g.finishResolutionChoice
    | some o =>
      if !o.isOnBattlefield then return g.finishResolutionChoice
      else
        let owner := o.owner
        let oName := g.name o
        let top := answer == .accept
        let pos : LibraryPosition := if top then .top else .bottom
        let (g, _) := g.move id (.library owner) none (libraryPosition := some pos)
        if let .chooseReplacement .. := g.pending then
          return (g.chainPendingReplacement
            (.finishPostStep (.topOrBottomDamageFollowup id owner oName top damage sid))).finishResolutionChoice
        else
          let arrived := (g.followMovedToZone? id (· == .library owner)).isSome
          let g :=
            if arrived then
              let side := if top then "top" else "the bottom"
              g.logMsg s!"{(g.player owner).name} puts {oName} on {side} of their library"
            else g
          let g :=
            if arrived && top && damage > 0 then
              g.dealDamageToPlayer owner damage (source := sid.bind g.damageSourceById?)
            else g
          return g.finishResolutionChoice
  | .topOrBottomDamage .., _ => throw "Choose top or bottom"
  | .sphinxsApproach spellId, .accept =>
    let onStack := (g.findObject? spellId).any (fun o => o.zone == .stack && !o.isCopy)
    let approaches := g.graveyardCardsNamed p "Sphinx's Approach"
    let toExile : Array ObjectId :=
      if onStack then #[spellId] ++ approaches.extract 0 4
      else approaches.extract 0 5
    if toExile.size < 5 then
      return (g.logMsg "There aren't five cards named Sphinx's Approach to exile").finishResolutionChoice
    let g := g.withBatch none fun g =>
      g.exileCardsLoop toExile
    let exileLog := s!"{(g.player p).name} exiles five cards named Sphinx's Approach"
    let g :=
      if g.sbaPaused then
        g.chainPendingReplacement (.seq (.logMessage exileLog) (.finishPostStep (.searchLibrarySphinx p)))
      else
        (g.logMsg exileLog).runPostStep (.searchLibrarySphinx p)
    return g.finishResolutionChoice
  | .sphinxsApproach _, .decline => return g.finishResolutionChoice
  | .sphinxsApproach _, _ => throw "Answer accept or decline"
  | .extrapolateReveal, .objects #[a, b] =>
    let ok (id : ObjectId) := (g.findObject? id).any (·.zone == .outside p)
    if !ok a || !ok b then throw "Choose two cards you own from outside the game"
    if g.name (g.object! a) == g.name (g.object! b) then
      throw "The two cards must have different names"
    let g := g.record (GameEvent.revealed g.turnNumber p #[a, b]
      (cause := some (g.resolvingOrRuleCause p)))
    let g := g.logMsg s!"{(g.player p).name} reveals {g.name (g.object! a)} and {g.name (g.object! b)}"
    match (g.livingOpponents p)[0]? with
    | none => return g.finishResolutionChoice
    | some opp =>
      return g.beginResolutionChoice opp.id (.extrapolatePick p #[a, b])
        s!"{opp.name} chooses one of them"
  | .extrapolateReveal, .decline => return g.finishResolutionChoice
  | .extrapolateReveal, _ => throw "Choose two cards from outside the game, or decline"
  | .extrapolatePick revealer ids, .objects #[id] =>
    if !ids.contains id then throw "Choose one of the revealed cards"
    let some o := g.findObject? id | throw "no such object"
    let name := g.name o
    let (g, _) := g.move id (.hand revealer) none
    let g :=
      if g.sbaPaused then
        g.chainPendingReplacement (.finishPostStep (.logPutsIntoHand revealer id name))
      else if (g.followMovedToZone? id (· == Zone.hand revealer)).isSome then
        g.logMsg s!"{(g.player revealer).name} puts {name} into their hand"
      else g
    return g.finishResolutionChoice
  | .extrapolatePick _ ids, .decline =>
    if !ids.any (fun id => (g.findObject? id).isSome) then return g.finishResolutionChoice
    else throw "Choose one of the revealed cards"
  | .extrapolatePick .., _ => throw "Choose one of the revealed cards"
  | .mayPutMilledPermanent ids life, .objects #[id] =>
    if !ids.contains id then throw "Choose a permanent card milled this way"
    let some o := g.findObject? id | throw "no such object"
    if !isPublicZone o.zone then throw s!"{g.name o} is no longer in a public zone"
    let g := g.returnToHand id p
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.gainLifePlayer p life))
      else
        g.gainLife p life
    return g.finishResolutionChoice
  | .mayPutMilledPermanent _ life, .decline =>
    return (g.gainLife p life).finishResolutionChoice
  | .mayPutMilledPermanent .., _ => throw "Choose a milled permanent card, or decline"
  | .mayThen next sourceId, .accept =>
    return (applyOrChainInstr g p next sourceId).finishResolutionChoice
  | .mayThen .., .decline => return g.finishResolutionChoice
  | .mayThen .., _ => throw "Answer accept or decline"
  | .mayPayThen n next sourceId, .accept =>
    if !(g.player p).manaPool.canPay (ManaCost.ofGeneric n) then
      throw s!"{(g.player p).name} cannot pay \{{n}}; add mana first"
    let g ← g.payCost p (ManaCost.ofGeneric n)
      (forObject := resolvingForObj <|> sourceId)
    let g := g.logMsg s!"{(g.player p).name} pays \{{n}}"
    return (applyOrChainInstr g p next sourceId).finishResolutionChoice
  | .mayPayThen .., .decline => return g.finishResolutionChoice
  | .mayPayThen .., _ => throw "Pay or decline"
  | .mayDiscardThen next sourceId, .objects #[id] =>
    if !(g.discardableHandIds p).contains id then throw "That card is not in your hand"
    let g := g.discardFromHand p id
    let g := applyOrChainInstr g p next sourceId
    return g.finishResolutionChoice
  | .mayDiscardThen .., .decline => return g.finishResolutionChoice
  | .mayDiscardThen .., _ => throw "Choose a card to discard, or decline"
  | .discardThen _ _ causeId, .objects #[id] =>
    if !(g.discardableHandIds p).contains id then throw "That card is not in your hand"
    let g := g.discardFromHand p id
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.drawOneThenPlusOnesForDiscards p causeId))
      else
        g.runPostStep (.drawOneThenPlusOnesForDiscards p causeId)
    return g.finishResolutionChoice
  | .discardThen _ _ causeId, .decline =>
    if (g.discardableHandIds p).isEmpty then
      return (g.runPostStep (.drawOneThenPlusOnesForDiscards p causeId)).finishResolutionChoice
    else throw "Choose a card to discard"
  | .discardThen .., _ => throw "Choose a card to discard"
  | .discardThenStun n sourceId, .objects ids =>
    let hand := g.discardableHandIds p
    let need := Nat.min n hand.size
    if ids.size != need || !ids.all (hand.contains ·) ||
        ids.toList.eraseDups.length != ids.size then
      throw s!"Choose {need} different cards from your hand"
    let nonland := (ids.filter (fun id => !g.isLand (g.object! id))).size
    let g := g.withBatch none fun g =>
      g.discardHandIdsLoop p ids (logEach := true)
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.queueTapAndStunReflexive p nonland sourceId))
      else
        g.runPostStep (.queueTapAndStunReflexive p nonland sourceId)
    return g.finishResolutionChoice
  | .discardThenStun .., _ => throw "Choose the cards to discard"
  | .maySacrificeThen types next sourceId, .objects #[id] =>
    let some o := g.findObject? id | throw "no such object"
    let ok := o.isOnBattlefield && g.controlledBy o p && types.any (g.hasType o)
    if !ok then throw s!"Can't sacrifice {g.name o}"
    let g := g.sacrificeToGraveyard o s!"{(g.player p).name} sacrifices {g.name o}"
    let g := applyOrChainInstr g p next sourceId
    return g.finishResolutionChoice
  | .maySacrificeThen .., .decline => return g.finishResolutionChoice
  | .maySacrificeThen .., _ => throw "Choose a permanent to sacrifice, or decline"
  | .mayMovePlusOne sourceId, .accept =>
    match g.findObject? sourceId with
    | some o =>
      if o.isOnBattlefield && o.status.plusOnePlusOne > 0 then
        let g := g.withBatch none fun g =>
          let oName := g.name o
          let g := (g.recordRemoveCounters o.id .plusOnePlusOne 1 (byPlayer := some p)).logMsg
            s!"A +1/+1 counter is removed from {oName}"
          (g.creaturesControlledBy p).foldl (fun g c =>
            if c.id == o.id then g else g.addPlusOnePlusOneTo (g.object! c.id) 1) g
        return g.finishResolutionChoice
      else return g.finishResolutionChoice
    | none => return g.finishResolutionChoice
  | .mayMovePlusOne _, .decline => return g.finishResolutionChoice
  | .mayMovePlusOne _, _ => throw "Answer accept or decline"
  | .exileFromRevealedHand victim sourceId, .objects #[id] =>
    if !(g.revealedHandChoices victim false).contains id then throw "Choose a nonland card"
    let some o := g.findObject? id | throw "no such object"
    let name := g.name o
    let (g, _) := g.move id .exile none
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement
          (.finishPostStep (.exileFromRevealedHandAfterMove p victim id name sourceId))
      else
        g.runPostStep (.exileFromRevealedHandAfterMove p victim id name sourceId)
    return g.finishResolutionChoice
  | .exileFromRevealedHand victim _, .decline =>
    if (g.revealedHandChoices victim false).isEmpty then return g.finishResolutionChoice
    else throw "Choose a nonland card from the revealed hand"
  | .exileFromRevealedHand .., _ => throw "Choose a nonland card from the revealed hand"
  | .castCopiesFree ids _ _, .decline =>
    let g := g.withBatch none fun g =>
      ids.foldl (fun g id =>
        if (g.findObject? id).any (·.zone == .exile) then
          g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))
        else g) g
    return (g.change (.pendingFreeCopies none)).finishResolutionChoice
  | .castCopiesFree .., _ => throw "Cast a copy, or decline"
  | .allianceMode sourceId available, .mode idx =>
    if !available.contains idx then throw "That Alliance mode has already been chosen this turn"
    return (g.applyAllianceMode sourceId idx).finishResolutionChoice
  | .allianceMode _ available, .decline =>
    if available.isEmpty then return g.finishResolutionChoice
    else throw "Choose an Alliance mode"
  | .allianceMode .., _ => throw "Choose an Alliance mode"
  | .gollumMode sourceId available, .mode idx =>
    if !available.contains idx then throw "That mode has already been chosen"
    return (g.applyGollumMode sourceId idx).finishResolutionChoice
  | .gollumMode _ available, .decline =>
    if available.isEmpty then return g.finishResolutionChoice
    else throw "Choose a mode"
  | .gollumMode .., _ => throw "Choose a mode"
  | .triggerModes objId remaining chosen, .mode idx =>
    let some obj := g.findObject? objId | return g.finishResolutionChoice
    let modes := g.triggerModesOf obj
    let some e := modes[idx]? | throw "No such mode (CR 700.2)"
    if chosen.contains idx then throw "That mode was already chosen (CR 700.2d)"
    if !g.triggerModeChoosable p obj e then
      throw "That mode has no legal target (CR 603.3c / 700.2b)"
    let g := g.logMsg s!"{(g.player p).name} chooses mode {idx + 1} ({e.toNotation})"
    let chosen := chosen.push idx
    let left := remaining - 1
    if left > 0 then
      let choosableLeft :=
        ((List.range modes.size).filter (fun i =>
          !chosen.contains i && (modes[i]?.any (g.triggerModeChoosable p obj)))).length
      if choosableLeft < left then
        let g := g.ceaseToExist objId (cause := some (.gameRule .noLegalMode))
        let g := g.logMsg
          s!"{g.name obj} has fewer than {chosen.size + left} modes that can be chosen and is removed from the stack (CR 603.3c / 700.2b)"
        return g.finishResolutionChoice
      return g.change (.pending (.resolutionChoice p (.triggerModes objId left chosen)))
    let sorted := chosen.qsort (· < ·)
    let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
    let g := if !sorted.isEmpty then g.record (GameEvent.facedDilemma g.turnNumber p (source? := some obj.id)) else g
    match combineTriggerModes (modes.map (fun m => g.expandEachOpponentEffect p m (some obj.id))) sorted with
    | none => return g.finishResolutionChoice
    | some eff =>
      let g := g.changeObject obj.id (.abilityEffect (some eff))
      let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
      return g.finishResolutionChoice
  | .triggerModes objId _ chosen, .decline =>
    match g.findObject? objId with
    | none => return g.finishResolutionChoice
    | some obj =>
      let modes := g.triggerModesOf obj
      let anyChoosable := (List.range modes.size).any fun i =>
        !chosen.contains i && (modes[i]?.any (g.triggerModeChoosable p obj))
      if anyChoosable then throw "Choose a mode"
      else
        let g := g.ceaseToExist objId (cause := some (.gameRule .noLegalMode))
        let g := g.logMsg
          s!"{g.name obj} has no remaining choosable modes and is removed from the stack (CR 603.3c / 700.2b)"
        return g.finishResolutionChoice
  | .triggerModes .., _ => throw "Choose a mode"
  | .upToTriggerModes objId remaining chosen, .mode idx =>
    let some obj := g.findObject? objId | return g.finishResolutionChoice
    let modes := g.triggerModesOf obj
    let some e := modes[idx]? | throw "No such mode (CR 700.2)"
    if chosen.contains idx then throw "That mode was already chosen (CR 700.2d)"
    if !g.triggerModeChoosable p obj e then
      throw "That mode has no legal target (CR 603.3c / 700.2b)"
    let g := g.logMsg s!"{(g.player p).name} chooses mode {idx + 1} ({e.toNotation})"
    let chosen := chosen.push idx
    let left := remaining - 1
    let anyLeft := (List.range modes.size).any (fun i =>
      !chosen.contains i && (modes[i]?.any (g.triggerModeChoosable p obj)))
    if left > 0 && anyLeft then
      return g.change (.pending (.resolutionChoice p (.upToTriggerModes objId left chosen)))
    let sorted := chosen.qsort (· < ·)
    let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
    let g := if !sorted.isEmpty then g.record (GameEvent.facedDilemma g.turnNumber p (source? := some obj.id)) else g
    match combineTriggerModes (modes.map (fun m => g.expandEachOpponentEffect p m (some obj.id))) sorted with
    | none => return g.finishResolutionChoice
    | some eff =>
      let g := g.changeObject obj.id (.abilityEffect (some eff))
      let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
      return g.finishResolutionChoice
  | .upToTriggerModes objId _ chosen, .decline =>
    let some obj := g.findObject? objId | return g.finishResolutionChoice
    let modes := g.triggerModesOf obj
    if chosen.isEmpty then
      let noop : Effect := { body := .noop }
      let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := #[]))
      let g := g.changes #[
        .object obj.id (.abilityEffect (some noop)),
        .stackEntry obj.id (.targetsAnnounced true)]
      return g.finishResolutionChoice
    let sorted := chosen.qsort (· < ·)
    let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
    let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := some obj.id))
    match combineTriggerModes (modes.map (fun m => g.expandEachOpponentEffect p m (some obj.id))) sorted with
    | none => return g.finishResolutionChoice
    | some eff =>
      let g := g.changeObject obj.id (.abilityEffect (some eff))
      let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
      return g.finishResolutionChoice
  | .upToTriggerModes .., _ => throw "Choose a mode, or decline to finish"
  | .stackTriggerUnusedMode objId srcIdOpt available lifetime, .mode idx =>
    if !available.contains idx then
      throw (if lifetime then "That mode has already been chosen"
        else "That mode has already been chosen this turn")
    let g :=
      match srcIdOpt with
      | some sid =>
        g.record (GameEvent.triggerModeChosen g.turnNumber sid idx (lifetime := lifetime))
      | none => g
    let g :=
      match g.findObject? objId with
      | some obj =>
        let g := g.record (GameEvent.announced g.turnNumber objId (modes := #[idx]))
        match (g.triggerModesOf obj)[idx]? with
        | some m =>
          if m.requiresTarget then
            let eff := g.expandEachOpponentEffect p m (some obj.id)
            g.changeObject obj.id (.abilityEffect (some eff))
          else g
        | none => g
      | none => g
    let g := g.record (GameEvent.facedDilemma g.turnNumber p (source? := some objId))
    let g := g.logMsg s!"{(g.player p).name} chooses mode {idx + 1}"
    return g.finishResolutionChoice
  | .stackTriggerUnusedMode _ _ available _, .decline =>
    if available.isEmpty then return g.finishResolutionChoice
    else throw "Choose an unused mode"
  | .stackTriggerUnusedMode .., _ => throw "Choose an unused mode"
  | .stackHydeMode objId, .mode idx =>
    if idx > 1 then throw "Choose mode 0 or 1 (CR 700.2)"
    let some obj := g.findObject? objId | return g.finishResolutionChoice
    let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := #[idx]))
    let g := g.logMsg s!"{(g.player p).name} chooses mode {idx + 1}"
    return g.finishResolutionChoice
  | .stackHydeMode .., _ => throw "Choose mode 0 or 1"
  | .chooseKeyword id options, .mode idx =>
    let some choice := options[idx]? | throw "No such choice"
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield then
        let g := g.logMsg s!"{(g.player p).name} chooses {ToOracle.toOracle {} choice}"
        return (g.grantKeywordsUntilEot o #[choice]).finishResolutionChoice
      else return g.finishResolutionChoice
    | none => return g.finishResolutionChoice
  | .chooseKeyword _ options, .decline =>
    if options.isEmpty then return g.finishResolutionChoice
    else throw "Choose one of the keywords"
  | .chooseKeyword .., _ => throw "Choose one of the keywords"
  | .sacrificeCreatureEach controller rest chosen, .objects #[id] =>
    let some o := g.findObject? id | throw "no such object"
    if !o.isOnBattlefield || !g.isCreature o || !g.controlledBy o p then
      throw "Choose a creature you control"
    let g := g.logMsg s!"{(g.player p).name} chooses {g.name o}"
    return (g.continueSacrificeEach controller rest (chosen.push id)).finishResolutionChoice
  | .sacrificeCreatureEach controller rest chosen, .decline =>
    if (g.creaturesControlledBy p).isEmpty then
      return (g.continueSacrificeEach controller rest chosen).finishResolutionChoice
    else throw "Choose a creature to sacrifice"
  | .sacrificeCreatureEach .., _ => throw "Choose a creature to sacrifice"
  | .discardTwo controller rest draws chosen, .objects ids =>
    let hand := g.discardableHandIds p
    if ids.size != 2 || ids[0]! == ids[1]! || !ids.all hand.contains then
      throw "Choose two different cards from your hand"
    let g := g.continueDiscardTwo controller rest draws (chosen.push (p, ids))
    return g.finishResolutionChoice
  | .discardTwo controller rest draws chosen, .decline =>
    let hand := g.discardableHandIds p
    if hand.size < 2 then
      return (g.continueDiscardTwo controller rest draws (chosen.push (p, hand))).finishResolutionChoice
    else throw "Choose two cards to discard"
  | .discardTwo .., _ => throw "Choose two cards to discard"
  | .mayMoveAllCounters fromId toId, .accept =>
    match g.findObject? fromId, g.findObject? toId with
    | some src, some dst =>
      if !src.isOnBattlefield || !dst.isOnBattlefield then return g.finishResolutionChoice
      else
        let g := g.withBatch none fun g =>
          let moved := src.status
          let srcName := g.name src
          let dstBefore := dst.status.toCounterBag
          let g := g.removeAllCountersFrom src.id (byPlayer := some p)
          match g.findObject? toId with
          | none => g
          | some dst =>
            if !dst.isOnBattlefield then g
            else
              let msg := s!"All counters move from {srcName} onto {g.name dst}"
              let g := g.putCountersExceptPlusOne dst.id moved (byPlayer := some p)
              let g :=
                if moved.plusOnePlusOne > 0 then
                  match g.findObject? toId with
                  | some dst2 =>
                    if dst2.isOnBattlefield then g.addPlusOnePlusOneTo dst2 moved.plusOnePlusOne
                    else g
                  | none => g
                else g
              if let .chooseReplacement .. := g.pending then
                g.chainPendingReplacement (.finishPostStep (.logIfCountersIncreased toId dstBefore msg))
              else
                g.logIfCountersIncreased toId dstBefore msg
        return g.finishResolutionChoice
    | _, _ => return g.finishResolutionChoice
  | .mayMoveAllCounters .., .decline => return g.finishResolutionChoice
  | .mayMoveAllCounters .., _ => throw "Answer accept or decline"
  | .crew abilityId vehicleId n, .objects ids =>
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    let prop? := g.proposedSpell
    if (g.findObject? vehicleId).isNone && prop?.isNone then
      throw "The Vehicle is gone"
    let vName :=
      match g.findObject? vehicleId with
      | some vehicle => g.name vehicle
      | none =>
        match prop? with
        | some pr =>
          if pr.originalSnapshot.name.isEmpty then g.name pr.original
          else pr.originalSnapshot.name
        | none => "Vehicle"
    if ids.toList.eraseDups.length != ids.size then throw "Choose each creature once"
    let exclSelf :=
      ((prop?.bind (·.activation)).map (fun a => crewExcludesSelf a.cost)).getD true ||
        prop?.any (·.tapSource)
    let crew ← ids.mapM (fun id => do
      let some c := g.findObject? id | throw "no such object"
      if !c.isOnBattlefield || !g.isCreature c || !g.controlledBy c p || c.status.tapped ||
          (exclSelf && id == vehicleId) then
        throw s!"{g.name c} can't crew {vName}"
      pure c)
    let total : Int := crew.foldl (fun acc c => acc + g.effectiveCrewPowerInt c vehicleId) 0
    if total < Int.ofNat n then throw s!"Total power {total} is less than {n}"
    let outerCont? := g.pendingReplacement
    let openCont := g.proposalHadOpenContinuation
    let g0 := if outerCont?.isSome then g.change (.pendingReplacement none) else g
    let cause := some (EventCause.costPayment .tap p (some abilityId))
    let g := g0.withProposalAction .costAction fun g =>
      g.withBatch cause fun g =>
        crew.foldl (fun g c =>
          g.becomeTapped (g.object! c.id) (cause := cause)) g
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let g :=
      if paused then
        g.chainPendingReplacement (.finishPostStep .markNonManaCostPaid)
      else if g.proposedSpell.isSome then
        g.changeProposal (.choiceCostPaid true)
      else g
    let g := g.logMsg s!"{(g.player p).name} crews {vName}"
    match g.proposedSpell.filter (fun pr => g.propHasRemainingExtraCosts pr) with
    | some curProp =>
      let picks := (curProp.activation.map costPicksOf).getD #[]
      let completedAfterContinue (gCur : Game) : Bool :=
        (gCur.findObject? curProp.spellId).any (·.zone == .stack)
      if picks.isEmpty && !paused then
        let g :=
          match outerCont? with
          | some outer => g.chainPendingReplacement outer
          | none => g
        let g ← g.continueCostPicks curProp picks true
          (hadOuterReplacement := false)
          (hadOpenContinuation := some openCont)
        if g.proposedSpell.isNone && !completedAfterContinue g then
          return g
        return g.resumeAfterBecomeCast
      else
        let g ← g.continueCostPicks curProp picks true
          (hadOuterReplacement := outerCont?.isSome)
          (hadOpenContinuation := some openCont)
        if g.proposedSpell.isNone && !completedAfterContinue g then
          return g
        let g :=
          match outerCont? with
          | some outer =>
            if picks.isEmpty && !curProp.needsSacrificeOther then
              g.chainProposalOuterCont p outer (openCont := openCont)
            else g.chainPendingReplacement outer
          | none => g
        return g.resumeAfterBecomeCast
    | none =>
      let g :=
        if !paused then
          match outerCont? with
          | some outer => g.chainProposalOuterCont p outer (openCont := openCont)
          | none => g
        else g
      let actName := ((g.findObject? vehicleId).map g.name).getD vName
      let g := (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivated p
        actName (some vehicleId)
        (activation := prop?.bind (·.activation))
        (abilityId := some abilityId)
        (sourceSnapshot := prop?.map (·.originalSnapshot))
        (sourceOriginal := prop?.map (·.original))
        (hadOuterReplacement := outerCont?.isSome)
        (hadOpenContinuation := some openCont)
      if prop?.isSome && g.proposedSpell.isNone &&
          !(g.findObject? abilityId).any (·.zone == .stack) then
        return g
      let g :=
        if paused then
          match outerCont? with
          | some outer => g.chainProposalOuterCont p outer (openCont := openCont)
          | none => g
        else g
      return g.resumeAfterBecomeCast
  | .crew _ vehicleId n, .decline =>
    let exclSelf :=
      ((gPre.proposedSpell.bind (·.activation)).map (fun a => crewExcludesSelf a.cost)).getD true ||
        gPre.proposedSpell.any (·.tapSource)
    let totalAvail :=
      ((gPre.creaturesControlledBy p).filter (fun c => (!exclSelf || c.id != vehicleId) && !c.status.tapped)).foldl
        (fun acc c => acc + gPre.effectiveCrewPower c vehicleId) 0
    if totalAvail < n || !gPre.proposalCostPromptStillPayable p gPre.pending then
      gPre.reverseProposedSpell? (resumeContinuation := true)
        (extraLog := if totalAvail < n then some s!"{(gPre.player p).name} doesn't crew" else none)
    else if gPre.proposedSpell.any (·.cost.includesManaPayment) then
      throw "Part of the cost is already paid; the activation can't be cancelled"
    else
      throw "Choose creatures to tap to crew (CR 602.2b)"
  | .crew .., _ => throw "Choose creatures to tap, or decline"
  | .costPicks sourceId picks paid, .objects ids =>
    let some prop := g.proposedSpell | throw "No activation is being paid for"
    let some pick := picks[0]? | throw "No cost is left to pay"
    let tapSrc := prop.tapSource
    let sacSrc :=
      prop.sacrificeSource ||
        prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      prop.discardSource ||
        prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    if !(gPre.sourceStillPayable prop && gPre.canPayLife prop.caster prop.payLife) ||
        !gPre.costPicksPayable p (some sourceId)
          (costPicksWithSacrificeOther picks prop.needsSacrificeOther)
          (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc) then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    if let .custom (.removeCounters _ none _) := pick then
      if ids.size != pick.count then
        throw s!"Choose {pick.count} to {pick.phrase}"
      for id in ids do
        let some o := g.findObject? id | throw "no such object"
        if !g.costPickAllows p (some sourceId) pick o
            (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc) then
          throw s!"{g.name o} can't be used to {pick.phrase}"
      for id in ids.toList.eraseDups do
        let needed := (ids.filter (· == id)).size
        let some o := g.findObject? id | throw "no such object"
        if o.status.toCounterBag.foldl (fun acc (_, n) => acc + n) 0 < needed then
          throw s!"{g.name o} doesn't have {needed} counter(s) to remove"
      match resolveCostCounterKinds g ids #[] with
      | .inl (tid, kinds, remIds, acc) =>
        return g.change (.pending (.resolutionChoice p
          (.chooseCostCounterKinds (some sourceId) picks paid tid kinds remIds acc none)))
      | .inr finalChosen =>
        return (← finishProposalCostPick g p prop sourceId picks pick
          (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) tapSrc sacSrc discSrc)
    finishProposalCostPick g p prop sourceId picks pick ids #[] tapSrc sacSrc discSrc
  | .costPicks _ _ false, .decline =>
    g.reverseProposedSpell? (resumeContinuation := true)
  | .costPicks sourceId picks true, .decline =>
    let tapSrc := gPre.proposedSpell.any (·.tapSource)
    let sacSrc :=
      gPre.proposedSpell.any fun prop =>
        prop.sacrificeSource ||
          prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      gPre.proposedSpell.any fun prop =>
        prop.discardSource ||
          prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let allPicks :=
      costPicksWithSacrificeOther picks (gPre.proposedSpell.any (·.needsSacrificeOther))
    if picks.isEmpty || !gPre.proposalCostPromptStillPayable p gPre.pending ||
        (!allPicks.isEmpty &&
          !gPre.costPicksPayable p (some sourceId) allPicks
            (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc)) then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    throw "Part of the cost is already paid; the activation can't be cancelled"
  | .costPicks .., _ => throw "Choose what to pay the cost with, or decline to cancel"
  | .chooseCostCounterKinds sourceId? picks paid tid kinds remIds chosen nextInstr?, .mode idx =>
    let some k := kinds[idx]? | throw "Choose a counter kind to remove"
    match nextInstr? with
    | none =>
      let some prop := g.proposedSpell | throw "No activation is being paid for"
      let some sourceId := sourceId? | throw "No activation is being paid for"
      let some pick := picks[0]? | throw "No cost is left to pay"
      let tapSrc := prop.tapSource
      let sacSrc :=
        prop.sacrificeSource ||
          prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
      let discSrc :=
        prop.discardSource ||
          prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
      if !gPre.proposalCostPromptStillPayable p gPre.pending then
        return (← gPre.reverseProposedSpell? (resumeContinuation := true))
      let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
      let some o := g.findObject? tid | throw "no such object"
      if o.status.counterCount k ≤ usedK then
        throw s!"{g.name o} doesn't have {k.countersPhrase (usedK + 1)} to remove"
      let chosen' := chosen.push (tid, k)
      match resolveCostCounterKinds g remIds chosen' with
      | .inl (nextTid, nextKinds, nextRemIds, nextAcc) =>
        return g.change (.pending (.resolutionChoice p
          (.chooseCostCounterKinds (some sourceId) picks paid nextTid nextKinds nextRemIds nextAcc none)))
      | .inr finalChosen =>
        finishProposalCostPick g p prop sourceId picks pick
          (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) tapSrc sacSrc discSrc
    | some next =>
      let some pick := picks[0]? | return g.finishResolutionChoice
      let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
      let some o := g.findObject? tid | throw "no such object"
      if o.status.counterCount k ≤ usedK then
        throw s!"{g.name o} doesn't have {k.countersPhrase (usedK + 1)} to remove"
      let chosen' := chosen.push (tid, k)
      match resolveCostCounterKinds g remIds chosen' with
      | .inl (nextTid, nextKinds, nextRemIds, nextAcc) =>
        return g.change (.pending (.resolutionChoice p
          (.chooseCostCounterKinds sourceId? picks paid nextTid nextKinds nextRemIds nextAcc (some next))))
      | .inr finalChosen =>
        let abId := resolvingForObj <|> sourceId?
        let g ← g.payCostPick p abId sourceId? pick (finalChosen.map Prod.fst)
          (counterKinds := finalChosen.map Prod.snd)
        let g := applyOrChainInstr g p next sourceId?
        return g.finishResolutionChoice
  | .chooseCostCounterKinds _ _ _ _ _ _ _ (some _), .decline =>
    return g.finishResolutionChoice
  | .chooseCostCounterKinds _ _ false _ _ _ _ none, .decline =>
    g.reverseProposedSpell? (resumeContinuation := true)
  | .chooseCostCounterKinds _ _ true _ _ _ _ none, .decline =>
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    throw "Part of the cost is already paid; the activation can't be cancelled"
  | .chooseCostCounterKinds _ _ paid _ _ _ _ nextInstr?, _ =>
    if nextInstr?.isSome || !paid then
      throw "Choose a counter kind to remove, or decline"
    else
      throw "Choose a counter kind to remove"
  | .chooseCreatureType types, .mode idx =>
    let some sub := types[idx]? | throw "No such creature type"
    let g := g.logMsg s!"{(g.player p).name} chooses {sub}"
    match bindInterpChoiceOverride? g { chosenSubtype? := some sub, succeeded := true } with
    | some g' => return g'.finishResolutionChoice
    | none =>
      let n := ((g.creaturesControlledBy p).filter (fun o => g.hasSubtype o sub)).size
      return (g.createTreasureTokens p n).finishResolutionChoice
  | .chooseCreatureType _, .name t =>
    let some sub := CardSubtype.ofOracle? t | throw "Choose a creature type"
    let g := g.logMsg s!"{(g.player p).name} chooses {sub}"
    match bindInterpChoiceOverride? g { chosenSubtype? := some sub, succeeded := true } with
    | some g' => return g'.finishResolutionChoice
    | none =>
      let n := ((g.creaturesControlledBy p).filter (fun o => g.hasSubtype o sub)).size
      return (g.createTreasureTokens p n).finishResolutionChoice
  | .chooseCreatureType types, .decline =>
    if types.isEmpty then return g.finishResolutionChoice
    else throw "Choose a creature type"
  | .chooseCreatureType _, _ => throw "Choose a creature type"
  | .maySacrificeAnotherCreatureForPower sourceId, .objects #[id] =>
    let some o := g.findObject? id | throw "no such object"
    if o.id == sourceId || !o.isOnBattlefield || !g.controlledBy o p || !g.isCreature o then
      throw s!"Can't sacrifice {g.name o}"
    let pw := (g.power o).toNat
    let g := g.sacrificeToGraveyard o s!"{(g.player p).name} sacrifices {g.name o}"
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.addPlusOnesToSource sourceId pw))
      else
        g.runPostStep (.addPlusOnesToSource sourceId pw)
    return g.finishResolutionChoice
  | .maySacrificeAnotherCreatureForPower _, .decline =>
    return g.finishResolutionChoice
  | .maySacrificeAnotherCreatureForPower _, _ => throw "Choose a creature to sacrifice, or decline"
  | .maySacrificeAnotherForDrawTreasure sourceId, .objects #[id] =>
    let some o := g.findObject? id | throw "no such object"
    if o.id == sourceId || !o.isOnBattlefield || !g.controlledBy o p ||
        !(g.isCreature o || g.isArtifact o) then
      throw s!"Can't sacrifice {g.name o}"
    let g := g.sacrificeToGraveyard o s!"{(g.player p).name} sacrifices {g.name o}"
    let drawnBody : Instruction := .seq #[
      Instruction.drawFixed 1 .you,
      Instruction.createTokensFixed .treasure 1]
    return (applyOrChainInstr g p drawnBody (some sourceId)).finishResolutionChoice
  | .maySacrificeAnotherForDrawTreasure _, .decline =>
    return g.finishResolutionChoice
  | .maySacrificeAnotherForDrawTreasure _, _ => throw "Choose a creature or artifact to sacrifice, or decline"
  | .maySacrificeThese n ids, .objects chosen =>
    if chosen.size != n || chosen.toList.eraseDups.length != chosen.size ||
        !chosen.all (ids.contains ·) then
      throw s!"Choose {n} to sacrifice, or decline"
    for id in chosen do
      let some o := g.findObject? id | throw "no such object"
      if !o.isOnBattlefield || !g.controlledBy o p then
        throw s!"Can't sacrifice {g.name o}"
    let preBf := g.battlefield
    let g := g.withBatch none fun g =>
      g.sacrificePermanentsLoop (chosen.map ((p, ·))) (preBattlefield := some preBf)
    return g.finishResolutionChoice
  | .maySacrificeThese _ _, .decline =>
    return g.finishResolutionChoice
  | .maySacrificeThese n _, _ => throw s!"Choose {n} to sacrifice, or decline"
  | .mayPaySymbolsThen symbols next sourceId, .accept =>
    let cost : ManaCost := { symbols := symbols }
    if !(g.player p).manaPool.canPay cost then
      throw s!"{(g.player p).name} cannot pay that cost; add mana first"
    let g ← g.payCost p cost
      (forObject := resolvingForObj <|> some sourceId)
    return (applyOrChainInstr g p next (some sourceId)).finishResolutionChoice
  | .mayPaySymbolsThen .., .decline =>
    return g.finishResolutionChoice
  | .mayPaySymbolsThen .., _ => throw "Pay (accept), or decline"
  | .attachAnyEquipment hostId eligible, .objects ids =>
    if !ids.all (eligible.contains ·) || ids.toList.eraseDups.length != ids.size then
      throw "Choose Equipment you control"
    let some _ := g.findObject? hostId | return g.finishResolutionChoice
    let g := g.withBatch none fun g => Id.run do
      let mut g := g
      for id in ids do
        match g.findObject? id, g.findObject? hostId with
        | some eq, some host =>
          if eq.attachedTo != some hostId && g.canAttachEquipmentTo eq host then
            g := g.attachSourceTo eq host
        | _, _ => pure ()
      return g
    return g.finishResolutionChoice
  | .attachAnyEquipment .., .decline => return g.finishResolutionChoice
  | .attachAnyEquipment .., _ => throw "Choose Equipment to attach, or decline"
  | .sacrificeLeastPower ids, .objects #[id] =>
    if !ids.contains id then throw "Choose a creature tied for the least power"
    return (g.sacrificeLeastPowerCreature p (some id)).finishResolutionChoice
  | .sacrificeLeastPower ids, .decline =>
    if !ids.any (fun id => (g.findObject? id).any (fun o => o.isOnBattlefield && g.controlledBy o p)) then
      return g.finishResolutionChoice
    else throw "Choose a creature tied for the least power"
  | .sacrificeLeastPower _, _ => throw "Choose a creature tied for the least power"
  | .mayPayPickThen pick next sourceId, .objects ids =>
    let abId := resolvingForObj <|> sourceId
    if let .custom (.removeCounters _ none _) := pick then
      if ids.size != pick.count then
        throw s!"Choose {pick.count} to {pick.phrase}"
      for id in ids do
        let some o := g.findObject? id | throw "no such object"
        if !g.costPickAllows p sourceId pick o then
          throw s!"{g.name o} can't be used to {pick.phrase}"
      for id in ids.toList.eraseDups do
        let needed := (ids.filter (· == id)).size
        let some o := g.findObject? id | throw "no such object"
        if o.status.toCounterBag.foldl (fun acc (_, n) => acc + n) 0 < needed then
          throw s!"{g.name o} doesn't have {needed} counter(s) to remove"
      match resolveCostCounterKinds g ids #[] with
      | .inl (tid, kinds, remIds, acc) =>
        return g.change (.pending (.resolutionChoice p
          (.chooseCostCounterKinds sourceId #[pick] false tid kinds remIds acc (some next))))
      | .inr finalChosen =>
        let g ← g.payCostPick p abId sourceId pick (finalChosen.map Prod.fst)
          (counterKinds := finalChosen.map Prod.snd)
        let g := applyOrChainInstr g p next sourceId
        return g.finishResolutionChoice
    let g ← g.payCostPick p abId sourceId pick ids
    let g := applyOrChainInstr g p next sourceId
    return g.finishResolutionChoice
  | .mayPayPickThen .., .decline =>
    return g.finishResolutionChoice
  | .mayPayPickThen pick .., _ => throw s!"Choose what to {pick.phrase}, or decline"
  | .addManaColors left use, .mode idx =>
    let some c := Color.all[idx]? | throw "Choose white, blue, black, red, or green (0-4)"
    let g := g.addMana p (.colored c) 1
      (source := g.currentResolvingContext?.bind Prod.fst)
      (restriction := some use)
    let g := g.logMsg s!"{(g.player p).name} adds {ManaType.colored c} ({use.label})"
    if left > 1 then return g.change (.pending (.resolutionChoice p (.addManaColors (left - 1) use)))
    return g.finishResolutionChoice
  | .addManaColors .., _ => throw "Choose a color for the mana"
  | .mayPayExtort sourceId, .accept =>
    let cost : ManaCost := { symbols := #[.hybrid .white .black] }
    if !(g.player p).manaPool.canPay cost then
      throw s!"{(g.player p).name} cannot pay \{W/B}; add mana first"
    let g ← g.payCost p cost
      (forObject := resolvingForObj <|> sourceId)
    return (g.extortDrain p).finishResolutionChoice
  | .mayPayExtort _, .decline => return (g.logMsg "Extort is not paid").finishResolutionChoice
  | .mayPayExtort _, _ => throw "Pay {W/B} (accept), or decline"
  | .mayDrawThenDiscard n k, .accept =>
    return (g.drawThenBeginDiscard p n (discardRounds := k)).finishResolutionChoice
  | .mayDrawThenDiscard .., .decline => return g.finishResolutionChoice
  | .mayDrawThenDiscard .., _ => throw "Answer accept or decline"
  | .sacrificeNontokenEach rest chosen, .objects #[id] =>
    let some o := g.findObject? id | throw "no such object"
    if !o.isOnBattlefield || !g.isCreature o || o.printed.isToken || !g.controlledBy o p then
      throw "Choose a nontoken creature you control"
    return (g.continueNontokenSacrifices rest (chosen.push id)).finishResolutionChoice
  | .sacrificeNontokenEach rest chosen, .decline =>
    if ((g.creaturesControlledBy p).filter (!·.printed.isToken)).isEmpty then
      return (g.continueNontokenSacrifices rest chosen).finishResolutionChoice
    else throw "Choose a nontoken creature to sacrifice"
  | .sacrificeNontokenEach .., _ => throw "Choose a nontoken creature to sacrifice"
  | .mayCreateTokens kind n copyEnv, .accept =>
    return (g.createKindTokens p kind n (copyEnv := copyEnv)).finishResolutionChoice
  | .mayCreateTokens .., .decline => return g.finishResolutionChoice
  | .mayCreateTokens .., _ => throw "Answer accept or decline"
  | .mayBecomeBasePT id pw tw, .accept =>
    match g.findObject? id with
    | some o =>
      if o.isOnBattlefield then
        let g := g.createEffect (.setBasePTUntilEot o.id (pw, tw))
        return (g.logMsg s!"{g.name o}'s base power and toughness become {pw}/{tw} until end of turn").finishResolutionChoice
      else return g.finishResolutionChoice
    | none => return g.finishResolutionChoice
  | .mayBecomeBasePT .., .decline => return g.finishResolutionChoice
  | .mayBecomeBasePT .., _ => throw "Answer accept or decline"
  | .mayRevealToHand looked eligible anyOrder, .objects #[id] =>
    if !eligible.contains id then throw "Choose one of the eligible cards"
    let some o := g.findObject? id | throw "no such object"
    let name := g.name o
    let (g, cause) := g.allocDelayedCause (some p)
    let g := g.record (GameEvent.revealed g.turnNumber p #[id] (cause := some cause))
    let (g, _) := g.move id (.hand p) none (cause := some cause)
    let g := g.logMsg s!"{(g.player p).name} reveals {name} and puts it into their hand"
    let rest := looked.filter (· != id)
    let g :=
      if anyOrder then g.offerBottomAnyOrder p rest (cause := some cause)
      else g.requestOrderInto rest (.library p)
        s!"{(g.player p).name} puts the rest on the bottom of their library in a random order"
        (cause := some cause)
    return g.finishResolutionChoice
  | .mayRevealToHand looked _ anyOrder, .decline =>
    let g :=
      if anyOrder then g.offerBottomAnyOrder p looked
      else g.requestOrderInto looked (.library p)
        s!"{(g.player p).name} puts the cards on the bottom of their library in a random order"
    return g.finishResolutionChoice
  | .mayRevealToHand .., _ => throw "Choose a card to reveal, or decline"
  | .nickFuryPut looked eligible, .objects #[id] =>
    if !eligible.contains id then throw "That card can't be put onto the battlefield"
    let rest := looked.filter (· != id)
    let (g, cause) := g.allocDelayedCause (some p)
    let g := g.enterFromNickFury p id (cause := some cause)
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.nickFuryMayTransformOrBottom p id rest (some cause)))
      else
        g.runPostStep (.nickFuryMayTransformOrBottom p id rest (some cause))
    return g.finishResolutionChoice
  | .nickFuryPut looked _, .decline =>
    return (g.putRestOnBottomRandom p looked).finishResolutionChoice
  | .nickFuryPut .., _ => throw "Put a card onto the battlefield, or decline"
  | .nickFuryMayTransform id rest, .accept =>
    let cause := g.lastMoveCauseOf? id
    let g := g.transformPermanent p (some id) (cause := cause)
    return (g.putRestOnBottomRandom p rest (cause := cause)).finishResolutionChoice
  | .nickFuryMayTransform id rest, .decline =>
    let cause := g.lastMoveCauseOf? id
    return (g.putRestOnBottomRandom p rest (cause := cause)).finishResolutionChoice
  | .nickFuryMayTransform .., _ => throw "Transform it (accept), or decline"
  | .orderLibraryBottom ids, .objects ordered =>
    if ordered.size != ids.size || ordered.toList.eraseDups.length != ordered.size ||
        !ordered.all (ids.contains ·) then
      throw "Put every remaining card on the bottom, in the order you choose"
    let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
    let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
    return (g.moveIdsInOrder ordered (.library p) (cause := cause)
      (log := s!"{(g.player p).name} puts the rest on the bottom of their library in the chosen order")).finishResolutionChoice
  | .orderLibraryBottom ids, .decline =>
    let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
    let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
    return (g.moveIdsInOrder ids (.library p) (cause := cause)
      (log := s!"{(g.player p).name} puts the rest on the bottom of their library in the chosen order")).finishResolutionChoice
  | .orderLibraryBottom _, _ => throw "Choose the order for the bottom of your library"
  | .mayPayManaForReflexive cost maxTimes reflexive sourceId, .accept
  | .mayPayManaForReflexive cost maxTimes reflexive sourceId, .mode _ =>
    let times := match answer with | .mode n => n | _ => 1
    if times == 0 then return g.finishResolutionChoice
    if times > maxTimes then throw s!"Pay at most {maxTimes} times"
    let total : ManaCost := { symbols := (List.replicate times cost.toList).flatten.toArray }
    if !(g.player p).manaPool.canPay total then
      throw s!"{(g.player p).name} cannot pay {total}; add mana first"
    let g ← g.payCost p total
      (forObject := resolvingForObj <|> sourceId)
    let g := g.logMsg s!"{(g.player p).name} pays {total}"
    return (g.putReflexiveTrigger p sourceId reflexive
      (lastKnownPower := some (Int.ofNat times))).finishResolutionChoice
  | .mayPayManaForReflexive .., .decline =>
    let g := g.logMsg "The cost isn't paid. The reflexive ability doesn't trigger."
    return g.finishResolutionChoice
  | .mayPayManaForReflexive .., _ => throw "Pay (accept, or a number of times), or decline"
  | .mayTapSourceThen next sourceId, .accept =>
    match g.findObject? sourceId with
    | some o =>
      if o.isOnBattlefield && !o.status.tapped then
        let g := g.becomeTapped o
        return (applyOrChainInstr g p next (some sourceId)).finishResolutionChoice
      else throw s!"{g.name o} can't be tapped"
    | none => throw "The source is gone"
  | .mayTapSourceThen .., .decline =>
    return g.finishResolutionChoice
  | .mayTapSourceThen .., _ => throw "Answer accept or decline"
  | .hawkeyeModes left chosen objId?, .mode idx =>
    let some e := hawkeyeModeEffects[idx]? | throw "Choose Net (0), Explosive (1), or Boomerang (2)"
    if chosen.contains idx then throw "That mode was already chosen (CR 700.2d)"
    let some objId := objId? | return g.finishResolutionChoice
    let some obj := g.findObject? objId | return g.finishResolutionChoice
    if !g.triggerModeChoosable p obj e then
      throw "That mode has no legal target (CR 603.3c / 700.2b)"
    let g := g.logMsg s!"{(g.player p).name} chooses {e.toNotation}"
    let chosen := chosen.push idx
    let anyMoreChoosable := (List.range hawkeyeModeEffects.size).any (fun i =>
      !chosen.contains i && (hawkeyeModeEffects[i]?.any (g.triggerModeChoosable p obj)))
    if chosen.size < left && anyMoreChoosable then
      return g.change (.pending (.resolutionChoice p (.hawkeyeModes left chosen (some objId))))
    let sorted := chosen.qsort (· < ·)
    let eff := hawkeyeArrowsEffect sorted
    let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
    let g := g.changeObject obj.id (.abilityEffect (some eff))
    let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
    return g.finishResolutionChoice
  | .hawkeyeModes _ chosen objId?, .decline =>
    let some objId := objId? | return g.finishResolutionChoice
    let some obj := g.findObject? objId | return g.finishResolutionChoice
    let sorted := chosen.qsort (· < ·)
    let eff : Effect :=
      if sorted.isEmpty then { body := .noop }
      else hawkeyeArrowsEffect sorted
    let g := g.record (GameEvent.announced g.turnNumber obj.id (modes := sorted))
    let g := g.changeObject obj.id (.abilityEffect (some eff))
    let g := if !eff.requiresTarget then g.change (.stackEntry obj.id (.targetsAnnounced true)) else g
    return g.finishResolutionChoice
  | .hawkeyeModes .., _ => throw "Choose a mode, or decline to stop"
  | .discardThenDraw, .objects #[id] =>
    if !(g.discardableHandIds p).contains id then throw "That card is not in your hand"
    let g := g.discardFromHand p id
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.drawCardsPlayer p 1))
      else
        g.draw p 1
    return g.finishResolutionChoice
  | .discardThenDraw, .decline =>
    if (g.discardableHandIds p).isEmpty then
      return (g.draw p 1).finishResolutionChoice
    else throw "Choose a card to discard"
  | .discardThenDraw, _ => throw "Choose a card to discard"
  | .zemoBoastExile abilityId sourceId, .objects ids =>
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    if ids.toList.eraseDups.length != ids.size then throw "Choose each card once"
    let prop? := g.proposedSpell
    let col :=
      match g.findObject? sourceId <|> prop?.map (·.original) with
      | some src => TextChange.applyColor (g.evalLayer3 src) .black
      | none => .black
    if !g.canPayZemoBoast p ids col then
      throw "Choose black cards from your graveyard with fifteen or more black mana symbols among their mana costs"
    let outerCont? := g.pendingReplacement
    let openCont := g.proposalHadOpenContinuation
    let g0 := if outerCont?.isSome then g.change (.pendingReplacement none) else g
    let cause := some (EventCause.costPayment .exile p (some abilityId))
    let g := g0.withProposalAction .costAction fun g =>
      g.withBatch cause fun g =>
        g.exileZemoBoastCards p abilityId ids
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let g :=
      if paused then
        g.chainPendingReplacement (.finishPostStep (.finishZemoBoastExileLogs p sourceId ids))
      else
        g.runPostStep (.finishZemoBoastExileLogs p sourceId ids)
    match g.proposedSpell.filter (fun pr => g.propHasRemainingExtraCosts pr) with
    | some curProp =>
      let picks := (curProp.activation.map costPicksOf).getD #[]
      let completedAfterContinue (gCur : Game) : Bool :=
        (gCur.findObject? curProp.spellId).any (·.zone == .stack)
      if picks.isEmpty && !paused then
        let g :=
          match outerCont? with
          | some outer => g.chainPendingReplacement outer
          | none => g
        let g ← g.continueCostPicks curProp picks true
          (hadOuterReplacement := false)
          (hadOpenContinuation := some openCont)
        if g.proposedSpell.isNone && !completedAfterContinue g then
          return g
        return g.resumeAfterBecomeCast
      else
        let g ← g.continueCostPicks curProp picks true
          (hadOuterReplacement := outerCont?.isSome)
          (hadOpenContinuation := some openCont)
        if g.proposedSpell.isNone && !completedAfterContinue g then
          return g
        let g :=
          match outerCont? with
          | some outer =>
            if picks.isEmpty && !curProp.needsSacrificeOther then
              g.chainProposalOuterCont p outer (openCont := openCont)
            else g.chainPendingReplacement outer
          | none => g
        return g.resumeAfterBecomeCast
    | none =>
      let g :=
        if !paused then
          match outerCont? with
          | some outer => g.chainProposalOuterCont p outer (openCont := openCont)
          | none => g
        else g
      let name := ((g.findObject? sourceId).map g.name).getD
        ((prop?.map (fun pr =>
          if pr.originalSnapshot.name.isEmpty then g.name pr.original
          else pr.originalSnapshot.name)).getD "Baron Helmut Zemo")
      let g := (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivated p
        name (some sourceId)
        (some (prop?.bind (fun pr => pr.activation) |>.getD ActivatedAbility.zemoBoastAbility))
        (abilityId := some abilityId)
        (sourceSnapshot := prop?.map (fun pr => pr.originalSnapshot))
        (sourceOriginal := prop?.map (fun pr => pr.original))
        (hadOuterReplacement := outerCont?.isSome)
        (hadOpenContinuation := some openCont)
      if prop?.isSome && g.proposedSpell.isNone &&
          !(g.findObject? abilityId).any (·.zone == .stack) then
        return g
      let g :=
        if paused then
          match outerCont? with
          | some outer => g.chainProposalOuterCont p outer (openCont := openCont)
          | none => g
        else g
      return g.resumeAfterBecomeCast
  | .zemoBoastExile _ sourceId, .decline =>
    let col :=
      match gPre.findObject? sourceId <|> gPre.proposedSpell.map (·.original) with
      | some src => TextChange.applyColor (gPre.evalLayer3 src) .black
      | none => .black
    let allCands := (gPre.player p).graveyard.filter (fun id =>
      (gPre.findObject? id).any (fun card => isDiscardableCard card && (gPre.colors card).contains col))
    if !gPre.canPayZemoBoast p allCands col || !gPre.proposalCostPromptStillPayable p gPre.pending then
      gPre.reverseProposedSpell? (resumeContinuation := true)
        (extraLog := if !gPre.canPayZemoBoast p allCands col then some s!"{(gPre.player p).name} doesn't boast" else none)
    else if gPre.proposedSpell.any (·.cost.includesManaPayment) then
      throw "Part of the cost is already paid; the activation can't be cancelled"
    else
      throw "Choose cards to exile to pay the boast cost (CR 602.2b)"
  | .zemoBoastExile .., _ => throw "Choose the cards to exile, or decline"
  | .mayCastCascade cardId others, .accept =>
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
    let g :=
      match g.pendingReplacement with
      | some outer => g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.changes #[
      .postCastCleanup (some (.cascadeBottom p cardId others)),
      .pending .none
    ]
    let g := g.castAsPartOfResolution p cardId (callerCheckpoint := true)
    if g.pending != .none then
      return g
    else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
      let g := g.runPostCastCleanup
      return if g.pending != .none then g else g.finishResolutionChoice
    else
      return g.finishResolutionChoice
  | .mayCastCascade cardId others, .decline =>
    let cause := g.lastMoveCauseOf? cardId
    return (g.requestOrderInto (others.push cardId) (.library p)
      s!"{(g.player p).name} puts the exiled cards on the bottom of their library in a random order"
      (cause := cause)).finishResolutionChoice
  | .mayCastCascade .., _ => throw "Cast it (accept), or decline"
  | .mayCastGrima cardId others victim, .accept =>
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
    let g :=
      match g.pendingReplacement with
      | some outer => g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.changes #[
      .postCastCleanup (some (.grimaBottom victim cardId others)),
      .pending .none
    ]
    let g := g.castAsPartOfResolution p cardId (callerCheckpoint := true)
    if g.pending != .none then
      return g
    else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
      let g := g.runPostCastCleanup
      return if g.pending != .none then g else g.finishResolutionChoice
    else
      return g.finishResolutionChoice
  | .mayCastGrima cardId others victim, .decline =>
    let cause := g.lastMoveCauseOf? cardId
    return (g.requestOrderInto (others.push cardId) (.library victim)
      s!"{(g.player victim).name} puts the exiled cards on the bottom of their library in a random order"
      (cause := cause)).finishResolutionChoice
  | .mayCastGrima .., _ => throw "Cast it (accept), or decline"
  | .mayCastCopy copyId, .accept =>
    let isFree :=
      match gPre.findObject? copyId with
      | some o =>
        let perms := gPre.playPermissionsFor p o
        perms.isEmpty || perms.any (·.withoutManaCost)
      | none => true
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
    let g :=
      match g.pendingReplacement with
      | some outer => g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.changes #[
      .postCastCleanup (some (.copyCeaseToExist copyId)),
      .pending .none
    ]
    let g := g.castAsPartOfResolution p copyId (callerCheckpoint := true)
      (withoutManaCost := isFree) (onlyExplicitPerm := true)
    if g.pending != .none then
      return g
    else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
      let g := g.runPostCastCleanup
      return if g.pending != .none then g else g.finishResolutionChoice
    else
      return g.finishResolutionChoice
  | .mayCastCopy copyId, .decline =>
    let g :=
      match g.findObject? copyId with
      | some o =>
        let objName := g.name o
        (g.ceaseToExist o.id (cause := some (.stateBased .copyOutsideStackOrBf))).logMsg
          s!"The copy of {objName} ceases to exist"
      | none => g
    return g.finishResolutionChoice
  | .mayCastCopy _, _ => throw "Cast the copy (accept), or decline"
  | .mayDiscardHandBalin sourceId, .accept =>
    let n := (g.discardableHandIds p).size
    let g := g.discardEntireHand p
    let follow : Instruction := .seq #[
      .player (.drawCards .you (.const (Int.ofNat n))),
      .ifCond (.playerPred .you (.hasDesignation .enduringStory))
        (.damage (.deal .this (.players .opponents) (.const (Int.ofNat n))))
        .noop]
    let g := if n == 0 then g else applyOrChainInstr g p follow sourceId
    return g.finishResolutionChoice
  | .mayDiscardHandBalin _, .decline =>
    return (g.logMsg s!"{(g.player p).name} does not discard their hand").finishResolutionChoice
  | .mayDiscardHandBalin _, _ => throw "Discard your hand (accept), or decline"
  | .mayDiscardHandDrawFixed n, .accept =>
    return (g.discardHandThenDraw p n).finishResolutionChoice
  | .mayDiscardHandDrawFixed _, .decline =>
    return (g.logMsg s!"{(g.player p).name} does not discard their hand").finishResolutionChoice
  | .mayDiscardHandDrawFixed _, _ => throw "Discard your hand (accept), or decline"
  | .sacrificeDamager ids rest controller chosen, .objects #[id] =>
    if !ids.contains id then throw "Choose a creature that dealt combat damage"
    let some o := g.findObject? id | throw "no such object"
    if !o.isOnBattlefield || !g.isCreature o || !g.controlledBy o p then
      throw s!"Can't sacrifice {g.name o}"
    let g := g.logMsg s!"{(g.player p).name} chooses {g.name o}"
    return (g.beginSacDamagers controller rest (chosen.push (p, id))).finishResolutionChoice
  | .sacrificeDamager ids rest controller chosen, .decline =>
    let live := ids.filter fun id =>
      (g.findObject? id).any fun o => o.isOnBattlefield && g.isCreature o && g.controlledBy o p
    if live.isEmpty then
      return (g.beginSacDamagers controller rest chosen).finishResolutionChoice
    else throw "Choose a creature that dealt combat damage"
  | .sacrificeDamager .., _ => throw "Choose a creature that dealt combat damage"
  | .mayCastInstantSorceryFromHand eligible, .objects #[id] =>
    if !eligible.contains id then throw "That card can't be cast this way"
    if g.cantCastSpellsThisTurn p then
      throw "You can't cast spells this turn (CR 101.2)"
    if g.splitSecondOnStack then
      throw "A spell with split second is on the stack (CR 702.61a)"
    if g.combatLocksNonManaAbilities then
      throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
    if g.opponentsCantCastOnActiveTurn p then
      throw "Opponents can't cast spells during that player's turn"
    let some o := g.findObject? id | throw "no such object"
    if !isDiscardableCard o || o.zone != .hand p || !g.isInstantOrSorcery o then
      throw s!"{g.name o} is no longer an instant or sorcery in your hand"
    let face := g.baseCard o
    if g.spellNameForbidden face.name then
      throw s!"Spells named {face.name} can't be cast"
    if let some err := g.castRestrictionError? p o.id face then
      throw err
    let tcs := g.evalLayer3 o
    if isModalSpellFace face &&
        !(effectiveSpellModes face).any (fun e =>
          let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
          g.spellModeIsChoosable p m (some o.id)) &&
        !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
      throw s!"{face.name} has no mode with a legal target"
    if !isModalSpellFace face && (face.requiresTarget || face.isAura) &&
        !g.castFaceHasLegalTarget p face tcs (some o.id) && !face.allowsZeroTargets then
      throw s!"{face.name} has no legal target"
    if let some err := g.mandatorySacrificeError? p o.id face then
      throw err
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      match g.pendingReplacement with
      | some outer =>
        let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.change (.pending .none)
    let g' := g.castAsPartOfResolution p id (callerCheckpoint := true)
    return if g'.pending == .none then g'.finishResolutionChoice else g'
  | .mayCastInstantSorceryFromHand _, .decline =>
    return (g.logMsg s!"{(g.player p).name} declines to cast a spell").finishResolutionChoice
  | .mayCastInstantSorceryFromHand _, _ => throw "Choose a spell to cast, or decline"
  | .mayCastUpToFromExile eligible left, .objects #[id] =>
    if left == 0 || !eligible.contains id then throw "That card can't be cast this way"
    if g.cantCastSpellsThisTurn p then
      throw "You can't cast spells this turn (CR 101.2)"
    if g.splitSecondOnStack then
      throw "A spell with split second is on the stack (CR 702.61a)"
    if g.combatLocksNonManaAbilities then
      throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
    if g.opponentsCantCastOnActiveTurn p then
      throw "Opponents can't cast spells during that player's turn"
    let some o := g.findObject? id | throw "no such object"
    if o.zone != .exile || !isCastableObject o || g.isLand o then
      throw s!"{g.name o} can't be cast this way"
    let face := g.baseCard o
    if g.spellNameForbidden face.name then
      throw s!"Spells named {face.name} can't be cast"
    if let some err := g.castRestrictionError? p o.id face then
      throw err
    let tcs := g.evalLayer3 o
    if isModalSpellFace face &&
        !(effectiveSpellModes face).any (fun e =>
          let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
          g.spellModeIsChoosable p m (some o.id)) &&
        !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
      throw s!"{face.name} has no mode with a legal target"
    if !isModalSpellFace face && (face.requiresTarget || face.isAura) &&
        !g.castFaceHasLegalTarget p face tcs (some o.id) && !face.allowsZeroTargets then
      throw s!"{face.name} has no legal target"
    if let some err := g.mandatorySacrificeError? p o.id face then
      throw err
    let rest := eligible.filter (· != id)
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      match g.pendingReplacement with
      | some outer =>
        let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.changes #[
      .pending .none,
      .pendingMayCastFromExile (if left > 1 && !rest.isEmpty then some (p, rest, left - 1) else none)
    ]
    let g := g.castAsPartOfResolution p id (callerCheckpoint := true)
    let g :=
      if g.pending == .none && g.proposedSpell.isNone &&
          (g.followMovedToZone? id (· == .stack)).isNone then
        g.change (.pendingMayCastFromExile none)
      else g
    return if g.pending == .none then g.finishResolutionChoice else g
  | .mayCastUpToFromExile _ _, .decline =>
    return ((g.change (.pendingMayCastFromExile none))
      |>.logMsg s!"{(g.player p).name} declines to cast a spell").finishResolutionChoice
  | .mayCastUpToFromExile .., _ => throw "Choose a spell to cast, or decline"
  | .mayCastSuspended cardId, .accept
  | .mayCastSuspended cardId, .objects #[_] =>
    let pickedOk :=
      match answer with
      | .accept => true
      | .objects #[id] => id == cardId
      | _ => false
    if !pickedOk then throw "That card can't be cast this way"
    if g.cantCastSpellsThisTurn p then
      throw "You can't cast spells this turn (CR 101.2)"
    if g.splitSecondOnStack then
      throw "A spell with split second is on the stack (CR 702.61a)"
    if g.combatLocksNonManaAbilities then
      throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
    if g.opponentsCantCastOnActiveTurn p then
      throw "Opponents can't cast spells during that player's turn"
    let some o := g.findObject? cardId | throw "no such object"
    if o.zone != .exile || !isCastableObject o || g.isLand o then
      throw s!"{g.name o} can't be cast this way"
    let face := g.baseCard o
    if g.spellNameForbidden face.name then
      throw s!"Spells named {face.name} can't be cast"
    if let some err := g.castRestrictionError? p o.id face then
      throw err
    let tcs := g.evalLayer3 o
    if isModalSpellFace face &&
        !(effectiveSpellModes face).any (fun e =>
          let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
          g.spellModeIsChoosable p m (some o.id)) &&
        !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
      throw s!"{face.name} has no mode with a legal target"
    if !isModalSpellFace face && (face.requiresTarget || face.isAura) &&
        !g.castFaceHasLegalTarget p face tcs (some o.id) && !face.allowsZeroTargets then
      throw s!"{face.name} has no legal target"
    if let some err := g.mandatorySacrificeError? p o.id face then
      throw err
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      match g.pendingReplacement with
      | some outer =>
        let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.change (.pending .none)
    let g := g.castAsPartOfResolution p cardId (callerCheckpoint := true)
      (grantHasteWhileControlled := true)
    return if g.pending == .none then g.finishResolutionChoice else g
  | .mayCastSuspended _, .decline =>
    return (g.logMsg s!"{(g.player p).name} declines to cast the suspended card").finishResolutionChoice
  | .mayCastSuspended .., _ => throw "Accept, choose the suspended card to cast, or decline"
  | .hydeMode sourceId, .mode 0 =>
    return (g.applyHydeMode p sourceId 0 #[]).finishResolutionChoice
  | .hydeMode sourceId, .mode 1 =>
    let ids :=
      ((g.creaturesControlledBy p).filter (·.status.hasCounters)).map (·.id)
    if ids.isEmpty then
      return (g.applyHydeMode p sourceId 1 #[]).finishResolutionChoice
    else if ids.size == 1 then
      return (g.applyHydeMode p sourceId 1 #[Target.permanent ids[0]!]).finishResolutionChoice
    else
      return g.change (.pending (.resolutionChoice p (.hydeRemoveCounter ids)))
  | .hydeMode _, _ => throw "Choose mode 0 or 1"
  | .hydeRemoveCounter ids, .objects #[id] =>
    if !ids.contains id then throw "Choose a creature with a counter"
    match g.currentInterpWait? with
    | some st =>
      match g.findObject? id with
      | some o =>
        if o.isOnBattlefield && g.isCreature o && g.controlledBy o p && o.status.hasCounters then
          let kind? : Option CounterKind :=
            if o.status.plusOnePlusOne > 0 then some .plusOnePlusOne
            else if o.status.indestructibleCounters > 0 then some .indestructible
            else o.status.toCounterBag[0]?.map (·.1)
          match kind? with
          | some kind =>
            let nm := g.name o
            let cause := EventCause.oneShotEffect (some st.ctx.oneShotEffectId) st.ctx.sourceId (some p)
            let g := (g.recordRemoveCounters o.id kind 1 (byPlayer := some p) (cause := some cause))
              |>.logMsg s!"A counter is removed from {nm}"
            return g.finishResolutionChoice
          | none => return g.finishResolutionChoice
        else return g.finishResolutionChoice
      | none => return g.finishResolutionChoice
    | none =>
      return (g.applyHydeMode p none 1 #[Target.permanent id]).finishResolutionChoice
  | .hydeRemoveCounter ids, .decline =>
    let live := ids.filter fun id =>
      (g.findObject? id).any fun o =>
        o.isOnBattlefield && g.isCreature o && g.controlledBy o p && o.status.hasCounters
    if live.isEmpty then return g.finishResolutionChoice
    else throw "Choose a creature with a counter"
  | .hydeRemoveCounter _, _ => throw "Choose a creature with a counter"
  | .widowMayCounter sourceId exiled, .accept =>
    match sourceId.bind g.findObject? with
    | some o =>
      if o.isOnBattlefield then
        return (g.addPlusOnePlusOneTo o 1).finishResolutionChoice
      else
        return (g.grantWidowCast p exiled).finishResolutionChoice
    | none =>
      return (g.grantWidowCast p exiled).finishResolutionChoice
  | .widowMayCounter _ exiled, .decline =>
    return (g.grantWidowCast p exiled).finishResolutionChoice
  | .widowMayCounter .., _ =>
    throw "Put a +1/+1 counter on Black Widow (accept), or decline"
  | .ultronMayPay artifactId, .accept =>
    let cost := ManaCost.ofGeneric 2
    if !(g.player p).manaPool.canPay cost then
      throw s!"{(g.player p).name} cannot pay {2}; add mana first, or decline"
    let g ← g.payCost p cost (forObject := resolvingForObj)
    let copiableRes : Except String CardDef :=
      match g.findObject? artifactId with
      | some src =>
        if src.isOnBattlefield then
          if src.printed.isToken || !g.isArtifact src then
            .error "That permanent isn't a nontoken artifact"
          else
            .ok (g.copiableValues src)
        else
          match g.lastKnownBefore? artifactId with
          | some eo =>
            if eo.token || !eo.artifact then .error "That permanent isn't a nontoken artifact"
            else .ok (eo.copiable.getD eo.toCardDef)
          | none => .error "Ultron has nothing to copy"
      | none =>
        match g.lastKnownBefore? artifactId with
        | some eo =>
          if eo.token || !eo.artifact then .error "That permanent isn't a nontoken artifact"
          else .ok (eo.copiable.getD eo.toCardDef)
        | none => .error "Ultron has nothing to copy"
    let g :=
      match copiableRes with
      | .error msg => g.logMsg msg
      | .ok copiable =>
        let pushedFrame := g.continuations.isEmpty
        let g := if pushedFrame then g.change (.pushContinuationFrame {}) else g
        let g := g.change (.recentTokenIds #[])
        let (g, _) := g.createToken p copiable (recordRecent := true)
        if let .chooseReplacement .. := g.pending then
          g.chainPendingReplacement .finishArtifactCopyToken
        else
          let g := g.finishArtifactCopyTokens
          if pushedFrame && g.pending == Pending.none && g.pendingReplacement.isNone then
            g.change .popContinuationFrame
          else g
    return g.finishResolutionChoice
  | .ultronMayPay _, .decline =>
    return (g.logMsg s!"{(g.player p).name} doesn't pay {2}").finishResolutionChoice
  | .ultronMayPay _, _ => throw "Pay {2} (accept), or decline"
  | .visionMode sourceId available, .mode m =>
    if !available.contains m then throw "That mode was already chosen this turn"
    return (g.applyVisionMode p sourceId m).finishResolutionChoice
  | .visionMode _ available, .decline =>
    if available.isEmpty then return g.finishResolutionChoice
    else throw "Choose a mode that hasn't been chosen this turn"
  | .visionMode .., _ => throw "Choose a mode that hasn't been chosen this turn"
  | .moonstoneMayExile cardId, .accept =>
    match g.findObject? cardId with
    | some o =>
      if !isDiscardableCard o || o.zone != .graveyard p then throw s!"{g.name o} is no longer in your graveyard"
      let oldId := o.id
      let (g, cause) := g.allocDelayedCause (some p)
      let (g, _) := g.move oldId .exile none (cause := some cause)
      let g :=
        if let .chooseReplacement .. := g.pending then
          g.chainPendingReplacement
            (.finishPostStep (.grantPlayUntilEndOfNextTurn p oldId (some cause)))
        else
          match g.followMovedToZone? oldId (· == Zone.exile) with
          | some moved =>
            (g.createEffect (.playPermission moved.id { player := p } (turnEnds := 2))
              (cause := some cause))
              |>.logMsg s!"{g.name moved} is exiled. {(g.player p).name} may play it until the end of their next turn"
          | none => g
      return g.finishResolutionChoice
    | none => return g.finishResolutionChoice
  | .moonstoneMayExile _, .decline =>
    return (g.logMsg s!"{(g.player p).name} doesn't exile the discarded card").finishResolutionChoice
  | .moonstoneMayExile _, _ => throw "Exile the discarded card (accept), or decline"
  | .tricksterLibrary caster id connive sourceId, .accept
  | .tricksterLibrary caster id connive sourceId, .decline =>
    let onBottom :=
      match answer with
      | .decline => true
      | _ => false
    let g :=
      match g.findObject? id with
      | some o =>
        if o.isOnBattlefield && g.isCreature o then
          g.applyOwnerPutsLibraryThenConnive caster #[Target.permanent id]
            (putOnBottom := onBottom) (sourceId := sourceId)
        else g.logMsg "The target is no longer legal"
      | none => g.logMsg "The target is no longer legal"
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement
          (.finishPostStep (.conniveTricksterTarget caster connive sourceId))
      else
        g.conniveTricksterTarget caster connive (sourceId := sourceId)
    return g.finishResolutionChoice
  | .tricksterLibrary .., _ =>
    throw "Put the creature second from the top (choose top), or on the bottom (choose bottom)"
  | .mayDrawThenEachOpponentDraws n, .accept =>
    let before := g.loggedDraws p
    let g := g.draw p n
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.checkDrawThenOpponentsDraw p before))
      else
        g.runPostStep (.checkDrawThenOpponentsDraw p before)
    return g.finishResolutionChoice
  | .mayDrawThenEachOpponentDraws _, .decline =>
    return (g.logMsg s!"{(g.player p).name} doesn't draw").finishResolutionChoice
  | .mayDrawThenEachOpponentDraws _, _ => throw "Draw (accept), or decline"
  | .mayPutHeroFromHandOrDraw ids, .objects #[id] =>
    if !ids.contains id then throw "That card can't be put onto the battlefield"
    let some o := g.findObject? id | throw "no such object"
    if !isDiscardableCard o || o.zone != .hand p || !g.isCreature o || !g.hasSubtype o .hero then
      throw s!"{g.name o} is not a Hero creature card in your hand"
    let (g, _) := g.putOntoBattlefield id p
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement (.finishPostStep (.enteredBattlefieldSilent id))
      else
        g.runPostStep (.enteredBattlefieldSilent id)
    return g.finishResolutionChoice
  | .mayPutHeroFromHandOrDraw _, .decline =>
    return (g.draw p 1).finishResolutionChoice
  | .mayPutHeroFromHandOrDraw _, _ => throw "Put a Hero onto the battlefield, or decline to draw"
  | .oddOrEvenDestroy sourceId, .mode m =>
    if m > 1 then throw "Choose 0 for even or 1 for odd"
    match bindInterpChoiceOverride? g { chosenParity? := some (m == 1), succeeded := true } with
    | some g' =>
      let g' := g'.logMsg s!"{(g'.player p).name} chooses {if m == 0 then "even" else "odd"}"
      return g'.finishResolutionChoice
    | none =>
      return (g.destroyCreaturesByManaParity sourceId (m == 0)).finishResolutionChoice
  | .oddOrEvenDestroy _, _ => throw "Choose even (0) or odd (1)"
  | .visionQuestZones lib gy x, .accept =>
    if lib.isEmpty && gy.isEmpty && (g.player p).library.isEmpty then
      return (g.finishVisionQuest p none x true).finishResolutionChoice
    else
      return g.change (.pending (.resolutionChoice p (.visionQuestPick (lib ++ gy) x true)))
  | .visionQuestZones _ gy x, .decline =>
    if gy.isEmpty then
      return (g.logMsg s!"{(g.player p).name} finds no artifact creature card").finishResolutionChoice
    else
      return g.change (.pending (.resolutionChoice p (.visionQuestPick gy x false)))
  | .visionQuestZones .., _ => throw "Search your library as well (accept), or only your graveyard (decline)"
  | .visionQuestPick ids x shuffle, .objects #[id] =>
    if !ids.contains id then throw "That card can't be found"
    return (g.finishVisionQuest p (some id) x shuffle).finishResolutionChoice
  | .visionQuestPick _ x shuffle, .decline =>
    return (g.finishVisionQuest p none x shuffle).finishResolutionChoice
  | .visionQuestPick .., _ => throw "Choose an artifact creature, or decline to find nothing"
  | .kingpinMayPay2Life, .accept =>
    let g ← g.payLifeCost p 2 (forObject := resolvingForObj)
    return ((g.createEffect (.assignCombatDamageEqualToughnessUntilEot p))
      |>.logMsg "Creatures you control assign combat damage equal to their toughness").finishResolutionChoice
  | .kingpinMayPay2Life, .decline =>
    return (g.logMsg "The Kingpin's cost wasn't paid").finishResolutionChoice
  | .kingpinMayPay2Life, _ => throw "Pay 2 life (accept), or decline"
  | .daredevilMayExile sourceId, .accept =>
    return (g.applyDaredevilExile p sourceId).finishResolutionChoice
  | .daredevilMayExile _, .decline =>
    return (g.logMsg s!"{(g.player p).name} doesn't exile the top card").finishResolutionChoice
  | .daredevilMayExile _, _ => throw "Exile the top card (accept), or decline"
  | .exploreMayGraveyard cardId, .accept =>
    let pl := g.player p
    if pl.library.back? == some cardId then
      let card? := g.findObject? cardId
      let cName := card?.map g.name |>.getD "the revealed card"
      let destOwner := card?.map (·.owner) |>.getD p
      let destDesc :=
        if destOwner == p then "their graveyard"
        else s!"{(g.player destOwner).name}'s graveyard"
      let msg := s!"{pl.name} puts {cName} into {destDesc}"
      let (g, _) := g.move cardId (.graveyard destOwner) none
      if let .chooseReplacement .. := g.pending then
        return (g.chainPendingReplacement
          (.finishPostStep (.logDiscardIfInGraveyard cardId destOwner msg))).finishResolutionChoice
      else
        let g :=
          if (g.followMovedToZone? cardId (· == .graveyard destOwner)).isSome then
            g.logMsg msg
          else g
        return g.finishResolutionChoice
    else
      return g.finishResolutionChoice
  | .exploreMayGraveyard cardId, .decline =>
    let cName := (g.findObject? cardId).map g.name |>.getD "the revealed card"
    return (g.logMsg s!"{(g.player p).name} leaves {cName} on top of their library").finishResolutionChoice
  | .exploreMayGraveyard _, _ => throw "Put the revealed card into your graveyard (accept), or decline"
  | .mayChangeSpellTarget spellId index staged, .objects #[id] =>
    let tgt : Target :=
      match g.findObject? id with
      | some o => if o.isOnBattlefield then Target.permanent id else Target.card id
      | none => Target.permanent id
    let (g, nextStaged) := g.stageSpellTargetAt spellId index tgt staged
    return (g.offerSpellRetarget p spellId (index + 1) nextStaged).finishResolutionChoice
  | .mayChangeSpellTarget spellId index staged, .mode pIdx =>
    if pIdx >= g.players.size then throw "Illegal target (CR 601.2c)"
    let (g, nextStaged) := g.stageSpellTargetAt spellId index (Target.player ⟨pIdx⟩) staged
    return (g.offerSpellRetarget p spellId (index + 1) nextStaged).finishResolutionChoice
  | .mayChangeSpellTarget spellId index staged, .decline =>
    return (g.offerSpellRetarget p spellId (index + 1) staged).finishResolutionChoice
  | .mayChangeSpellTarget .., _ => throw "Choose a new target, or decline to keep it"
  | .sheHulkMayDamage amount target sourceId, .accept =>
    let startIdx := g.events.size
    let g :=
      g.withLegalSpecTarget p .anyTarget #[target]
        (fun g tgt => g.dealDamageToTarget tgt amount (source := sourceId.bind g.damageSourceById?))
        sourceId none
    if g.sbaPaused then
      return (g.chainPendingReplacement
        (.finishPostStep (.sheHulkAfterDamage p startIdx sourceId))).finishResolutionChoice
    else
      let g :=
        if g.damageDealtSince startIdx > 0 then
          let g := g.record (GameEvent.sheHulkDealtDamage g.turnNumber p)
          let g := match sourceId with
            | some sid => g.record (GameEvent.optionalOnceActed g.turnNumber p sid)
            | none => g
          g.logMsg "The Sensational She-Hulk deals damage (only once each turn)"
        else g
      return g.finishResolutionChoice
  | .sheHulkMayDamage .., .decline =>
    return (g.logMsg s!"{(g.player p).name} declines to have The Sensational She-Hulk deal damage").finishResolutionChoice
  | .sheHulkMayDamage .., _ => throw "Have She-Hulk deal damage (accept), or decline"
  | .palantirMayDraw controller _, .accept =>
    return (g.draw controller 1).finishResolutionChoice
  | .palantirMayDraw controller sourceId, .decline =>
    let n := ((g.damageSourceById? sourceId).map (·.status.influence)).getD 0
    let lib := (g.player controller).library
    let count := min n lib.size
    let tops := (lib.extract (lib.size - count) lib.size).reverse
    let (g, cause?) : Game × Option EventCause :=
      if n == 0 || lib.isEmpty then (g, none)
      else
        match g.currentResolvingContext? with
        | some (src, ctrl) =>
          let (g, c) := g.allocDelayedCause (ctrl.orElse (fun _ => some controller)) (src.orElse (fun _ => some sourceId))
          (g, some c)
        | none => (g, none)
    let g := g.mill controller n (cause := cause?)
    let g :=
      if let .chooseReplacement .. := g.pending then
        g.chainPendingReplacement
          (.finishPostStep (.loseLifeForMilledManaValue p tops cause?))
      else
        g.runPostStep (.loseLifeForMilledManaValue p tops cause?)
    return g.finishResolutionChoice
  | .palantirMayDraw .., _ => throw "Have that player draw (accept), or decline"
  | .mayCastCards eligible withoutPaying exileInstead maxMv?, .objects #[id] =>
    if !eligible.contains id then throw "That card can't be cast this way"
    if g.cantCastSpellsThisTurn p then
      throw "You can't cast spells this turn (CR 101.2)"
    if g.splitSecondOnStack then
      throw "A spell with split second is on the stack (CR 702.61a)"
    if g.combatLocksNonManaAbilities then
      throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
    if g.opponentsCantCastOnActiveTurn p then
      throw "Opponents can't cast spells during that player's turn"
    let some o := g.findObject? id | throw "no such object"
    let rawFace := g.baseCard o
    let kwFace := { rawFace with keywords := g.currentKeywords o }
    let perms := g.playPermissionsFor p o
    let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
    let hasNonPayLifePerm :=
      perms.any (fun pm => !pm.payLifeEqualManaValue) ||
        (o.zone == .exile && g.mayCastExiledBySource p o)
    let rawPerm :=
      if withoutPaying then none
      else g.paidResolutionOrigPerm? p o (face? := some rawFace)
    let payLifeOnlyUnpayable :=
      !withoutPaying && o.isCopy && rawPerm.isNone && hasPayLifePerm && !hasNonPayLifePerm &&
        !g.canPayLife p (g.objectManaValue o)
    if payLifeOnlyUnpayable then
      throw s!"{(g.player p).name} can't pay {g.objectManaValue o} life to cast {rawFace.name} (CR 119.4)"
    let forcedPerm :=
      withoutPaying ||
        (o.isCopy && hasPayLifePerm && !hasNonPayLifePerm) ||
        rawPerm.any (fun pm =>
          pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
    let canMorph :=
      !forcedPerm && kwFace.morph.isSome && kwFace.kicker.isNone &&
        o.zone != .graveyard o.owner &&
        !g.spellNameForbidden ""
    if !isCastableObject o || (g.isLand o && !canMorph) then
      throw s!"{g.name o} can't be cast this way"
    if !canMorph then
      if let some mx := maxMv? then
        if g.actualCastManaValue o rawFace > mx then
          throw s!"{rawFace.name}'s mana value exceeds {mx} (CR 701.57a)"
      if g.spellNameForbidden rawFace.name then
        throw s!"Spells named {rawFace.name} can't be cast"
      if let some err := g.castRestrictionError? p o.id rawFace then
        throw err
      let tcs := g.evalLayer3 o
      if isModalSpellFace rawFace &&
          !(effectiveSpellModes rawFace).any (fun e =>
            let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
            g.spellModeIsChoosable p m (some o.id)) &&
          !isReturnUpToTwoGyModal rawFace && !rawFace.allowsZeroTargets then
        throw s!"{rawFace.name} has no mode with a legal target"
      if !isModalSpellFace rawFace && (rawFace.requiresTarget || rawFace.isAura) &&
          !g.castFaceHasLegalTarget p rawFace tcs (some o.id) && !rawFace.allowsZeroTargets then
        throw s!"{rawFace.name} has no legal target"
      if let some err := g.mandatorySacrificeError? p o.id rawFace then
        throw err
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      match g.pendingReplacement with
      | some outer =>
        let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.change (.pending .none)
    let g' := g.castAsPartOfResolution p id (withoutManaCost := withoutPaying)
      (exileInstantSorceryInstead := exileInstead) (callerCheckpoint := true)
      (maxManaValue? := maxMv?)
    return if g'.pending == .none then g'.finishResolutionChoice else g'
  | .mayCastCards _ _ _ _, .decline =>
    return (g.logMsg s!"{(g.player p).name} declines to cast a spell").finishResolutionChoice
  | .mayCastCards _ _ _ _, _ => throw "Choose a spell to cast, or decline"
  | .mayCastFromGraveyard eligible, .objects #[id] =>
    if !eligible.contains id then throw "That card can't be cast this way"
    if g.cantCastSpellsThisTurn p then
      throw "You can't cast spells this turn (CR 101.2)"
    if g.splitSecondOnStack then
      throw "A spell with split second is on the stack (CR 702.61a)"
    if g.combatLocksNonManaAbilities then
      throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
    if g.opponentsCantCastOnActiveTurn p then
      throw "Opponents can't cast spells during that player's turn"
    let some o := g.findObject? id | throw "no such object"
    if !isDiscardableCard o || o.zone != .graveyard o.owner then throw s!"{g.name o} is no longer in the graveyard"
    if !(g.isArtifact o || g.isInstantOrSorcery o) then
      throw s!"{g.name o} is not an artifact, instant, or sorcery"
    if g.isLand o then throw s!"{g.name o} can't be cast this way"
    let face := g.baseCard o
    if g.spellNameForbidden face.name then
      throw s!"Spells named {face.name} can't be cast"
    if let some err := g.castRestrictionError? p o.id face then
      throw err
    let tcs := g.evalLayer3 o
    if isModalSpellFace face &&
        !(effectiveSpellModes face).any (fun e =>
          let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
          g.spellModeIsChoosable p m (some o.id)) &&
        !isReturnUpToTwoGyModal face && !face.allowsZeroTargets then
      throw s!"{face.name} has no mode with a legal target"
    if !isModalSpellFace face && (face.requiresTarget || face.isAura) &&
        !g.castFaceHasLegalTarget p face tcs (some o.id) && !face.allowsZeroTargets then
      throw s!"{face.name} has no legal target"
    if let some err := g.mandatorySacrificeError? p o.id face then
      throw err
    let rawPerm := g.paidResolutionOrigPerm? p o (face? := some face)
    if rawPerm.any (·.payLifeEqualManaValue) &&
        !g.canPayLife p (g.objectManaValue o) then
      throw s!"{(g.player p).name} can't pay {g.objectManaValue o} life to cast {face.name} (CR 119.4)"
    let g := gPre.change .saveProposalCheckpoint
    let g :=
      match g.pendingReplacement with
      | some outer =>
        let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
        g.changes #[.pushOuterPendingReplacement outer, .pendingReplacement none]
      | none => g
    let g := g.change (.pending .none)
    let g' := g.castAsPartOfResolution p id (withoutManaCost := false)
      (exileInstantSorceryInstead := true) (callerCheckpoint := true)
    return if g'.pending == .none then g'.finishResolutionChoice else g'
  | .mayCastFromGraveyard _, .decline =>
    return (g.logMsg s!"{(g.player p).name} declines to cast a spell").finishResolutionChoice
  | .mayCastFromGraveyard _, _ => throw "Choose a card to cast, or decline"
  | .maySearchLibrary eligible count dest after kind, .accept =>
    if eligible.isEmpty && (g.player p).library.isEmpty then
      return (g.finishLibrarySearch p #[] dest after kind (noneEligible := true)).finishResolutionChoice
    else
      return (g.change (.pending (.resolutionChoice p (.searchLibrary eligible count dest after kind)))).logMsg
        s!"{(g.player p).name} searches for {kind}"
  | .maySearchLibrary eligible count dest after kind, .decline =>
    if dest == .battlefieldFromHandOrLibrary then
      let handEligible := eligible.filter (fun id => (g.findObject? id).any (·.zone == .hand p))
      if handEligible.isEmpty then
        return (g.logMsg s!"{(g.player p).name} doesn't search their library").finishResolutionChoice
      else
        return (g.change (.pending (.resolutionChoice p
            (.searchLibrary handEligible count .battlefieldFromHandOnly after kind)))).logMsg
          s!"{(g.player p).name} searches their hand for {kind}"
    else
      return (g.logMsg s!"{(g.player p).name} doesn't search their library").finishResolutionChoice
  | .maySearchLibrary .., _ => throw "Search (accept), or decline"
  | .searchLibrary eligible count dest after kind, .objects ids =>
    if ids.size > count then throw s!"Choose at most {count} card(s)"
    if ids.toList.eraseDups.length != ids.size then throw "Choose each card only once"
    if !ids.all (eligible.contains ·) then throw "That card can't be found"
    if dest == .handDistinctNames then
      let names := ids.filterMap (fun id => (g.findObject? id).map g.name)
      if names.toList.eraseDups.length != names.size then
        throw "Choose cards with different names"
    return (g.finishLibrarySearch p ids dest after kind (noneEligible := eligible.isEmpty)).finishResolutionChoice
  | .searchLibrary eligible _ dest after kind, .decline =>
    return (g.finishLibrarySearch p #[] dest after kind (noneEligible := eligible.isEmpty)).finishResolutionChoice
  | .searchLibrary .., _ => throw "Choose cards from the search, or decline to find nothing"
  | .riddlesSplit looked, .objects ids =>
    if ids.toList.eraseDups.length != ids.size then throw "Choose each card only once"
    if !ids.all (looked.contains ·) then throw "That card isn't among the cards you looked at"
    let faceDown := looked.filter (!ids.contains ·)
    return (g.continueRiddlesSplit p ids faceDown).finishResolutionChoice
  | .riddlesSplit looked, .decline =>
    return (g.continueRiddlesSplit p #[] looked).finishResolutionChoice
  | .riddlesSplit _, _ => throw "Choose the face-up pile, or decline for all face-down"
  | .riddlesChoosePile controller faceUp faceDown, .accept =>
    return (g.applyRiddlesPiles controller faceUp faceDown false (alreadyRevealed := true)).finishResolutionChoice
  | .riddlesChoosePile controller faceUp faceDown, .decline =>
    return (g.applyRiddlesPiles controller faceUp faceDown true (alreadyRevealed := true)).finishResolutionChoice
  | .riddlesChoosePile .., _ => throw "Choose the face-up pile (accept) or the face-down pile (decline)"
  | .palisadeCreatureType types, .mode idx =>
    let some sub := types[idx]? | throw "No such creature type"
    let g := g.logMsg s!"{(g.player p).name} chooses {sub}"
    return (g.returnCreaturesNotOfType sub).finishResolutionChoice
  | .palisadeCreatureType types, .name t =>
    let some sub := CardSubtype.ofOracle? t | throw "Choose an existing creature type"
    if !types.contains sub then throw "Choose an existing creature type"
    let g := g.logMsg s!"{(g.player p).name} chooses {sub}"
    return (g.returnCreaturesNotOfType sub).finishResolutionChoice
  | .palisadeCreatureType types, .decline =>
    if types.isEmpty then return g.finishResolutionChoice
    else throw "Choose a creature type"
  | .palisadeCreatureType _, _ => throw "Choose a creature type"
  | .worldsPutCreatures eligible, .objects ids =>
    if ids.toList.eraseDups.length != ids.size then throw "Choose each card only once"
    if !ids.all (eligible.contains ·) then throw "That card isn't a creature card in your hand"
    let g := g.change (.bindStepOutcome interpChoiceVar
      { objects := ids, movedCount := ids.size, succeeded := !ids.isEmpty })
    return g.finishResolutionChoice
  | .worldsPutCreatures _, .decline =>
    let g := g.change (.bindStepOutcome interpChoiceVar {})
    return g.finishResolutionChoice
  | .worldsPutCreatures _, _ => throw "Choose creature cards from your hand, or decline"
  | .revealPutCreatures looked creatures anyNumber, .objects ids =>
    if ids.toList.eraseDups.length != ids.size then throw "Choose each card only once"
    if !ids.all (creatures.contains ·) then throw "That card isn't a revealed creature card"
    if !anyNumber && ids.size > 1 then throw "Choose at most one creature card"
    return (g.finishRevealPutCreatures p looked ids).finishResolutionChoice
  | .revealPutCreatures looked _ _, .decline =>
    return (g.finishRevealPutCreatures p looked #[]).finishResolutionChoice
  | .revealPutCreatures .., _ => throw "Choose creature cards to put onto the battlefield, or decline"
  | .chooseCards ids max purpose, .objects chosen =>
    if chosen.size > max then throw s!"Choose at most {max} card(s)"
    if chosen.toList.eraseDups.length != chosen.size then throw "Choose each card only once"
    if !chosen.all (ids.contains ·) then throw "That card can't be chosen"
    match purpose with
    | .toHand true =>
      if max > 0 && !ids.isEmpty && chosen.size != 1 then throw "Choose one card"
    | .amassArmy .. =>
      if max > 0 && chosen.size != 1 then throw "Choose one Army"
    | .putCounters _ _ minCount =>
      let req := min minCount ids.size
      if chosen.size < req then throw s!"Choose at least {req} permanent(s)"
    | _ => pure ()
    let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
    let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
    return (g.finishChooseCards p chosen purpose (cause := cause)).finishResolutionChoice
  | .chooseCards ids max purpose, .decline =>
    match purpose with
    | .toHand true =>
      if max > 0 && !ids.isEmpty then throw "Choose one card"
    | .amassArmy .. =>
      let liveArmies := ids.filter fun id => (g.findObject? id).isSome
      if max > 0 && !liveArmies.isEmpty then throw "Choose an Army"
    | .putCounters _ _ minCount =>
      let live := ids.filter fun id => (g.findObject? id).any (·.isOnBattlefield)
      if minCount > 0 && !live.isEmpty then throw s!"Choose {min minCount live.size} permanent(s)"
    | _ => pure ()
    let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
    let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
    return (g.finishChooseCards p #[] purpose (cause := cause)).finishResolutionChoice
  | .chooseCards .., _ => throw "Choose cards, or decline"
  | .blackGatePlayer creature players, .mode idx =>
    let some pid := players[idx]? | throw "No such player"
    return (g.applyBlackGateUnblockable creature pid).finishResolutionChoice
  | .blackGatePlayer _ players, .decline =>
    if players.isEmpty then return g.finishResolutionChoice
    else throw "Choose a player with the most life"
  | .blackGatePlayer .., _ => throw "Choose a player with the most life"
  | .newTargetsForCopies copies, ans =>
    retargetCopyAtSlot g p copies 0 #[] ans
  | .newTargetsForCopySlot copies slotIdx staged, ans =>
    retargetCopyAtSlot g p copies slotIdx staged ans
  | .chooseEnteringAttackTarget remaining chosen cause, .decline =>
    let some item := remaining[0]?
      | return (g.commitEnteringAttackItems chosen cause).finishResolutionChoice
    if !item.options.isEmpty then
      throw "Choose a player, planeswalker, or battle to attack (CR 508.4)"
    let (restAfter, chosen') :=
      advanceFixedEnteringAttackItems (remaining.extract 1 remaining.size) (chosen.push (item, none))
    match restAfter[0]? with
    | some nextItem =>
      let nextCtrl := nextItem.controller
      let nextNm := g.enteringAttackItemName nextItem
      return (g.change (.pending (.resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause)))).logMsg
        s!"{(g.player nextCtrl).name} chooses what {nextNm} enters attacking"
    | none =>
      let g := g.commitEnteringAttackItems chosen' cause
      return g.finishResolutionChoice
  | .chooseEnteringAttackTarget remaining chosen cause, ans =>
    let some item := remaining[0]?
      | return (g.commitEnteringAttackItems chosen cause).finishResolutionChoice
    let options := item.options
    let chosen? : Option AttackTarget :=
      match ans with
      | .mode idx => options[idx]?
      | .objects #[oid] =>
        options.find? fun
          | .planeswalker pid | .battle pid => pid == oid
          | .player _ => false
      | _ => none
    let some tgt := chosen?
      | throw "Choose a player, planeswalker, or battle to attack (CR 508.4)"
    let who :=
      match tgt with
      | .player pid => (g.player pid).name
      | .planeswalker oid | .battle oid =>
        ((g.findObject? oid).map g.name).getD "that permanent"
    let nm := g.enteringAttackItemName item
    let g := g.logMsg s!"{(g.player p).name} chooses {who} for {nm} to attack"
    let (restAfter, chosen') :=
      advanceFixedEnteringAttackItems (remaining.extract 1 remaining.size) (chosen.push (item, some tgt))
    match restAfter[0]? with
    | some nextItem =>
      let nextCtrl := nextItem.controller
      let nextNm := g.enteringAttackItemName nextItem
      return (g.change (.pending (.resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause)))).logMsg
        s!"{(g.player nextCtrl).name} chooses what {nextNm} enters attacking"
    | none =>
      let g := g.commitEnteringAttackItems chosen' cause
      return g.finishResolutionChoice
  | .chooseTokenCopyObject ids .., .decline =>
    if ids.isEmpty then return g.finishResolutionChoice
    else throw "Choose one of the tied objects to copy"
  | .chooseTokenCopyObject ids mods count tapped attacking attackingTarget extraCounters cause sourceId attackTargetOptions, ans =>
    let chosen? : Option ObjectId :=
      match ans with
      | .objects #[oid] => if ids.contains oid then some oid else none
      | .mode idx => ids[idx]?
      | _ => none
    let some oid := chosen?
      | throw "Choose one of the tied objects to copy"
    let g :=
      if attacking && attackingTarget.isNone then
        g.createAndMarkTokensAttacking p (.copyOf (.target 0) mods) count tapped true
          (sourceId := sourceId) (cause := cause)
          (copyEnv := { controller := p, targetSlots := #[#[.permanent oid]] })
          (extraCounters := extraCounters) (attackTargetOptions := attackTargetOptions)
      else
        match g.resolveCopyTokenForObject? oid mods with
        | none => g.logMsg "no token is created (CR 111.5 / 111.12)"
        | some printed =>
          let resolvedTarget := g.resolveEnteringAttackTarget? p attacking attackingTarget
          let isAttacking := resolvedTarget.isSome
          (g.createToken p printed (tapped := tapped) (attacking := isAttacking)
            (attackingTarget := resolvedTarget) (extraCounters := extraCounters)
            (recordRecent := true) (cause := cause) (count := count)).1
    return g.finishResolutionChoice
  | .replaceDrawRevealLandOrNonland _ _ _ _ replCause, .mode 0 =>
    return (g.applyReplaceDrawRevealUntil p true replCause).finishResolutionChoice
  | .replaceDrawRevealLandOrNonland _ _ _ _ replCause, .mode 1 =>
    return (g.applyReplaceDrawRevealUntil p false replCause).finishResolutionChoice
  | .replaceDrawRevealLandOrNonland true applied firstOfYourDrawStep origCause _, .decline =>
    return (g.drawOneWithReplacements p (applied := applied)
      (firstOfYourDrawStep? := some firstOfYourDrawStep) (cause := origCause)).finishResolutionChoice
  | .replaceDrawRevealLandOrNonland false .., .decline =>
    throw "Choose land (mode 0) or nonland (mode 1)"
  | .replaceDrawRevealLandOrNonland .., _ =>
    throw "Choose land (mode 0), nonland (mode 1), or decline"
  | .orderLibraryTop ids, .objects ordered =>
    if ordered.size != ids.size || ordered.toList.eraseDups.length != ordered.size ||
        !ordered.all (ids.contains ·) then
      throw "Put every card on top of your library in the order you choose (last listed on top)"
    return (g.putIdsOnTop p ordered).finishResolutionChoice
  | .orderLibraryTop ids, .decline =>
    return (g.putIdsOnTop p ids).finishResolutionChoice
  | .orderLibraryTop _, _ =>
    throw "Choose the order for the top of your library"
  | .chooseColorForStep, .mode idx =>
    let some col := Color.all[idx]? | throw "Choose white, blue, black, red, or green (0-4)"
    let g := g.logMsg s!"{(g.player p).name} chooses {col.englishName}"
    match bindInterpChoiceOverride? g { chosenColor? := some col, succeeded := true } with
    | some g' => return g'.finishResolutionChoice
    | none => return g.finishResolutionChoice
  | .chooseColorForStep, .name s =>
    let low := s.trimAscii.toString.toLower
    let some col := Color.all.find? (fun c => c.englishName.toLower == low) | throw "Choose a color"
    let g := g.logMsg s!"{(g.player p).name} chooses {col.englishName}"
    match bindInterpChoiceOverride? g { chosenColor? := some col, succeeded := true } with
    | some g' => return g'.finishResolutionChoice
    | none => return g.finishResolutionChoice
  | .chooseColorForStep, _ =>
    throw "Choose a color (mode 0-4 or color name)"
  | .reselectAttackTarget remaining optional cause, ans =>
    let legalReselectTargets (g : Game) (o : GameObject) : Array AttackTarget :=
      let attCtrl := (g.controllerOf o).getD o.owner
      let opps := g.livingOpponents attCtrl
      let players := opps.map (fun pl => AttackTarget.player pl.id)
      let perms := g.battlefield.filterMap fun perm =>
        if !opps.any (fun pl => g.controlledBy perm pl.id) then none
        else if g.isPlaneswalker perm then some (.planeswalker perm.id)
        else if g.hasType perm .battle then some (.battle perm.id)
        else none
      players ++ perms
    let nextChoice (g : Game) (rest : Array ObjectId) : Game :=
      let liveRest := rest.filter fun id =>
        (g.findObject? id).any (fun o => o.isOnBattlefield && o.status.attacking && !(legalReselectTargets g o).isEmpty)
      match liveRest[0]? with
      | some nextId =>
        let nm := ((g.findObject? nextId).map g.name).getD "the attacking creature"
        (g.change (.pending (.resolutionChoice p (.reselectAttackTarget liveRest optional cause)))).logMsg
          s!"{(g.player p).name} may reselect what {nm} is attacking"
      | none => g.finishResolutionChoice
    let some oid := remaining[0]? | return g.finishResolutionChoice
    let rest := remaining.extract 1 remaining.size
    match g.findObject? oid with
    | none => return nextChoice g rest
    | some o =>
      if !o.isOnBattlefield || !o.status.attacking then
        return nextChoice g rest
      let opts := legalReselectTargets g o
      match ans with
      | .decline =>
        if optional || opts.isEmpty then return nextChoice g rest
        else throw "Choose a player, planeswalker, or battle for the creature to attack"
      | _ =>
        let chosen? : Option AttackTarget :=
          match ans with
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
          | .player pid => (g.player pid).name
          | .planeswalker pid | .battle pid => ((g.findObject? pid).map g.name).getD "that permanent"
        let g := g.record (GameEvent.becameAttacking g.turnNumber (g.snapshot o) tgt (cause := effCause))
          |>.logMsg s!"{g.name o} is now attacking {who}"
        return nextChoice g rest
  | .mayBeginOnBattlefield ids, .accept =>
    let wasAwaiting := g.awaitingOpeningBegin
    let rest := ids.extract 1 ids.size
    match ids[0]? with
    | some id =>
      match g.findObject? id with
      | some o =>
        if o.zone != .hand o.owner then
          let g := g.continueOpeningBegin rest
          return if wasAwaiting then g else g.finishResolutionChoice
        else
          let (g, _) := g.move id .battlefield (some o.owner)
            (cause := some (.gameRule .staticAbility))
          if let .chooseReplacement .. := g.pending then
            let g := g.chainPendingReplacement (.finishBeginOnBattlefield id rest)
            return if wasAwaiting then g else g.chainPendingReplacement .finishResolutionChoice
          else
            let g := g.finishBeginOnBattlefield id rest
            return if wasAwaiting then g else g.finishResolutionChoice
      | none =>
        let g := g.continueOpeningBegin rest
        return if wasAwaiting then g else g.finishResolutionChoice
    | none =>
      let g := g.continueOpeningBegin rest
      return if wasAwaiting then g else g.finishResolutionChoice
  | .mayBeginOnBattlefield ids, .decline =>
    let wasAwaiting := g.awaitingOpeningBegin
    let g :=
      match ids[0]? with
      | some id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{(g.player o.owner).name} leaves {g.name o} in their hand"
        | none => g
      | none => g
    let g := g.continueOpeningBegin (ids.extract 1 ids.size)
    return if wasAwaiting then g else g.finishResolutionChoice
  | .mayBeginOnBattlefield _, _ =>
    throw "Begin the game with it on the battlefield (accept), or decline"


/-- A legal default answer to `choice` for `p`: the first card or mode,
accepting only Sphinx's Approach and declining other optional actions. -/
def defaultChoiceAction (g : Game) (p : PlayerId) (choice : ResolutionChoice) : Action :=
  match choice with
  | .discardFromRevealedHand victim permanentOnly =>
    let cands := g.revealedHandChoices victim permanentOnly
    if cands.isEmpty then .decline else .choosePermanents (cands.extract 0 1)
  | .mayWheel .. => .decline
  | .maySacrificePlaneswalker => .decline
  | .topOrBottomDamage .. => .decline
  | .sphinxsApproach _ => .accept
  | .extrapolateReveal =>
    let picks := (g.outsideCards p).foldl (fun (acc : Array GameObject) o =>
      if acc.size < 2 && !acc.any (fun a => g.name a == g.name o) then acc.push o else acc) #[]
    if picks.size < 2 then .decline else .choosePermanents (picks.map (·.id))
  | .extrapolatePick _ ids =>
    let live := ids.filter fun id => (g.findObject? id).isSome
    if live.isEmpty then .decline else .choosePermanents (live.extract 0 1)
  | .mayPutMilledPermanent ids _ =>
    let valid := ids.filter fun id => (g.findObject? id).any (fun o => isPublicZone o.zone)
    if valid.isEmpty then .decline else .choosePermanents (valid.extract 0 1)
  | .mayThen .. => .accept
  | .mayPayThen n .. =>
    if (g.player p).manaPool.canPay (ManaCost.ofGeneric n) then .accept else .decline
  | .mayDiscardThen .. => .decline
  | .discardThen .. =>
    let hand := g.discardableHandIds p
    if hand.isEmpty then .decline else .choosePermanents (hand.extract 0 1)
  | .discardThenStun n _ => .choosePermanents ((g.discardableHandIds p).extract 0 n)
  | .maySacrificeThen .. => .decline
  | .mayMovePlusOne _ => .decline
  | .exileFromRevealedHand victim _ =>
    let cands := g.revealedHandChoices victim false
    if cands.isEmpty then .decline else .choosePermanents (cands.extract 0 1)
  | .castCopiesFree .. => .decline
  | .allianceMode _ available =>
    match available[0]? with
    | some m => .chooseMode m
    | none => .decline
  | .gollumMode _ available =>
    match available[0]? with
    | some m => .chooseMode m
    | none => .decline
  | .triggerModes objId _ chosen =>
    match g.findObject? objId with
    | none => .chooseMode 0
    | some obj =>
      let modes := g.triggerModesOf obj
      match (List.range modes.size).find? (fun i =>
          !chosen.contains i && modes[i]?.any (g.triggerModeChoosable p obj)) with
      | some i => .chooseMode i
      | none => .decline
  | .upToTriggerModes objId _ chosen =>
    match g.findObject? objId with
    | none => .decline
    | some obj =>
      let modes := g.triggerModesOf obj
      match (List.range modes.size).find? (fun i =>
          !chosen.contains i && modes[i]?.any (g.triggerModeChoosable p obj)) with
      | some i => .chooseMode i
      | none => .decline
  | .stackTriggerUnusedMode _ _ available _ =>
    match available[0]? with
    | some m => .chooseMode m
    | none => .decline
  | .stackHydeMode _ => .chooseMode 0
  | .chooseKeyword _ options =>
    if options.isEmpty then .decline else .chooseMode 0
  | .sacrificeCreatureEach .. =>
    let cands := (g.creaturesControlledBy p).map (·.id)
    if cands.isEmpty then .decline else .choosePermanents (cands.extract 0 1)
  | .discardTwo .. =>
    let hand := g.discardableHandIds p
    if hand.size < 2 then .decline else .choosePermanents (hand.extract 0 2)
  | .mayMoveAllCounters .. => .accept
  | .crew _ vehicleId n =>
    let tapSrc := g.proposedSpell.any (·.tapSource)
    let sacSrc :=
      g.proposedSpell.any fun prop =>
        prop.sacrificeSource ||
          prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      g.proposedSpell.any fun prop =>
        prop.discardSource ||
          prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let allPicks :=
      costPicksWithSacrificeOther
        ((g.proposedSpell.bind (·.activation)).map costPicksOf |>.getD #[])
        (g.proposedSpell.any (·.needsSacrificeOther))
    let manaSrcs := g.manaSources p
    let exclSelf :=
      ((g.proposedSpell.bind (·.activation)).map (fun a => crewExcludesSelf a.cost)).getD true
    let filterExclSelf := exclSelf || tapSrc
    let cands := ((g.creaturesControlledBy p).filter (fun c =>
      (!filterExclSelf || c.id != vehicleId) && !c.status.tapped)).qsort
      (fun a b =>
        let aNonMana := !manaSrcs.any (·.1.id == a.id)
        let bNonMana := !manaSrcs.any (·.1.id == b.id)
        if aNonMana != bNonMana then aNonMana else g.power a > g.power b)
    match g.firstPayableCrewSelection? p vehicleId n allPicks
        (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
        (discardOrExileHandSource := discSrc) (orderedCands? := some cands)
        (excludeSelf := exclSelf) with
    | some picked => .choosePermanents picked
    | none => .decline
  | .costPicks sourceId picks _ =>
    let tapSrc := g.proposedSpell.any (·.tapSource)
    let sacSrc :=
      g.proposedSpell.any fun prop =>
        prop.sacrificeSource ||
          prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      g.proposedSpell.any fun prop =>
        prop.discardSource ||
          prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    if picks.isEmpty then .decline
    else
      let allPicks :=
        costPicksWithSacrificeOther picks (g.proposedSpell.any (·.needsSacrificeOther))
      match g.firstPayableCostPickSlice? p (some sourceId) allPicks
          (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc) with
      | some chosen => .choosePermanents chosen
      | none => .decline
  | .chooseCostCounterKinds sid? picks paid tid kinds remIds chosen nextInstr? =>
    let validIdx? := (List.range kinds.size).find? fun idx =>
      let k := kinds[idx]!
      let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
      (g.findObject? tid).any (fun o => o.status.counterCount k > usedK)
    match nextInstr? with
    | some _ =>
      match validIdx? with
      | some idx => .chooseMode idx
      | none => .decline
    | none =>
      if !g.proposalCostPromptStillPayable p (.resolutionChoice p
          (.chooseCostCounterKinds sid? picks paid tid kinds remIds chosen none)) then
        .decline
      else
        match validIdx? with
        | some idx => .chooseMode idx
        | none => .decline
  | .mayPayPickThen .. => .decline
  | .chooseCreatureType types =>
    if types.isEmpty then .decline else .chooseMode 0
  | .maySacrificeAnotherCreatureForPower _ => .decline
  | .maySacrificeAnotherForDrawTreasure _ => .decline
  | .maySacrificeThese _ _ => .decline
  | .mayPaySymbolsThen symbols .. =>
    if (g.player p).manaPool.canPay { symbols := symbols } then .accept else .decline
  | .attachAnyEquipment hostId eligible =>
    .choosePermanents (eligible.filter fun id =>
      match g.findObject? id, g.findObject? hostId with
      | some eq, some host => g.canAttachEquipmentTo eq host
      | _, _ => false)
  | .sacrificeLeastPower ids =>
    let live := ids.filter fun id =>
      (g.findObject? id).any fun o => o.isOnBattlefield && g.controlledBy o p
    if live.isEmpty then .decline else .choosePermanents (live.extract 0 1)
  | .addManaColors .. => .chooseMode 0
  | .mayPayExtort _ =>
    if (g.player p).manaPool.canPay { symbols := #[.hybrid .white .black] } then .accept else .decline
  | .mayDrawThenDiscard .. => .accept
  | .mayCreateTokens .. => .accept
  | .mayBecomeBasePT .. => .accept
  | .mayRevealToHand _ eligible _ =>
    let live := eligible.filter fun id => (g.findObject? id).isSome
    if live.isEmpty then .decline else .choosePermanents (live.extract 0 1)
  | .nickFuryPut _ _ => .decline
  | .nickFuryMayTransform _ _ => .decline
  | .orderLibraryBottom ids => .choosePermanents ids
  | .chooseCards ids max purpose =>
    match purpose with
    | .amassArmy .. =>
      if max == 0 then .decline
      else
        let best :=
          ids.foldl (fun best id =>
            match best, g.findObject? id with
            | none, some _ => some id
            | none, none => none
            | some b, some o =>
              match g.findObject? b with
              | some prev => if o.timestamp ≥ prev.timestamp then some id else some b
              | none => some id
            | some b, none => some b) none
        match best with
        | some id => .choosePermanents #[id]
        | none => .decline
    | .toHand true =>
      if max == 0 || ids.isEmpty then .decline else .choosePermanents (ids.extract 0 1)
    | .toHand false => .choosePermanents (ids.extract 0 max)
    | .creaturesToBattlefield | .landsTappedGainLife _ => .choosePermanents (ids.extract 0 max)
    | .keepDestroyRest =>
      let yours := ids.filter (fun id => (g.findObject? id).any (g.controlledBy · p))
      let pick := if yours.isEmpty then ids else yours
      .choosePermanents (pick.extract 0 max)
    | .putCounters _ _ minCount =>
      let live := ids.filter (fun id => (g.findObject? id).any (·.isOnBattlefield))
      let pickN := min (max.min live.size) (Nat.max minCount 1)
      if live.isEmpty || pickN == 0 then .decline else .choosePermanents (live.extract 0 pickN)
  | .blackGatePlayer _ players =>
    if players.isEmpty then .decline else .chooseMode 0
  | .sacrificeNontokenEach .. =>
    let cands := ((g.creaturesControlledBy p).filter (!·.printed.isToken)).map (·.id)
    if cands.isEmpty then .decline else .choosePermanents (cands.extract 0 1)
  | .mayPayManaForReflexive cost maxTimes _ _ =>
    if maxTimes > 0 && (g.player p).manaPool.canPay { symbols := cost } then .accept else .decline
  | .mayTapSourceThen _ sourceId =>
    if (g.findObject? sourceId).any (fun o => o.isOnBattlefield && !o.status.tapped) then .accept
    else .decline
  | .hawkeyeModes _ chosen objId? =>
    let obj? := objId?.bind g.findObject?
    let ok (m : Nat) : Bool :=
      !chosen.contains m &&
        match obj?, hawkeyeModeEffects[m]? with
        | some obj, some e => g.triggerModeChoosable p obj e
        | _, _ => m != 0 || !(g.legalTargetsForSpec p .creature none).isEmpty
    match [1, 0, 2].find? ok with
    | some m => .chooseMode m
    | none => .decline
  | .discardThenDraw =>
    let hand := g.discardableHandIds p
    if hand.isEmpty then .decline else .choosePermanents (hand.extract 0 1)
  | .mayCastCascade cardId _ =>
    if g.cantCastSpellsThisTurn p || g.splitSecondOnStack || g.combatLocksNonManaAbilities ||
        g.opponentsCantCastOnActiveTurn p then
      .decline
    else
      let origPerm : Option PlayPermission := some { player := p, withoutManaCost := true }
      let castable :=
        (g.findObject? cardId).any (fun o =>
          isCastableObject o &&
          (let rawFace := g.baseCard o
           let tcs := g.evalLayer3 o
           let hasTargets :=
             if isModalSpellFace rawFace then
               (effectiveSpellModes rawFace).any (fun e =>
                 let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
                 g.spellModeIsChoosable p m (some o.id)) ||
                 isReturnUpToTwoGyModal rawFace || rawFace.allowsZeroTargets
             else if rawFace.requiresTarget || rawFace.isAura then
               g.castFaceHasLegalTarget p rawFace tcs (some o.id) || rawFace.allowsZeroTargets
             else true
           !g.isLand o && !g.spellNameForbidden rawFace.name &&
             g.graveyardCastThresholdMet p o.id rawFace &&
             (g.mandatorySacrificeError? p o.id rawFace).isNone &&
             hasTargets &&
             g.canPaySpellCostFromSources p o
               (g.playManaCost { o with controller := some p } rawFace
                 (origPerm := origPerm) (flashback := some false)
                 (useImplicitPermissions := false))
               (fromHand := o.zone == .hand p) &&
             g.canPayAnnouncedAdditionalFromSources p o (origPerm := origPerm)
               (flashback := some false) (useImplicitPermissions := false)
               (fromHand := o.zone == .hand p)))
      if castable then .accept else .decline
  | .mayCastGrima .. => .decline
  | .palantirMayDraw .. => .decline
  | .mayCastCopy _ => .decline
  | .mayDiscardHandBalin _ => .decline
  | .mayDiscardHandDrawFixed _ => .decline
  | .sacrificeDamager ids .. =>
    let live := ids.filter fun id =>
      (g.findObject? id).any fun o => o.isOnBattlefield && g.isCreature o && g.controlledBy o p
    if live.isEmpty then .decline else .choosePermanents (live.extract 0 1)
  | .mayCastInstantSorceryFromHand _ => .decline
  | .mayCastUpToFromExile _ _ => .decline
  | .mayCastSuspended _ => .decline
  | .hydeMode _ => .chooseMode 0
  | .hydeRemoveCounter ids =>
    let live := ids.filter fun id =>
      (g.findObject? id).any fun o =>
        o.isOnBattlefield && g.isCreature o && g.controlledBy o p && o.status.hasCounters
    if live.isEmpty then .decline else .choosePermanents (live.extract 0 1)
  | .sheHulkMayDamage .. => .decline
  | .widowMayCounter .. => .decline
  | .ultronMayPay _ => .decline
  | .visionMode _ available =>
    match available[0]? with
    | some m => .chooseMode m
    | none => .decline
  | .moonstoneMayExile _ => .decline
  | .tricksterLibrary .. => .chooseTop
  | .mayDrawThenEachOpponentDraws _ => .decline
  | .mayPutHeroFromHandOrDraw _ => .decline
  | .oddOrEvenDestroy _ => .chooseMode 0
  | .visionQuestZones lib _ _ => if lib.isEmpty then .decline else .accept
  | .visionQuestPick ids _ _ =>
    match ids[0]? with
    | some id => .choosePermanents #[id]
    | none => .decline
  | .kingpinMayPay2Life => .decline
  | .daredevilMayExile _ => .decline
  | .exploreMayGraveyard _ => .decline
  | .mayChangeSpellTarget .. => .decline
  | .mayCastCards eligible withoutPaying _ maxMv? =>
    if g.cantCastSpellsThisTurn p || g.splitSecondOnStack || g.combatLocksNonManaAbilities ||
        g.opponentsCantCastOnActiveTurn p then
      .decline
    else
      let hasTargets (o : GameObject) (face : CardDef) : Bool :=
        let tcs := g.evalLayer3 o
        !g.isLand o && !g.spellNameForbidden face.name &&
          g.graveyardCastThresholdMet p o.id face &&
          (g.mandatorySacrificeError? p o.id face).isNone &&
          if isModalSpellFace face then
            (effectiveSpellModes face).any (fun e =>
              let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
              g.spellModeIsChoosable p m (some o.id)) ||
              isReturnUpToTwoGyModal face || face.allowsZeroTargets
          else if face.requiresTarget || face.isAura then
            g.castFaceHasLegalTarget p face tcs (some o.id) || face.allowsZeroTargets
          else true
      match eligible.find? (fun id =>
        (g.findObject? id).any (fun o =>
          isCastableObject o &&
          (let rawFace := g.baseCard o
           let kwFace := { rawFace with keywords := g.currentKeywords o }
           let perms := g.playPermissionsFor p o
           let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
           let hasNonPayLifePerm :=
             perms.any (fun pm => !pm.payLifeEqualManaValue) ||
               (o.zone == .exile && g.mayCastExiledBySource p o)
           let rawPerm :=
             if withoutPaying then none
             else g.paidResolutionOrigPerm? p o (face? := some rawFace)
           let payLifeOnlyUnpayable :=
             !withoutPaying && o.isCopy && rawPerm.isNone && hasPayLifePerm && !hasNonPayLifePerm &&
               !g.canPayLife p (g.objectManaValue o)
           let freePerm? : Option PlayPermission :=
             (g.paidResolutionOrigPerm? p o (face? := some rawFace)).filter (·.withoutManaCost)
           let origPerm : Option PlayPermission :=
             if withoutPaying then
               match freePerm? with
               | some pm => some { pm with withoutManaCost := true, payLifeEqualManaValue := false, ignoreTiming := true }
               | none => some { player := p, withoutManaCost := true, ignoreTiming := true }
             else some (rawPerm.getD { player := p, ignoreTiming := true })
           let forcedPerm :=
             withoutPaying ||
               (o.isCopy && hasPayLifePerm && !hasNonPayLifePerm) ||
               rawPerm.any (fun pm =>
                 pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
           let frontOk :=
             !payLifeOnlyUnpayable &&
               maxMv?.all (fun mx => g.actualCastManaValue o rawFace ≤ mx) &&
               hasTargets o rawFace &&
               (!origPerm.any (·.payLifeEqualManaValue) || g.canPayLife p (g.objectManaValue o)) &&
               g.canPaySpellCostFromSources p o
                 (g.playManaCost { o with controller := some p } rawFace
                   (origPerm := origPerm) (flashback := some false) (explicitAltCost := false)
                   (useImplicitPermissions := false))
                 (fromHand := o.zone == .hand p) &&
               g.canPayAnnouncedAdditionalFromSources p o (origPerm := origPerm)
                 (flashback := some false) (useImplicitPermissions := false)
                 (fromHand := o.zone == .hand p)
           let morphOk :=
             !forcedPerm && kwFace.morph.isSome && kwFace.kicker.isNone &&
               o.zone != .graveyard o.owner && !g.spellNameForbidden "" &&
               (let morphObj :=
                  { o with
                    id := noSourceSentinelId
                    controller := some p
                    printed := morphSpellFace
                    adventurerCard := none
                    status := { o.status with faceDown := true } }
                let morphPerm : Option PlayPermission :=
                  some ((g.paidResolutionOrigPerm? p o (face? := some morphSpellFace))
                    |>.filter (fun pm =>
                      !pm.withoutManaCost && !pm.payLifeEqualManaValue && pm.prepareSource.isNone)
                    |>.getD { player := p, ignoreTiming := true })
                let morphCost :=
                  g.playManaCost morphObj morphSpellFace
                    (origPerm := morphPerm) (flashback := some false)
                    (explicitAltCost := true) (useImplicitPermissions := false)
                g.canPaySpellCostFromSources p morphObj morphCost (fromHand := o.zone == .hand p))
           let impendingOk :=
             !forcedPerm &&
               match kwFace.morph, kwFace.impending, kwFace.kicker with
               | none, some (_, alt), none =>
                 maxMv?.all (fun mx => g.actualCastManaValue o rawFace ≤ mx) &&
                   hasTargets o rawFace &&
                   (let impFace := { rawFace with manaCost := alt }
                    let impPerm : Option PlayPermission :=
                      some ((g.paidResolutionOrigPerm? p o (face? := some impFace))
                        |>.filter (fun pm =>
                          !pm.withoutManaCost && !pm.payLifeEqualManaValue && pm.prepareSource.isNone)
                        |>.getD { player := p, ignoreTiming := true })
                    let impCost :=
                      g.playManaCost { o with controller := some p } impFace
                        (origPerm := impPerm) (flashback := some false)
                        (explicitAltCost := true) (useImplicitPermissions := false)
                    g.canPaySpellCostFromSources p o impCost (fromHand := o.zone == .hand p) &&
                      g.canPayAnnouncedAdditionalFromSources p o (origPerm := impPerm)
                        (explicitAltCost := true) (flashback := some false)
                        (useImplicitPermissions := false)
                        (fromHand := o.zone == .hand p) (faceOverride? := some impFace))
               | _, _, _ => false
           frontOk || morphOk || impendingOk))) with
      | some id => .cast id
      | none => .decline
  | .mayCastFromGraveyard eligible =>
    if g.cantCastSpellsThisTurn p || g.splitSecondOnStack || g.combatLocksNonManaAbilities ||
        g.opponentsCantCastOnActiveTurn p then
      .decline
    else
      match eligible.find? (fun id =>
        (g.findObject? id).any (fun o =>
          o.zone == .graveyard o.owner && isCastableObject o &&
            (g.isArtifact o || g.isInstantOrSorcery o) &&
            (let rawFace := g.baseCard o
             let kwFace := { rawFace with keywords := g.currentKeywords o }
             let tcs := g.evalLayer3 o
             let rawPerm := g.paidResolutionOrigPerm? p o (face? := some rawFace)
             let origPerm : Option PlayPermission :=
               some (rawPerm.getD { player := p, ignoreTiming := true })
             let forcedPerm :=
               rawPerm.any (fun pm =>
                 pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
             let hasTargets :=
               !g.isLand o && !g.spellNameForbidden rawFace.name &&
                 g.graveyardCastThresholdMet p o.id rawFace &&
                 (g.mandatorySacrificeError? p o.id rawFace).isNone &&
                 if isModalSpellFace rawFace then
                   (effectiveSpellModes rawFace).any (fun e =>
                     let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
                     g.spellModeIsChoosable p m (some o.id)) ||
                     isReturnUpToTwoGyModal rawFace || rawFace.allowsZeroTargets
                 else if rawFace.requiresTarget || rawFace.isAura then
                   g.castFaceHasLegalTarget p rawFace tcs (some o.id) || rawFace.allowsZeroTargets
                 else true
             let frontOk :=
               hasTargets &&
                 (!origPerm.any (·.payLifeEqualManaValue) || g.canPayLife p (g.objectManaValue o)) &&
                 g.canPaySpellCostFromSources p o
                   (g.playManaCost { o with controller := some p } rawFace
                     (origPerm := origPerm) (flashback := some false) (explicitAltCost := false)
                     (useImplicitPermissions := false))
                   (fromHand := o.zone == .hand p) &&
                 g.canPayAnnouncedAdditionalFromSources p o (origPerm := origPerm)
                   (flashback := some false) (useImplicitPermissions := false)
                   (fromHand := o.zone == .hand p)
             let impendingOk :=
               !forcedPerm &&
                 match kwFace.morph, kwFace.impending, kwFace.kicker with
                 | none, some (_, alt), none =>
                   hasTargets &&
                     (let impFace := { rawFace with manaCost := alt }
                      let impPerm : Option PlayPermission :=
                        some ((g.paidResolutionOrigPerm? p o (face? := some impFace))
                          |>.filter (fun pm =>
                            !pm.withoutManaCost && !pm.payLifeEqualManaValue && pm.prepareSource.isNone)
                          |>.getD { player := p, ignoreTiming := true })
                      let impCost :=
                        g.playManaCost { o with controller := some p } impFace
                          (origPerm := impPerm) (flashback := some false)
                          (explicitAltCost := true) (useImplicitPermissions := false)
                      g.canPaySpellCostFromSources p o impCost (fromHand := o.zone == .hand p) &&
                        g.canPayAnnouncedAdditionalFromSources p o (origPerm := impPerm)
                          (explicitAltCost := true) (flashback := some false)
                          (useImplicitPermissions := false)
                          (fromHand := o.zone == .hand p) (faceOverride? := some impFace))
                 | _, _, _ => false
             frontOk || impendingOk))) with
      | some id => .cast id
      | none => .decline
  | .maySearchLibrary eligible _ dest .. =>
    if dest == .battlefieldFromHandOrLibrary &&
        eligible.any (fun id => (g.findObject? id).any (·.zone == .hand p)) then
      .decline
    else if eligible.isEmpty then .decline
    else .accept
  | .searchLibrary eligible count dest .. =>
    if eligible.isEmpty then .decline
    else if dest == .handDistinctNames then
      let (picked, _) := eligible.foldl (fun (acc : Array ObjectId × Array String) id =>
        let (picked, names) := acc
        if picked.size >= count then acc
        else
          match g.findObject? id with
          | some o =>
            let nm := g.name o
            if names.contains nm then acc
            else (picked.push id, names.push nm)
          | none => acc) (#[], #[])
      if picked.isEmpty then .decline else .choosePermanents picked
    else .choosePermanents (eligible.extract 0 count)
  | .newTargetsForCopies _ => .decline
  | .newTargetsForCopySlot _ _ _ => .decline
  | .riddlesSplit looked => .choosePermanents looked
  | .riddlesChoosePile .. => .accept
  | .palisadeCreatureType types =>
    if types.isEmpty then .decline else .chooseMode 0
  | .worldsPutCreatures .. => .decline
  | .revealPutCreatures .. => .decline
  | .zemoBoastExile _ sourceId =>
    let col :=
      match g.findObject? sourceId <|> g.proposedSpell.map (·.original) with
      | some src => TextChange.applyColor (g.evalLayer3 src) .black
      | none => .black
    let cands := (g.player p).graveyard.filter (fun id =>
      (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))
    if g.canPayZemoBoast p cands col then .choosePermanents cands else .decline
  | .chooseEnteringAttackTarget remaining .. =>
    match remaining[0]? with
    | some item => if item.options.isEmpty then .decline else .chooseMode 0
    | none => .decline
  | .chooseTokenCopyObject ids .. =>
    match ids[0]? with
    | some oid => .choosePermanents #[oid]
    | none => .decline
  | .replaceDrawRevealLandOrNonland optional .. =>
    if optional then .decline else .chooseMode 0
  | .orderLibraryTop ids => .choosePermanents ids
  | .chooseColorForStep => .chooseMode 0
  | .reselectAttackTarget _ optional _ =>
    if optional then .decline else .chooseMode 0
  | .mayBeginOnBattlefield _ => .decline

end Game
end Mtg.Engine
