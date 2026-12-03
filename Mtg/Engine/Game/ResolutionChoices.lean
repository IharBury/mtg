import Mtg.Engine.Game.PriorityActions

/-!
# Interactive resolution choices

Answers to the eight declarative `ResolutionChoice` primitives carried by
`Pending.resolutionChoice`: `chooseBool`, `chooseObjects`, `orderObjects`,
`chooseOption`, `castDuringResolution`, `retargetStackObjects`,
`payProposalCost`, and `chooseEnteringAttackTarget`.
-/

namespace Mtg.Engine
namespace Game

/-- An answer to a `ResolutionChoice`. -/
inductive ChoiceAnswer where
  | accept
  | decline
  | objects (ids : Array ObjectId)
  | discard (id : ObjectId)
  | mode (idx : Nat)
  | name (name : String)
deriving BEq

private def applyOrChainInstr (g : Game) (p : PlayerId) (next : Instruction)
    (sourceId : Option ObjectId) : Game :=
  if next == .noop then g
  else if let .chooseReplacement .. := g.pending then
    g.chainTask (.interp {
      ctx := { controller := p, sourceId }
      queue := #[next]
      stack := #[] })
  else
    g.runInstruction { controller := p, sourceId } next

/-- Build a non-declinable `chooseObjects` prompt for a follow-up `CostPick` in a
compound resolution cost (after mana or an earlier pick has already been paid). -/
private def mkChainedCostPickChoice (g : Game) (p : PlayerId) (pick : CostPick)
    (sourceId : Option ObjectId) (restPicks : Array CostPick) (paidTimes : Nat) :
    ResolutionChoice :=
  let cands := g.costPickCandidates p sourceId pick
  let isOrPick := match pick with | .custom (.or _) => true | _ => false
  let isDiscPick := match pick with | .custom (.discard ..) => true | _ => false
  .chooseObjects {
    candidates := cands
    prompt := s!"choose what to {pick.phrase}"
    policy := .costPick pick sourceId (canDecline := false)
    defaultPick := .first pick.count
    action := .payPickThen pick .noop sourceId restPicks paidTimes
    acceptSacrificeAlias := pick.isBfSacRemoval || isOrPick
    acceptDiscardAlias := isDiscPick || isOrPick
    liveZone? := if pick.isBfSacRemoval && !isOrPick then some .battlefield else none
  }

/-- Commit one `payPickThen` pick (either directly or after `.counterKind`
disambiguation), chain any remaining `restPicks`, and deliver `deliverBoolChoice`
once the last pick completes. -/
private def finishPayPickThen (g : Game) (p : PlayerId) (abId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId) (counterKinds : Array CounterKind)
    (next : Instruction) (restPicks : Array CostPick) (paidTimes : Nat) :
    Except String Game := do
  let g ← g.payCostPick p abId sourceId pick ids (counterKinds := counterKinds)
  let g := applyOrChainInstr g p next sourceId
  if let some nextPick := restPicks[0]? then
    let nextRest := restPicks.extract 1 restPicks.size
    let nextChoice := mkChainedCostPickChoice g p nextPick sourceId nextRest paidTimes
    if g.pending != .none then
      return g.chainWork (.restorePending (.resolutionChoice p nextChoice) none #[])
    else
      return g.beginResolutionChoice p nextChoice
        s!"{(g.player p).name} chooses what to {nextPick.phrase}"
  else
    let g := g.deliverBoolChoice true paidTimes
    return g.finishResolutionChoice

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
    g.beginResolutionChoice opp.id
      (.chooseBool "choose the face-up pile for that player's hand (accept), or the face-down pile (decline)"
        (defaultAns := .accept)
        (kind := .riddlesChoosePile controller faceUp faceDown)
        (guard := { subjectPlayer? := some controller }))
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

/-- Advance to the next target slot of `targets[0]` (`slotIdx + 1`), or commit
`staged` onto `targets[0]` and move on to `targets[1:]` once all slots of `targets[0]`
have been answered (CR 707.10c / 115.3 / 115.7d). -/
private def advanceRetarget (g : Game) (p : PlayerId) (targets : Array ObjectId)
    (slotIdx slotCount : Nat) (staged : Array Target) (strictErrors : Bool) : Game :=
  if slotIdx + 1 < slotCount then
    g.change (.pending (.resolutionChoice p (.retargetStackObjects targets (slotIdx + 1) staged strictErrors)))
  else
    let g :=
      match targets[0]? with
      | some c =>
        match g.stackEntry? c, g.findObject? c with
        | some e, some obj =>
          if staged.isEmpty || staged == e.targets then g
          else
            let spec := g.targetSpecOf obj
            if g.validTargetArrayForEntry e obj spec staged (allowUnchangedIllegal := true) then
              let g := g.setStackEntryTargets c staged (dividedDamage := e.dividedDamage)
              if strictErrors then g else g.logMsg "A new target is chosen for the spell"
            else
              g.logMsg (if strictErrors then "Those targets stay unchanged" else "That target stays unchanged")
        | _, _ => if strictErrors then g else g.logMsg "The spell is no longer on the stack"
      | none => g
    let rest := targets.extract 1 targets.size
    if rest.isEmpty then g.finishResolutionChoice
    else g.change (.pending (.resolutionChoice p (.retargetStackObjects rest 0 #[] strictErrors)))

/-- Handle `ResolutionChoice.retargetStackObjects` for both strict copy retargeting
(`strictErrors := true`) and spell-retarget effects (`strictErrors := false`, MSH 722). -/
private def retargetStackObjectAtSlot (g : Game) (p : PlayerId) (targets : Array ObjectId)
    (slotIdx : Nat) (staged : Array Target) (strictErrors : Bool)
    (answer : ChoiceAnswer) : Except String Game := do
  let some c := targets[0]? | return g.finishResolutionChoice
  let curTargets := (g.stackEntry? c).map (·.targets) |>.getD #[]
  let baseStaged := if staged.isEmpty then curTargets else staged
  let applySingleTarget (missingErr : String) : Except String Game := do
    let some t := retargetAnswerToTarget? g answer | throw missingErr
    match g.findObject? c, g.stackEntry? c with
    | some obj, some e =>
      if slotIdx >= e.targets.size then
        let g := if strictErrors then g else g.logMsg "That target stays unchanged"
        return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors
      let spec := g.targetSpecOf obj
      let selfSource := obj.sourceId.orElse (fun _ => if obj.zone == .stack then some obj.id else none)
      let selfStackId := if obj.zone == .stack then some obj.id else none
      let totalPos := e.targets.size + e.skippedOptionalSlots.size
      let posIndices : Array Nat :=
        if e.skippedOptionalSlots.isEmpty then (List.range e.targets.size).toArray
        else ((List.range totalPos).filter (fun s => !e.skippedOptionalSlots.contains s)).toArray
      let actualPos := posIndices[slotIdx]?.getD slotIdx
      let stagedSlots := Game.targetSlotsForPosIndices spec posIndices baseStaged
      let slotLegal := (g.legalTargetsForSlot e.controller (spec.slotAtPos actualPos) selfSource selfStackId stagedSlots).contains t
      if !slotLegal then
        if strictErrors then throw "Illegal target (CR 601.2c)"
        else
          let g := g.logMsg "That target stays unchanged"
          return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors
      let nextStaged := baseStaged.set! slotIdx t
      if slotIdx + 1 >= e.targets.size &&
          !g.validTargetArrayForEntry e obj spec nextStaged (allowUnchangedIllegal := true) then
        if strictErrors then throw "Illegal target (CR 601.2c)"
        else
          let g := g.logMsg "That target stays unchanged"
          return advanceRetarget g p targets slotIdx e.targets.size baseStaged strictErrors
      let g :=
        if strictErrors then
          g.logMsg s!"{(g.player p).name} chooses {g.targetLogName t} as the copy's new target"
        else g
      return advanceRetarget g p targets slotIdx e.targets.size nextStaged strictErrors
    | _, _ =>
      if strictErrors then throw "The copy left the stack"
      else return (g.logMsg "The spell is no longer on the stack").finishResolutionChoice
  match answer with
  | .decline =>
    return advanceRetarget g p targets slotIdx curTargets.size baseStaged strictErrors
  | .objects ids =>
    if strictErrors && slotIdx == 0 && ids.size > 1 then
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
      let rest := targets.extract 1 targets.size
      if rest.isEmpty then return g.finishResolutionChoice
      return g.change (.pending (.resolutionChoice p (.retargetStackObjects rest 0 #[] strictErrors)))
    else
      applySingleTarget "Choose a new target, or decline to keep it"
  | .mode _ =>
    applySingleTarget "Illegal target (CR 601.2c)"
  | _ => throw "Choose a new target, or decline to keep it"

/-- Execute `payCostPick` for a proposal `.costPicks` step (either directly or
after `.counterKinds` resolves ambiguous counter kinds) and continue
or complete the proposed activation. -/
private def finishProposalCostPick (g : Game) (p : PlayerId) (prop : ProposedSpell)
    (sourceId : ObjectId) (picks : Array CostPick) (pick : CostPick)
    (ids : Array ObjectId) (counterKinds : Array CounterKind)
    (tapSrc sacSrc discSrc : Bool) : Except String Game := do
  let g ← g.payCostPick p (some prop.spellId) (some sourceId) pick ids
    (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
    (discardOrExileHandSource := discSrc)
    (counterKinds := counterKinds)
  if g.proposedSpell.isNone then
    return g
  let completedAfterContinue (gCur : Game) : Bool :=
    if prop.kind == .turnFaceUp then
      (gCur.findObject? prop.spellId).any (fun o => o.isOnBattlefield && !o.status.faceDown)
    else
      (gCur.findObject? prop.spellId).any (·.zone == .stack)
  let restPicks := picks.extract 1 picks.size
  if !g.propHasRemainingExtraCosts prop (remainingPicks := restPicks) then
    let fallbackName :=
      if prop.originalSnapshot.name.isEmpty then g.name prop.original
      else prop.originalSnapshot.name
    let srcName := ((g.findObject? sourceId).map g.name).getD fallbackName
    let g := (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivated p
      srcName (some sourceId) prop.activation
      (abilityId := some prop.spellId)
      (sourceSnapshot := some prop.originalSnapshot)
      (sourceOriginal := some prop.original)
    if g.proposedSpell.isNone && !completedAfterContinue g then
      return g
    return g.resumeAfterBecomeCast
  else
    let g ← g.continueCostPicks prop restPicks true
    if g.proposedSpell.isNone && !completedAfterContinue g then
      return g
    return g.resumeAfterBecomeCast

/-- Unified cast legality validator for `ResolutionChoice.castDuringResolution`
(replacing per-card validators for free copies, exile casts, suspended spells,
looked-at spells, graveyard casts, and hand casts). -/
private def validateResolutionCast (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) : Except String GameObject := do
  if !spec.eligible.contains id then
    throw "That card can't be cast this way"
  if let .multiExile castsLeft := spec.cleanup then
    if castsLeft == 0 then throw "No casts remain"
  if let .multiFreeCopies _ castsLeft := spec.cleanup then
    if castsLeft == 0 then throw "No copy casts remain"
  let some o := g.findObject? id | throw "no such object"
  -- CR 305.2 / 305.3 / 608.2g: playing a land as part of resolution bypasses spell-cast
  -- restrictions but still obeys active-turn and land-play-per-turn rules.
  if spec.landsAllowed && g.isLand o then
    match spec.filter with
    | .any =>
      if o.printed.isToken || o.isCopy then
        throw s!"{g.name o} can't be played"
    | .fromLibrary owner =>
      if o.zone != .library owner || o.printed.isToken || o.isCopy then
        throw s!"{g.name o} can't be played this way"
    | .fromExileNonland =>
      if o.zone != .exile || o.printed.isToken || o.isCopy then
        throw s!"{g.name o} can't be played this way"
    | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery =>
      throw "A land can't be cast"
    if !g.isOnActiveTeam p then
      throw "You can't play a land during an opponent's turn (CR 305.3)"
    if g.loggedLandsPlayed p ≥ g.landPlaysAllowed p then
      throw "You have already played your land for the turn (CR 305.2)"
    return o
  if let .fromLibrary _ := spec.filter then
    if let some err := g.mayCastFromLookedError p spec.eligible (spec.maxManaValue?.getD 0) id then
      throw err
  if g.cantCastSpellsThisTurn p then
    throw "You can't cast spells this turn (CR 101.2)"
  if g.splitSecondOnStack then
    throw "A spell with split second is on the stack (CR 702.61a)"
  if g.combatLocksNonManaAbilities then
    throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
  if g.opponentsCantCastOnActiveTurn p then
    throw "Opponents can't cast spells during that player's turn"
  match spec.filter with
  | .any => pure ()
  | .fromLibrary owner =>
    if o.zone != .library owner || !isCastableObject o then
      throw s!"{g.name o} can't be cast this way"
  | .fromExileNonland =>
    if o.zone != .exile || !isCastableObject o then
      throw s!"{g.name o} can't be cast this way"
  | .fromHandInstantOrSorcery owner =>
    if !isDiscardableCard o || o.zone != .hand owner || !g.isInstantOrSorcery o then
      throw s!"{g.name o} is no longer an instant or sorcery in your hand"
  | .fromGraveyardArtifactInstantOrSorcery =>
    if !isDiscardableCard o || o.zone != .graveyard o.owner then
      throw s!"{g.name o} is no longer in the graveyard"
    if !(g.isArtifact o || g.isInstantOrSorcery o) then
      throw s!"{g.name o} is not an artifact, instant, or sorcery"
    if g.isLand o then throw s!"{g.name o} can't be cast this way"
  if !isCastableObject o && !(spec.filter == .any && o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield) then
    throw s!"{g.name o} can't be cast"
  let rawFace := g.baseCard o
  let kwFace := { rawFace with keywords := g.currentKeywords o }
  let perms := g.playPermissionsFor p o
  let isFreeCopy :=
    match spec.cleanup with
    | .multiFreeCopies .. => perms.isEmpty || perms.any (·.withoutManaCost)
    | _ => spec.withoutPaying
  let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
  let hasNonPayLifePerm :=
    perms.any (fun pm => !pm.payLifeEqualManaValue) ||
      (o.zone == .exile && g.mayCastExiledBySource p o)
  let rawPerm :=
    if isFreeCopy then none
    else g.paidResolutionOrigPerm? p o (face? := some rawFace)
  let payLifeOnlyUnpayable :=
    !isFreeCopy && (o.isCopy || spec.onlyExplicitPerm) && rawPerm.isNone &&
      hasPayLifePerm && !hasNonPayLifePerm &&
      !g.canPayLife p (g.objectManaValue o)
  if payLifeOnlyUnpayable then
    throw s!"{(g.player p).name} can't pay {g.objectManaValue o} life to cast {rawFace.name} (CR 119.4)"
  if !isFreeCopy && (spec.payLifeInsteadOfMana || rawPerm.any (·.payLifeEqualManaValue)) &&
      !g.canPayLife p (g.objectManaValue o) then
    throw s!"{(g.player p).name} can't pay {g.objectManaValue o} life to cast {rawFace.name} (CR 119.4)"
  let forcedPerm :=
    isFreeCopy || spec.payLifeInsteadOfMana ||
      ((o.isCopy || spec.onlyExplicitPerm) && hasPayLifePerm && !hasNonPayLifePerm) ||
      rawPerm.any (fun pm =>
        pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
  let canMorph :=
    !forcedPerm && kwFace.morph.isSome && kwFace.kicker.isNone &&
      o.zone != .graveyard o.owner &&
      !g.spellNameForbidden ""
  if g.isLand o && !canMorph then
    throw (if spec.filter == .any then s!"{g.name o} can't be cast this way" else "A land can't be cast")
  if !canMorph then
    if let .multiFreeCopies budget _ := spec.cleanup then
      let mv := g.objectManaValue o
      if mv > budget then
        throw s!"{rawFace.name} has mana value {mv}; only {budget} is left"
    else if let some mx := spec.maxManaValue? then
      if g.actualCastManaValue o rawFace > mx then
        throw s!"{rawFace.name}'s mana value exceeds {mx} (CR 701.57a)"
    if g.spellNameForbidden rawFace.name then
      throw s!"Spells named {rawFace.name} can't be cast"
    if let some err := g.castRestrictionError? p o.id rawFace then
      throw err
    let tcs := g.evalLayer3 o
    if rawFace.isModal &&
        !rawFace.modes.any (fun e =>
          let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
          g.modeIsChoosable p m (some o.id)) &&
        !rawFace.allowsZeroTargets then
      throw s!"{rawFace.name} has no mode with a legal target"
    if !rawFace.isModal && (rawFace.requiresTarget || rawFace.isAura) &&
        !g.castFaceHasLegalTarget p rawFace tcs (some o.id) && !rawFace.allowsZeroTargets then
      throw s!"{rawFace.name} has no legal target"
    if let some err := g.mandatorySacrificeError? p o.id rawFace then
      throw err
  return o

/-- Execute a validated `ResolutionChoice.castDuringResolution` cast with its
configured `ResolutionCastCleanup`. -/
private def executeResolutionCast (gPre g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) : Except String Game := do
  let card ← validateResolutionCast g p spec id
  -- CR 305.1 / 608.2g: playing a land directly as part of resolution.
  if spec.landsAllowed && g.isLand card then
    match spec.cleanup with
    | .multiExile castsLeft =>
      let rest := spec.eligible.filter (· != id)
      let keepForCease := castsLeft <= 1 && spec.ceaseCopiesOnFinish && !rest.isEmpty
      let nextStash := if (castsLeft > 1 || keepForCease) && !rest.isEmpty then some (p, rest, castsLeft - 1) else none
      let nextSpec? := if (castsLeft > 1 || keepForCease) && !rest.isEmpty then some (nextMultiExileSpec (some spec) rest (castsLeft - 1)) else none
      let g := g.changes #[.pending .none, .pendingMayCastFromExile nextStash nextSpec?]
      let g := g.finishPlayLand p id
      let g :=
        if g.pending == .none && keepForCease then
          g.reopenPendingMayCastFromExile
        else if g.pending != .none && nextStash.isSome then
          g.ensureFinishResolutionDriver
        else g
      return if g.pending == .none then g.finishResolutionChoice else g
    | .bottomExiledRandom owner others =>
      let g := g.change (.pending .none)
      let g := g.finishPlayLand p id
      let liveOthers := others.filter fun oid => (g.findObject? oid).any (·.zone == .exile)
      let g :=
        if liveOthers.isEmpty then g
        else
          let cause := g.lastMoveCauseOf? id
          g.requestOrderInto liveOthers (.library owner)
            s!"{(g.player owner).name} puts the exiled cards on the bottom of their library in a random order"
            (cause := cause)
      return if g.pending == .none then g.finishResolutionChoice else g
    | .bottomLookedRandom allLooked =>
      let g := g.change (.pending .none)
      let g := g.finishPlayLand p id
      let rest := allLooked.filter fun oid => oid != id && (g.findObject? oid).any (·.zone == .library p)
      let g :=
        if rest.isEmpty then g
        else
          g.requestOrderInto rest (.library p)
            s!"{(g.player p).name} puts the rest on the bottom of their library in a random order"
      return if g.pending == .none then g.finishResolutionChoice else g
    | _ =>
      let g := g.change (.pending .none)
      let g := g.finishPlayLand p id
      return if g.pending == .none then g.finishResolutionChoice else g
  match spec.cleanup with
  | .multiFreeCopies budget castsLeft =>
    let face := g.baseCard card
    let mv := g.objectManaValue card
    let perms := g.playPermissionsFor p card
    let isFree := perms.isEmpty || perms.any (·.withoutManaCost)
    let rawPerm := if isFree then none else g.paidResolutionOrigPerm? p card (face? := some face)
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
    let rest := spec.eligible.filter (· != id)
    let way : CastWay :=
      if isFree then .alternative "free copy"
      else if lifeInstead then .alternative "pay life"
      else .normal
    let altCostUsed :=
      isFree || origPerm.any (fun pm => pm.withoutManaCost || pm.payLifeEqualManaValue)
    let (g', newId) ← gPre.beginSpellProposal {
      caster := p
      card
      origPerm
      way
      isCopy := some true
      moveCause := some (.gameRule .spellCast)
      grantPriorityOnComplete := false
      resolutionCast := true
      resolutionIgnoreTiming := true
      maxCastManaValue? := some budget
      isFlashbackCast := false
      alternativeCost := altCostUsed
      payLifeWhenPerm := !isFree
      extraChanges := #[.pending .none, .pendingFreeCopies (some (p, rest, budget - mv, castsLeft - 1))]
      castLog? := some (if isFree then
        s!"{(g.player p).name} casts a copy of {face.name} without paying its mana cost"
       else
        s!"{(g.player p).name} casts a copy of {face.name}")
      drainResCast := false
    }
    return if g'.pending == .none && (g'.findObject? newId).any (·.zone == .stack) then
      g'.finishResolutionChoice
    else g'
  | .bottomExiledRandom owner others =>
    let g := gPre.pushProposalScope p (.spell false)
    let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
    let postCleanup : PostCastCleanup :=
      if owner == p then .cascadeBottom p id others else .grimaBottom owner id others
    let g := g.changes #[.postCastCleanup (some postCleanup), .pending .none]
    let g := g.castAsPartOfResolution p id (withoutManaCost := spec.withoutPaying)
      (exileInstantSorceryInstead := spec.exileInstantSorceryInstead)
      (callerCheckpoint := true)
      (maxManaValue? := spec.maxManaValue?.map Int.toNat)
      (onlyExplicitPerm := spec.onlyExplicitPerm)
      (grantHasteWhileControlled := spec.grantHasteWhileControlled)
      (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
      (anyMana := spec.anyMana)
      (extraGenericCost := spec.extraGenericCost)
    if g.pending != .none then return g
    else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
      let g := g.runPostCastCleanup
      return if g.pending != .none then g else g.finishResolutionChoice
    else return g.finishResolutionChoice
  | .bottomLookedRandom allLooked =>
    let g := gPre.pushProposalScope p (.spell false)
    let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
    let g := g.changes #[.postCastCleanup (some (.lookedBottom p id allLooked)), .pending .none]
    let g := g.castAsPartOfResolution p id (withoutManaCost := spec.withoutPaying)
      (exileInstantSorceryInstead := spec.exileInstantSorceryInstead)
      (callerCheckpoint := true)
      (maxManaValue? := spec.maxManaValue?.map Int.toNat)
      (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
      (anyMana := spec.anyMana)
      (extraGenericCost := spec.extraGenericCost)
    if g.pending != .none then return g
    else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
      let g := g.runPostCastCleanup
      return if g.pending != .none then g else g.finishResolutionChoice
    else return g.finishResolutionChoice
  | .ceaseCopy =>
    let isFree :=
      let perms := gPre.playPermissionsFor p card
      if spec.withoutPaying then perms.isEmpty || perms.any (·.withoutManaCost) else false
    let g := gPre.pushProposalScope p (.spell false)
    let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
    let g := g.changes #[.postCastCleanup (some (.copyCeaseToExist id)), .pending .none]
    let g := g.castAsPartOfResolution p id (callerCheckpoint := true)
      (withoutManaCost := isFree) (onlyExplicitPerm := true)
      (exileInstantSorceryInstead := spec.exileInstantSorceryInstead)
      (maxManaValue? := spec.maxManaValue?.map Int.toNat)
      (grantHasteWhileControlled := spec.grantHasteWhileControlled)
      (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
      (anyMana := spec.anyMana)
      (extraGenericCost := spec.extraGenericCost)
    if g.pending != .none then return g
    else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
      let g := g.runPostCastCleanup
      return if g.pending != .none then g else g.finishResolutionChoice
    else return g.finishResolutionChoice
  | .multiExile castsLeft =>
    let rest := spec.eligible.filter (· != id)
    let keepForCease := castsLeft == 1 && spec.ceaseCopiesOnFinish && !rest.isEmpty
    let nextStash := if (castsLeft > 1 || keepForCease) && !rest.isEmpty then some (p, rest, castsLeft - 1) else none
    let nextSpec? := if (castsLeft > 1 || keepForCease) && !rest.isEmpty then some (nextMultiExileSpec (some spec) rest (castsLeft - 1)) else none
    let g := gPre.pushProposalScope p (.spell false)
    let g := g.changes #[
      .pending .none,
      .pendingMayCastFromExile nextStash nextSpec?
    ]
    let g := g.castAsPartOfResolution p id (withoutManaCost := spec.withoutPaying)
      (exileInstantSorceryInstead := spec.exileInstantSorceryInstead)
      (callerCheckpoint := true)
      (maxManaValue? := spec.maxManaValue?.map Int.toNat)
      (grantHasteWhileControlled := spec.grantHasteWhileControlled)
      (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
      (anyMana := spec.anyMana)
      (extraGenericCost := spec.extraGenericCost)
    let castDidNotMove :=
      g.pending == .none && g.proposedSpell.isNone &&
        (g.followMovedToZone? id (· == .stack)).isNone
    let g :=
      if castDidNotMove then
        let g := g.change (.pendingMayCastFromExile none)
        if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
      else if g.pending == .none && g.proposedSpell.isNone && keepForCease then
        g.reopenPendingMayCastFromExile
      else g
    return if g.pending == .none then g.finishResolutionChoice else g
  | .none =>
    let g := gPre.pushProposalScope p (.spell false)
    let g := g.change (.pending .none)
    let g' := g.castAsPartOfResolution p id (withoutManaCost := spec.withoutPaying)
      (exileInstantSorceryInstead := spec.exileInstantSorceryInstead)
      (callerCheckpoint := true)
      (maxManaValue? := spec.maxManaValue?.map Int.toNat)
      (onlyExplicitPerm := spec.onlyExplicitPerm)
      (grantHasteWhileControlled := spec.grantHasteWhileControlled)
      (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
      (anyMana := spec.anyMana)
      (extraGenericCost := spec.extraGenericCost)
    let g' :=
      if spec.ceaseCopiesOnFinish && g'.pending == .none && g'.proposedSpell.isNone then
        g'.ceaseExiledCopies spec.eligible
      else g'
    return if g'.pending == .none then g'.finishResolutionChoice else g'

/-- Unified check whether `p` can legally and affordably cast `id` under `spec`
for `defaultChoiceAction`. -/
private def canDefaultCastCard (g : Game) (p : PlayerId) (spec : ResolutionCastSpec)
    (id : ObjectId) : Bool :=
  let castsOk :=
    match spec.cleanup with
    | .multiExile castsLeft | .multiFreeCopies _ castsLeft => castsLeft > 0
    | _ => true
  if !castsOk then false
  else match g.findObject? id with
  | none => false
  | some o =>
    if spec.landsAllowed && g.isLand o then
      let zoneOk :=
        match spec.filter with
        | .any => true
        | .fromLibrary owner => o.zone == .library owner
        | .fromExileNonland => o.zone == .exile
        | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery => false
      zoneOk && !o.printed.isToken && !o.isCopy &&
        g.isOnActiveTeam p && g.loggedLandsPlayed p < g.landPlaysAllowed p
    else if g.cantCastSpellsThisTurn p || g.splitSecondOnStack || g.combatLocksNonManaAbilities ||
        g.opponentsCantCastOnActiveTurn p then
      false
    else
      let filterOk :=
        match spec.filter with
        | .any => true
        | .fromLibrary owner =>
          o.zone == .library owner &&
            (g.mayCastFromLookedError p spec.eligible (spec.maxManaValue?.getD 0) id).isNone
        | .fromExileNonland => o.zone == .exile
        | .fromHandInstantOrSorcery owner =>
          isDiscardableCard o && o.zone == .hand owner && g.isInstantOrSorcery o
        | .fromGraveyardArtifactInstantOrSorcery =>
          o.zone == .graveyard o.owner && isDiscardableCard o &&
            (g.isArtifact o || g.isInstantOrSorcery o)
      let castableObj :=
        isCastableObject o || (spec.filter == .any && o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield)
      if !filterOk || !castableObj then false
      else
        let rawFace := g.baseCard o
        let kwFace := { rawFace with keywords := g.currentKeywords o }
        let perms := g.playPermissionsFor p o
        let isFree :=
          match spec.cleanup with
          | .multiFreeCopies .. => perms.isEmpty || perms.any (·.withoutManaCost)
          | _ => spec.withoutPaying
        let hasPayLifePerm := perms.any (·.payLifeEqualManaValue)
        let hasNonPayLifePerm :=
          perms.any (fun pm => !pm.payLifeEqualManaValue) ||
            (o.zone == .exile && g.mayCastExiledBySource p o)
        let rawPerm :=
          if isFree then none
          else g.paidResolutionOrigPerm? p o (face? := some rawFace)
        let payLifeOnlyUnpayable :=
          !isFree && (o.isCopy || spec.onlyExplicitPerm) && rawPerm.isNone &&
            hasPayLifePerm && !hasNonPayLifePerm &&
            !g.canPayLife p (g.objectManaValue o)
        let freePerm? : Option PlayPermission :=
          (g.paidResolutionOrigPerm? p o (face? := some rawFace)).filter (·.withoutManaCost)
        let origPerm : Option PlayPermission :=
          if isFree then
            let basePm :=
              match freePerm? with
              | some pm => { pm with withoutManaCost := true, payLifeEqualManaValue := false, ignoreTiming := true }
              | none => { player := p, withoutManaCost := true, ignoreTiming := true }
            some { basePm with
              anyMana := basePm.anyMana || spec.anyMana
              extraGenericCost := basePm.extraGenericCost + spec.extraGenericCost }
          else
            let basePm := rawPerm.getD { player := p, ignoreTiming := true }
            some { basePm with
              payLifeEqualManaValue := basePm.payLifeEqualManaValue || spec.payLifeInsteadOfMana
              anyMana := basePm.anyMana || spec.anyMana
              extraGenericCost := basePm.extraGenericCost + spec.extraGenericCost }
        let forcedPerm :=
          isFree || spec.payLifeInsteadOfMana ||
            ((o.isCopy || spec.onlyExplicitPerm) && hasPayLifePerm && !hasNonPayLifePerm) ||
            rawPerm.any (fun pm =>
              pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome)
        let hasTargets (face : CardDef) : Bool :=
          let tcs := g.evalLayer3 o
          !g.isLand o && !g.spellNameForbidden face.name &&
            (g.castRestrictionError? p o.id face).isNone &&
            g.graveyardCastThresholdMet p o.id face &&
            (g.mandatorySacrificeError? p o.id face).isNone &&
            if face.isModal then
              face.modes.any (fun e =>
                let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
                g.modeIsChoosable p m (some o.id)) ||
                face.allowsZeroTargets
            else if face.requiresTarget || face.isAura then
              g.castFaceHasLegalTarget p face tcs (some o.id) || face.allowsZeroTargets
            else true
        let fromHand := o.zone == .hand p
        let mvOk :=
          match spec.cleanup with
          | .multiFreeCopies budget _ => g.objectManaValue o ≤ budget
          | _ => spec.maxManaValue?.all fun mx => Int.ofNat (g.actualCastManaValue o rawFace) ≤ mx
        let frontOk :=
          !payLifeOnlyUnpayable && mvOk && hasTargets rawFace &&
            (!origPerm.any (·.payLifeEqualManaValue) || g.canPayLife p (g.objectManaValue o)) &&
            g.canPaySpellCostFromSources p o
              (g.playManaCost { o with controller := some p } rawFace
                (origPerm := origPerm) (flashback := some false) (explicitAltCost := false)
                (useImplicitPermissions := false))
              (fromHand := fromHand) &&
            g.canPayAnnouncedAdditionalFromSources p o (origPerm := origPerm)
              (flashback := some false) (useImplicitPermissions := false) (fromHand := fromHand)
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
                 |>.filter PlayPermission.isCleanAlt
                 |>.getD { player := p, ignoreTiming := true })
             let morphCost :=
               g.playManaCost morphObj morphSpellFace
                 (origPerm := morphPerm) (flashback := some false)
                 (explicitAltCost := true) (useImplicitPermissions := false)
             g.canPaySpellCostFromSources p morphObj morphCost (fromHand := fromHand))
        let impendingOk :=
          !forcedPerm &&
            match kwFace.impending with
            | some (_, alt) =>
              mvOk && hasTargets rawFace &&
                (let impFace := { rawFace with manaCost := alt }
                 let impPerm : Option PlayPermission :=
                   some ((g.paidResolutionOrigPerm? p o (face? := some impFace))
                     |>.filter PlayPermission.isCleanAlt
                     |>.getD { player := p, ignoreTiming := true })
                 let impCost :=
                   g.playManaCost { o with controller := some p } impFace
                     (origPerm := impPerm) (flashback := some false)
                     (explicitAltCost := true) (useImplicitPermissions := false)
                 g.canPaySpellCostFromSources p o impCost (fromHand := fromHand) &&
                   g.canPayAnnouncedAdditionalFromSources p o (origPerm := impPerm)
                     (explicitAltCost := true) (flashback := some false)
                     (useImplicitPermissions := false) (fromHand := fromHand)
                     (faceOverride? := some impFace))
            | none => false
        frontOk || morphOk || impendingOk

/-- Handle `ResolutionChoice.payProposalCost` for all `ProposalCostKind` forms
(CR 601.2h / 602.2b / 701.4b / 702.122 / 702.194). -/
private def answerPayProposalCost (gPre g : Game) (p : PlayerId)
    (sourceId : ObjectId) (kind : ProposalCostKind) (answer : ChoiceAnswer) :
    Except String Game := do
  let answer : ChoiceAnswer :=
    match kind, answer with
    | .costPicks .., .discard id => .objects #[id]
    | _, a => a
  match kind, answer with
  | .costPicks picks paid, .objects ids =>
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
      g.validateRemoveCountersPick p (some sourceId) pick none ids
        (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
        (discardOrExileHandSource := discSrc)
      match resolveCostCounterKinds g ids #[] with
      | .inl (tid, kinds, remIds, acc) =>
        return g.change (.pending (.resolutionChoice p
          (.payProposalCost sourceId (.counterKinds picks paid tid kinds remIds acc))))
      | .inr finalChosen =>
        return (← finishProposalCostPick g p prop sourceId picks pick
          (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) tapSrc sacSrc discSrc)
    finishProposalCostPick g p prop sourceId picks pick ids #[] tapSrc sacSrc discSrc
  | .costPicks _ false, .decline =>
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .costPicks picks true, .decline =>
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
  | .counterKinds picks paid tid kinds remIds chosen, .mode idx =>
    let some k := kinds[idx]? | throw "Choose a counter kind to remove"
    let some prop := g.proposedSpell | throw "No activation is being paid for"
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
        (.payProposalCost sourceId (.counterKinds picks paid nextTid nextKinds nextRemIds nextAcc))))
    | .inr finalChosen =>
      finishProposalCostPick g p prop sourceId picks pick
        (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) tapSrc sacSrc discSrc
  | .counterKinds _ false .., .decline =>
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .counterKinds _ true .., .decline =>
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    throw "Part of the cost is already paid; the activation can't be cancelled"
  | .counterKinds _ paid .., _ =>
    if !paid then throw "Choose a counter kind to remove, or decline"
    else throw "Choose a counter kind to remove"
  | .crew abilityId n, .objects ids =>
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    let prop? := g.proposedSpell
    if (g.findObject? sourceId).isNone && prop?.isNone then
      throw "The Vehicle is gone"
    let vName :=
      match g.findObject? sourceId with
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
          (exclSelf && id == sourceId) then
        throw s!"{g.name c} can't crew {vName}"
      pure c)
    let total : Int := crew.foldl (fun acc c => acc + g.effectiveCrewPowerInt c sourceId) 0
    if total < Int.ofNat n then throw s!"Total power {total} is less than {n}"
    let cause := some (EventCause.costPayment .tap p (some abilityId))
    let g := g.withProposalAction .costAction fun g =>
      g.withBatch cause fun g =>
        crew.foldl (fun g c =>
          g.becomeTapped (g.object! c.id) (cause := cause)) g
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let g :=
      if paused then
        g.chainWork (.finishPostStep .markNonManaCostPaid)
      else if g.proposedSpell.isSome then
        g.changeProposal (.choiceCostPaid true)
      else g
    let g := g.logMsg s!"{(g.player p).name} crews {vName}"
    match g.proposedSpell.filter (fun pr => g.propHasRemainingExtraCosts pr) with
    | some curProp =>
      let picks := (curProp.activation.map costPicksOf).getD #[]
      let completedAfterContinue (gCur : Game) : Bool :=
        (gCur.findObject? curProp.spellId).any (·.zone == .stack)
      let g ← g.continueCostPicks curProp picks true
      if g.proposedSpell.isNone && !completedAfterContinue g then
        return g
      return g.resumeAfterBecomeCast
    | none =>
      let actName := ((g.findObject? sourceId).map g.name).getD vName
      let g := (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivated p
        actName (some sourceId)
        (activation := prop?.bind (·.activation))
        (abilityId := some abilityId)
        (sourceSnapshot := prop?.map (·.originalSnapshot))
        (sourceOriginal := prop?.map (·.original))
      if prop?.isSome && g.proposedSpell.isNone &&
          !(g.findObject? abilityId).any (·.zone == .stack) then
        return g
      return g.resumeAfterBecomeCast
  | .crew _ n, .decline =>
    let exclSelf :=
      ((gPre.proposedSpell.bind (·.activation)).map (fun a => crewExcludesSelf a.cost)).getD true ||
        gPre.proposedSpell.any (·.tapSource)
    let totalAvail :=
      ((gPre.creaturesControlledBy p).filter (fun c => (!exclSelf || c.id != sourceId) && !c.status.tapped)).foldl
        (fun acc c => acc + gPre.effectiveCrewPower c sourceId) 0
    if totalAvail < n || !gPre.proposalCostPromptStillPayable p gPre.pending then
      gPre.reverseProposedSpell? (resumeContinuation := true)
        (extraLog := if totalAvail < n then some s!"{(gPre.player p).name} doesn't crew" else none)
    else if gPre.proposedSpell.any (·.cost.includesManaPayment) then
      throw "Part of the cost is already paid; the activation can't be cancelled"
    else
      throw "Choose creatures to tap to crew (CR 602.2b)"
  | .crew .., _ => throw "Choose creatures to tap, or decline"
  | .zemoBoastExile abilityId, .objects ids =>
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
    let cause := some (EventCause.costPayment .exile p (some abilityId))
    let g := g.withProposalAction .costAction fun g =>
      g.withBatch cause fun g =>
        g.exileZemoBoastCards p abilityId ids
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let g :=
      if paused then
        g.chainWork (.finishPostStep (.finishZemoBoastExileLogs p sourceId ids))
      else
        g.stepPostStep (.finishZemoBoastExileLogs p sourceId ids)
    match g.proposedSpell.filter (fun pr => g.propHasRemainingExtraCosts pr) with
    | some curProp =>
      let picks := (curProp.activation.map costPicksOf).getD #[]
      let completedAfterContinue (gCur : Game) : Bool :=
        (gCur.findObject? curProp.spellId).any (·.zone == .stack)
      let g ← g.continueCostPicks curProp picks true
      if g.proposedSpell.isNone && !completedAfterContinue g then
        return g
      return g.resumeAfterBecomeCast
    | none =>
      let name := ((g.findObject? sourceId).map g.name).getD
        ((prop?.map (fun pr =>
          if pr.originalSnapshot.name.isEmpty then g.name pr.original
          else pr.originalSnapshot.name)).getD "Baron Helmut Zemo")
      let g := (if g.consecutivePasses != 0 then g.change (.consecutivePasses 0) else g).becomeActivated p
        name (some sourceId)
        (some (prop?.bind (·.activation) |>.getD ActivatedAbility.zemoBoastAbility))
        (abilityId := some abilityId)
        (sourceSnapshot := prop?.map (·.originalSnapshot))
        (sourceOriginal := prop?.map (·.original))
      if prop?.isSome && g.proposedSpell.isNone &&
          !(g.findObject? abilityId).any (·.zone == .stack) then
        return g
      return g.resumeAfterBecomeCast
  | .zemoBoastExile _, .decline =>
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
  | .zemoBoastExile _, _ => throw "Choose the cards to exile, or decline"
  | .teamworkCreatures need, .objects ids =>
    gPre.payTeamworkCreatures p need ids
  | .teamworkCreatures need, .decline =>
    if (gPre.proposedSpell.isNone || gPre.proposalCostPromptStillPayable p gPre.pending) &&
        ((gPre.creaturesControlledBy p).filter (fun c =>
          !c.status.tapped && gPre.power c > 0)).foldl
          (fun acc c => acc + gPre.power c) 0 ≥ (need : Int) then
      throw s!"You must tap creatures with total power {need} or more"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .teamworkCreatures _, _ => throw "Choose creatures to tap for teamwork"
  | .sacrificeArtifactOrCreature, .objects #[id] =>
    if gPre.proposedSpell.isSome && !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    let some sac := g.findObject? id | throw "no such object"
    if !g.canSacrificeAsCreatureOrArtifact p sourceId sac then
      throw s!"Can't sacrifice {g.name sac}"
    let forObject := g.proposedSpell.map (·.spellId) <|> some sourceId
    let spellPropId? :=
      g.proposedSpell.bind (fun pr => if pr.kind == .spell then some pr.spellId else none)
    let isResCastSac := g.proposedSpell.any (·.resolutionCast)
    let isTurnFaceUpSac := g.proposedSpell.any (fun pr => pr.kind == .turnFaceUp)
    let g := g.withProposalAction .costAction fun g =>
      let g := g.sacrificeToGraveyard sac
        s!"{(g.player p).name} sacrifices {g.name sac}"
        (cause := some (.costPayment .sacrifice p forObject))
      match spellPropId? with
      | some sid =>
        g.record (GameEvent.announced g.turnNumber sid (costs := #[.sacrifice sac.id])
          (cause := some (.costPayment .sacrifice p (some sid))))
      | none => g
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let clearPending : Array EngineChange := if paused then #[] else #[.pending .none]
    if let some prop := g.proposedSpell then
      if prop.needsDiscardCard then
        if !paused && (g.discardableHandIds prop.caster).isEmpty then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let nextP := Pending.resolutionChoice prop.caster (.payProposalCost prop.spellId .discardCard)
        let prompt := s!"{(g.player prop.caster).name} must discard a card"
        if paused then
          return (g.change (.consecutivePasses 0)).chainWork
            (.restorePending nextP (promptLog := some prompt))
        else
          let g := g.changes #[.pending nextP, .consecutivePasses 0]
          return g.logMsg prompt
    let g ←
      match g.proposedSpell with
      | some prop =>
        match prop.kind with
        | .turnFaceUp => pure (g.completeTurnFaceUp prop.caster prop.spellId)
        | .spell =>
          match g.findObject? prop.spellId with
          | some spellObj =>
            if !g.stillInGame prop.caster || spellObj.zone != .stack ||
                prop.maxCastManaValue?.any (fun maxMv => g.objectManaValue spellObj > maxMv) then
              g.reverseProposedSpell? (resumeContinuation := true)
            else
              let g := g.changes (clearPending ++ #[EngineChange.consecutivePasses 0])
              pure (g.becomeCast prop.caster spellObj (grantPriority := !isResCastSac))
          | none => g.reverseProposedSpell? (resumeContinuation := true)
        | .activatedAbility =>
          let g := g.changes (clearPending ++ #[EngineChange.consecutivePasses 0])
          pure (g.becomeActivated p prop.originalSnapshot.name prop.sourceId prop.activation
            (abilityId := some prop.spellId)
            (sourceSnapshot := some prop.originalSnapshot)
            (sourceOriginal := some prop.original))
      | none =>
        let g := g.changes (clearPending ++ #[EngineChange.proposedSpell none, EngineChange.consecutivePasses 0])
        match g.findObject? sourceId with
        | some srcObj => pure (g.becomeActivated p (g.name srcObj) (some sourceId))
        | none => pure g
    if isResCastSac then
      return if g.over then g.completeActiveResolutions else g
    else if isTurnFaceUpSac then
      return g
    else
      return g.resumeAfterBecomeCast
  | .sacrificeArtifactOrCreature, .decline =>
    if (gPre.proposedSpell.isNone || gPre.proposalCostPromptStillPayable p gPre.pending) &&
        !(gPre.sacrificeCreatureOrArtifactChoices p sourceId).isEmpty then
      throw "You must sacrifice an artifact or creature"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .sacrificeArtifactOrCreature, _ => throw "Choose an artifact or creature to sacrifice"
  | .discardCard, .discard id | .discardCard, .objects #[id] =>
    let some prop := gPre.proposedSpell | throw "No spell is waiting for an additional cost"
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    let isResCast := prop.resolutionCast
    let g ← g.withProposalActionM .costAction fun g => do
      let (g, _) ← g.discardPendingCard p p id
        (cause := some (.costPayment .discard p (some prop.spellId)))
      return g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.discard id])
        (cause := some (.costPayment .discard p (some prop.spellId))))
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    if prop.kind == .turnFaceUp then
      return g.completeTurnFaceUp prop.caster prop.spellId
    let some spellObj := g.findObject? prop.spellId |
      return (← g.reverseProposedSpell? (resumeContinuation := true))
    if !paused && (!g.stillInGame prop.caster || spellObj.zone != .stack ||
        prop.maxCastManaValue?.any (fun mx => g.objectManaValue spellObj > mx)) then
      return (← g.reverseProposedSpell? (resumeContinuation := true))
    let clearPending : Array EngineChange := if paused then #[] else #[.pending .none]
    let g := g.changes (clearPending ++ #[EngineChange.consecutivePasses 0])
    let g := g.becomeCast prop.caster spellObj (grantPriority := !isResCast)
    if g.pending != .none || g.afterRandom != .none || g.over then
      return g
    else if isResCast then
      return g.finishResolutionChoice
    else
      return g.resumeAfterBecomeCast
  | .discardCard, .decline =>
    if (gPre.proposedSpell.isNone || gPre.proposalCostPromptStillPayable p gPre.pending) &&
        !(gPre.discardableHandIds p).isEmpty then
      throw "You must discard a card"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .discardCard, _ => throw "Choose a card to discard"
  | .beholdQuality quality grantPriority, .objects #[id] =>
    let some prop := gPre.proposedSpell | throw "No spell is waiting for an additional cost"
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    let g ← g.commitProposedBehold prop quality id
    g.finishProposedSpellCosts .sneak grantPriority
  | .beholdQuality quality _, .decline =>
    if (gPre.proposedSpell.isNone || gPre.proposalCostPromptStillPayable p gPre.pending) &&
        !(gPre.beholdQualityCandidates p quality).isEmpty then
      throw s!"Choose a {quality} you control or reveal a {quality} card from your hand"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .beholdQuality quality _, _ =>
    throw s!"Choose a {quality} you control or reveal a {quality} card from your hand"

/-- Handle `ResolutionChoice.chooseBool`. -/
private def answerChooseBool (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId)
    (prompt : String) (cost? : Option CostSpec) (maxTimes : Nat)
    (kind : BoolChoiceKind) (sourceId : Option ObjectId) (guard : BoolChoiceGuard)
    (answer : ChoiceAnswer) : Except String Game := do
  let declinePath (g : Game) : Except String Game := do
    let g := match guard.declineLog? with | some msg => g.logMsg msg | none => g
    match kind with
    | .interp isUnlessPays counterSpellId? =>
      let g :=
        if guard.declineLog?.isNone then
          if isUnlessPays then g.logMsg s!"{(g.player p).name} does not pay"
          else g.logMsg s!"{(g.player p).name} declines"
        else g
      let hasInterpFrame := g.topInterp?.any fun st =>
        match st.stack.back? with
        | some (.onBoolChoice ..) | some (.afterOptionalCost ..)
        | some (.unlessPays ..) | some (.collectPlayersChoice ..)
        | some (.afterSplitPilePick ..) | some (.afterMayTransform ..) => true
        | _ => false
      let g :=
        if hasInterpFrame then g.deliverBoolChoice false 0
        else
          match counterSpellId? with
          | some sid => g.counterStackSpell sid
          | none => g
      return g.finishResolutionChoice
    | .maySearch _ declineSpec? sKind searchZones =>
      match declineSpec? with
      | some ds =>
        let zoneWord := if searchZones.contains .hand then "hand" else "graveyard"
        if ds.candidates.isEmpty then
          let msg :=
            if zoneWord == "graveyard" then s!"{(g.player p).name} finds no {searchNoun sKind}"
            else s!"{(g.player p).name} doesn't search their library"
          return (g.logMsg msg).finishResolutionChoice
        else
          return (g.change (.pending (.resolutionChoice p (.chooseObjects ds)))).logMsg
            s!"{(g.player p).name} searches their {zoneWord} for {sKind}"
      | none =>
        return (g.logMsg s!"{(g.player p).name} doesn't search their library").finishResolutionChoice
    | .beginOnBattlefield ids =>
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
    | .exploreGraveyard cardId _ =>
      let cName := (g.findObject? cardId).map g.name |>.getD "the revealed card"
      return (g.logMsg s!"{(g.player p).name} leaves {cName} on top of their library").finishResolutionChoice
    | .riddlesChoosePile controller faceUp faceDown =>
      return (g.applyRiddlesPiles controller faceUp faceDown true (alreadyRevealed := true)).finishResolutionChoice
  let acceptPath (g : Game) (times : Nat) : Except String Game := do
    if times == 0 then return (← declinePath g)
    if times > maxTimes then throw s!"Pay at most {maxTimes} times"
    let (g, costOk, chainedPicks) : Game × Bool × Array CostPick ←
      match cost? with
      | none =>
        let allLive := guard.liveOnBattlefield.all fun id =>
          (g.findObject? id).any (·.isOnBattlefield)
        pure (g, allLive, #[])
      | some cost =>
        match cost.items.toList with
        | [.mana mc] =>
          let total := repeatManaCost mc times
          if !(g.player p).manaPool.canPay total then
            throw s!"{(g.player p).name} cannot pay {total}; add mana first"
          let g ← g.payCost p total (forObject := resolvingForObj <|> sourceId)
          let g := g.logMsg s!"{(g.player p).name} pays {total}"
          pure (g, true, #[])
        | [.tapSelf] =>
          match (guard.untappedSource? <|> sourceId).bind g.findObject? with
          | some o =>
            if o.isOnBattlefield && !o.status.tapped then
              pure (g.becomeTapped o, true, #[])
            else throw s!"{g.name o} can't be tapped"
          | none => throw "The source is gone"
        | [.removeCounters _ (some ck) .self] =>
          match ((guard.counterOnSource?.map Prod.fst) <|> sourceId).bind g.findObject? with
          | some o =>
            if o.isOnBattlefield && o.status.counterCount ck > 0 then
              let oName := g.name o
              let g := (g.recordRemoveCounters o.id ck 1 (byPlayer := some p)).logMsg
                s!"A {ck.oracleName} counter is removed from {oName}"
              pure (g, true, #[])
            else pure (g, false, #[])
          | none => pure (g, false, #[])
        | [.payLife amtExpr] =>
          let n := (EvalExpr.evalValue g { controller := p, sourceId } amtExpr).toNat * times
          let forObj :=
            if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
            else g.resolvingAbility <|> g.resolvingSpell
          let g ← g.payLifeCost p n (forObject := forObj)
          pure (g, true, #[])
        | .exile _ .stack .self :: _ =>
          let spellId? := g.resolvingSpell <|> sourceId
          let onStack := spellId?.any fun sid =>
            (g.findObject? sid).any (fun o => o.zone == .stack && !o.isCopy)
          let approaches := g.graveyardCardsNamed p "Sphinx's Approach"
          let toExile : Array ObjectId :=
            match spellId? with
            | some sid =>
              if onStack then #[sid] ++ approaches.extract 0 4
              else approaches.extract 0 5
            | none => approaches.extract 0 5
          if toExile.size < 5 then
            pure (g.logMsg "There aren't five cards named Sphinx's Approach to exile", false, #[])
          else
            let g := g.withBatch none fun g => g.exileCardsLoop toExile
            let exileLog := s!"{(g.player p).name} exiles five cards named Sphinx's Approach"
            let g := if g.sbaPaused then g.chainWork (.logMessage exileLog) else g.logMsg exileLog
            pure (g, true, #[])
        | _ =>
          let some (direct, basePicks) := splitResolutionNonManaCost cost
            | throw s!"{(g.player p).name} cannot pay {cost.toNotation}"
          let totalMana := repeatManaCost cost.mana times
          if cost.mana.includesManaPayment && !(g.player p).manaPool.canPay totalMana then
            throw s!"{(g.player p).name} cannot pay {totalMana}; add mana first"
          if !g.canPayResolutionNonManaCost p cost sourceId guard times then
            throw s!"{(g.player p).name} cannot pay {cost.toNotation}"
          let mut g := g
          if cost.mana.includesManaPayment then
            g ← g.payCost p totalMana (forObject := resolvingForObj <|> sourceId)
            g := g.logMsg s!"{(g.player p).name} pays {totalMana}"
          for item in direct do
            match item with
            | .tapSelf =>
              match (guard.untappedSource? <|> sourceId).bind g.findObject? with
              | some o =>
                if o.isOnBattlefield && !o.status.tapped then
                  g := g.becomeTapped o
                else throw s!"{g.name o} can't be tapped"
              | none => throw "The source is gone"
            | .payLife amtExpr =>
              let n := (EvalExpr.evalValue g { controller := p, sourceId } amtExpr).toNat * times
              let forObj :=
                if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
                else g.resolvingAbility <|> g.resolvingSpell
              g ← g.payLifeCost p n (forObject := forObj)
            | .removeCounters cnt (some ck) .self =>
              let n : Nat :=
                (match cnt with
                 | .count v => max 1 (EvalExpr.evalValue g { controller := p, sourceId } v).toNat
                 | _ => 1) * times
              match ((guard.counterOnSource?.map Prod.fst) <|> sourceId).bind g.findObject? with
              | some o =>
                if o.isOnBattlefield && o.status.counterCount ck ≥ n then
                  let oName := g.name o
                  g := (g.recordRemoveCounters o.id ck n (byPlayer := some p)).logMsg
                    s!"{ck.countersPhrase n} removed from {oName}"
                else throw s!"{g.name o} doesn't have enough {ck.oracleName} counters"
              | none => throw "The source is gone"
            | _ => throw s!"{(g.player p).name} cannot pay {cost.toNotation}"
          let allPicks :=
            if times == 1 then basePicks
            else (List.replicate times basePicks.toList).flatten.toArray
          pure (g, true, allPicks)
    let g :=
      if costOk then
        match guard.optionalOnceSource? with
        | some sid => g.record (GameEvent.optionalOnceActed g.turnNumber p sid)
        | none => g
      else g
    if costOk && !chainedPicks.isEmpty then
      let firstPick := chainedPicks[0]!
      let restPicks := chainedPicks.extract 1 chainedPicks.size
      let nextChoice := mkChainedCostPickChoice g p firstPick sourceId restPicks times
      if g.pending != .none then
        return g.chainWork (.restorePending (.resolutionChoice p nextChoice) none #[])
      else
        return g.beginResolutionChoice p nextChoice
          s!"{(g.player p).name} chooses what to {firstPick.phrase}"
    match kind with
    | .interp .. =>
      let g := g.deliverBoolChoice costOk (if costOk then times else 0)
      return g.finishResolutionChoice
    | .maySearch searchSpec _ sKind _ =>
      if searchSpec.candidates.isEmpty && (g.player p).library.isEmpty then
        match searchSpec.action with
        | .finishSearch dest after k _ shuffles =>
          return (g.finishLibrarySearch p #[] dest after k (noneEligible := true) (shufflesLibrary := shuffles)).finishResolutionChoice
        | _ => return g.finishResolutionChoice
      else
        return (g.change (.pending (.resolutionChoice p (.chooseObjects searchSpec)))).logMsg
          s!"{(g.player p).name} searches for {sKind}"
    | .beginOnBattlefield ids =>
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
              let g := g.chainWork (.finishBeginOnBattlefield id rest)
              return if wasAwaiting then g else g.finishResolutionChoice
            else
              let g := g.finishBeginOnBattlefield id rest
              return if wasAwaiting then g else g.finishResolutionChoice
        | none =>
          let g := g.continueOpeningBegin rest
          return if wasAwaiting then g else g.finishResolutionChoice
      | none =>
        let g := g.continueOpeningBegin rest
        return if wasAwaiting then g else g.finishResolutionChoice
    | .exploreGraveyard cardId cause? =>
      let pl := g.player p
      if pl.library.back? == some cardId then
        let card? := g.findObject? cardId
        let cName := card?.map g.name |>.getD "the revealed card"
        let destOwner := card?.map (·.owner) |>.getD p
        let destDesc :=
          if destOwner == p then "their graveyard"
          else s!"{(g.player destOwner).name}'s graveyard"
        let msg := s!"{pl.name} puts {cName} into {destDesc}"
        let (g, _) := g.move cardId (.graveyard destOwner) none (cause := cause?)
        if let .chooseReplacement .. := g.pending then
          return (g.chainWork
            (.finishPostStep (.logDiscardIfInGraveyard cardId destOwner msg))).finishResolutionChoice
        else
          let g :=
            if (g.followMovedToZone? cardId (· == .graveyard destOwner)).isSome then g.logMsg msg
            else g
          return g.finishResolutionChoice
      else
        return g.finishResolutionChoice
    | .riddlesChoosePile controller faceUp faceDown =>
      return (g.applyRiddlesPiles controller faceUp faceDown false (alreadyRevealed := true)).finishResolutionChoice
  match answer with
  | .accept => acceptPath g 1
  | .decline => declinePath g
  | .mode n =>
    if maxTimes > 1 || cost?.isSome then acceptPath g n
    else throw s!"Answer accept or decline ({prompt})"
  | _ =>
    if maxTimes > 1 then throw "Pay (accept, or a number of times), or decline"
    else throw s!"Answer accept or decline ({prompt})"

/-- Handle `ResolutionChoice.chooseObjects`. -/
private def answerChooseObjects (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId)
    (spec : ObjectChoiceSpec) (answer : ChoiceAnswer) : Except String Game := do
  -- 1. Discard chain (single-card step-by-step via `.discard` / `.objects #[id]`, batch via `.objects`, thirst decline).
  if let .discardChain remaining recruit drawAfter logSuffix := spec.action then
    let hand := g.discardableHandIds p
    let singleDiscardStep (id : ObjectId) : Except String Game := do
      let (g, card) ← g.discardPendingCard p p id (logSuffix := logSuffix)
      if recruit then
        let g :=
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishRecruitDiscard p (g.isLand card))
          else
            g.finishRecruitDiscard p (g.isLand card)
        return g.finishResolutionChoice
      else if drawAfter > 0 then
        let g :=
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep (.drawCardsPlayer p drawAfter none))
          else
            g.draw p drawAfter
        return g.finishResolutionChoice
      else
        return (g.finishChooseDiscardCard p card remaining).finishResolutionChoice
    let declineDiscardChain (g : Game) : Except String Game := do
      let canDecline :=
        hand.isEmpty ||
          match spec.policy with
          | .range minC _ cd _ => cd || minC == 0
          | .costPick _ _ cd => cd
          | .discardOrType .. => false
      if !canDecline then throw "Choose a card to discard"
      if hand.isEmpty && drawAfter > 0 && (match spec.policy with | .range minC _ _ _ => minC > 0 | _ => false) then
        return (g.draw p drawAfter).finishResolutionChoice
      if !recruit && drawAfter == 0 && (g.pendingDiscardsLeft > 0 || !remaining.isEmpty) then
        let perPlayer := max 1 g.discardCountPerPlayer
        let g := g.changes #[.pendingDiscardsLeft 0, .discardCountPerPlayer 0]
        return (if remaining.isEmpty then g.closeCurrentDiscardBatch else g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)).finishResolutionChoice
      let g := if drawAfter > 0 then g.logMsg s!"{(g.player p).name} declines to discard" else g
      return g.finishResolutionChoice
    match answer with
    | .discard id => return (← singleDiscardStep id)
    | .objects #[] =>
      if g.thirstDiscardsLeft == 0 then
        return (← declineDiscardChain g)
      else if hand.isEmpty then
        let g := g.change (.thirstDiscardsLeft 0)
        let perPlayer := max 1 g.discardCountPerPlayer
        let g :=
          if remaining.isEmpty then g.closeCurrentDiscardBatch
          else g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)
        return g.finishResolutionChoice
      else
        match spec.policy with
        | .discardOrType count escapeType =>
          throw s!"Discard a {escapeType.oracleWord} card or {Nat.min count hand.size} card(s)"
        | _ => throw "Choose a card to discard"
    | .objects #[id] =>
      let singleStep :=
        recruit || drawAfter > 0 || g.pendingDiscardsLeft > 1 || g.thirstDiscardsLeft > 0 ||
          (match spec.policy with | .range _ maxC _ _ => maxC <= 1 | .discardOrType .. => true | _ => false)
      if singleStep then return (← singleDiscardStep id)
      else throw "Choose the required cards to discard"
    | .objects ids =>
      if ids.toList.eraseDups.length != ids.size || !ids.all (hand.contains ·) then
        throw "Choose distinct cards from your hand"
      match spec.policy with
      | .discardOrType count escapeType =>
        let escapeOk := ids.size == 1 && (g.findObject? ids[0]!).any (g.hasType · escapeType)
        let fullOk := ids.size == Nat.min count hand.size
        if !escapeOk && !fullOk then
          throw s!"Discard a {escapeType.oracleWord} card or {Nat.min count hand.size} card(s)"
        let g := g.withBatch none fun g => g.discardHandIdsLoop p ids (logEach := true)
        let g := g.change (.thirstDiscardsLeft 0)
        let perPlayer := max 1 g.discardCountPerPlayer
        let g :=
          if remaining.isEmpty then
            if let .chooseReplacement .. := g.pending then
              g.chainWork (.finishPostStep .closeDiscardBatchStep)
            else g.closeCurrentDiscardBatch
          else if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep (.continueAfterDiscardStep remaining false perPlayer))
          else
            g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)
        return g.finishResolutionChoice
      | .range minC maxC _ _ =>
        let lo := Nat.min minC hand.size
        let hi := Nat.min maxC hand.size
        if ids.size < lo || ids.size > hi then
          throw s!"Choose {lo} card(s) to discard"
        let g := g.withBatch none fun g => g.discardHandIdsLoop p ids (logEach := true)
        let g := g.change (.pendingDiscardsLeft 0)
        let perPlayer := max 1 g.discardCountPerPlayer
        let g :=
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep (.continueAfterDiscardStep remaining false perPlayer))
          else
            g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)
        return g.finishResolutionChoice
      | _ => throw "Choose a card to discard"
    | .decline =>
      if g.thirstDiscardsLeft > 0 then
        let n := g.thirstDiscardsLeft
        let perPlayer := if n > 1 then n else 0
        let tyWord := g.thirstDiscardType.oracleWord
        let art :=
          match tyWord.toList[0]? with
          | some 'a' | some 'e' | some 'i' | some 'o' | some 'u' => "an"
          | _ => "a"
        let g := g.changes #[
          .thirstDiscardsLeft 0,
          .discardCountPerPlayer perPlayer,
          .pendingDiscardsLeft perPlayer]
        let g := g.logMsg
          s!"{(g.player p).name} declines to discard {art} {tyWord} card; {(g.player p).name} must discard {n} card(s)"
        if hand.isEmpty then
          return (g.continueAfterDiscard (#[p] ++ remaining) (samePlayer := true) (count := max 1 n)).finishResolutionChoice
        else
          let nReq := Nat.min n hand.size
          let nextSpec : ObjectChoiceSpec :=
            { spec with candidates := hand, policy := .range nReq nReq false }
          return g.change (.pending (.resolutionChoice p (.chooseObjects nextSpec)))
      else
        return (← declineDiscardChain g)
    | _ => throw "Choose a card to discard"

  -- 2. Normalize `.discard id` to `.objects #[id]` for all other object-choice actions.
  let answer : ChoiceAnswer :=
    match answer with
    | .discard id => .objects #[id]
    | other => other

  -- 3. Optional cost pick (`payPickThen`).
  if let .payPickThen pick next sourceId restPicks paidTimes := spec.action then
    let canDecline :=
      match spec.policy with
      | .costPick _ _ cd => cd
      | _ => true
    match answer with
    | .objects ids =>
      let abId := resolvingForObj <|> sourceId
      if let .custom (.removeCounters _ none _) := pick then
        g.validateRemoveCountersPick p sourceId pick none ids
        match resolveCostCounterKinds g ids #[] with
        | .inl (tid, kinds, remIds, acc) =>
          return g.change (.pending (.resolutionChoice p
            (.chooseOption (.counterKind tid kinds remIds acc pick sourceId (some next) restPicks paidTimes canDecline))))
        | .inr finalChosen =>
          return (← finishPayPickThen g p abId sourceId pick
            (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) next restPicks paidTimes)
      return (← finishPayPickThen g p abId sourceId pick ids #[] next restPicks paidTimes)
    | .decline =>
      if !canDecline && g.costPicksPayable p sourceId #[pick] then
        throw s!"You must {pick.phrase}"
      let g := g.deliverBoolChoice false 0
      return g.finishResolutionChoice
    | _ =>
      throw (if canDecline then s!"Choose what to {pick.phrase}, or decline"
        else s!"Choose what to {pick.phrase}")

  -- 4. Token copy tied object (accepts both `.objects #[oid]` and `.mode idx`).
  if let .createTokenCopy mods count tapped attacking attackingTarget extraCounters cause sourceId attackTargetOptions := spec.action then
    match answer with
    | .decline =>
      if spec.candidates.isEmpty then return g.finishResolutionChoice
      else throw "Choose one of the tied objects to copy"
    | ans =>
      let chosen? : Option ObjectId :=
        match ans with
        | .objects #[oid] => if spec.candidates.contains oid then some oid else none
        | .mode idx => spec.candidates[idx]?
        | _ => none
      let some oid := chosen? | throw "Choose one of the tied objects to copy"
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

  -- 5. Revealed-hand discard (`discardFromRevealedHand`).
  if let .discardFromRevealedHand victim permanentOnly := spec.action then
    let cands := g.revealedHandChoices victim permanentOnly
    match answer with
    | .objects #[id] =>
      if !cands.contains id then throw "That card can't be chosen"
      return (g.discardFromHand victim id (chooser := some p)).finishResolutionChoice
    | .decline =>
      if cands.isEmpty then return g.finishResolutionChoice
      else throw "Choose one card from the revealed hand"
    | _ => throw "Choose one card from the revealed hand"

  -- 6. General range-validated `chooseObjects`.
  let live := g.liveObjectCandidates p spec
  let (minCount, maxCount, canDecline, distinctNames) : Nat × Nat × Bool × Bool :=
    match spec.policy with
    | .range lo hi cd dn => (lo, hi, cd, dn)
    | .discardOrType n _ => (n, n, false, false)
    | .costPick pick _ cd => (pick.count, pick.count, cd, false)
  let effMin := Nat.min minCount live.size
  match answer with
  | .decline =>
    if !canDecline && effMin > 0 then
      match spec.action with
      | .sacrificeOne _ => throw "Not time to decline"
      | _ => throw s!"Choose at least {effMin} ({spec.prompt})"
    match spec.action with
    | .resumeInterp =>
      let g := match spec.declineLog? with | some msg => g.logMsg msg | none => g
      return (g.deliverObjectsChoice #[]).finishResolutionChoice
    | .finishSearch dest after kind noneEligible shufflesLibrary =>
      return (g.finishLibrarySearch p #[] dest after kind (noneEligible := noneEligible) (shufflesLibrary := shufflesLibrary)).finishResolutionChoice
    | .toHand | .creaturesToBattlefield | .landsTappedGainLife _
    | .keepDestroyRest | .amassArmy .. | .putCounters .. =>
      let cause := g.stashedCause.orElse (fun _ => spec.candidates[0]?.bind g.lastMoveCauseOf?)
      let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
      return (g.finishChooseCards p #[] spec.action (cause := cause)).finishResolutionChoice
    | .riddlesSplit looked =>
      return (g.continueRiddlesSplit p #[] looked).finishResolutionChoice
    | .attachEquipment .. =>
      return (g.logMsg s!"{(g.player p).name} declines to attach Equipment").finishResolutionChoice
    | .putFromHand _ isArtifact =>
      let g :=
        if isArtifact then
          g.logMsg s!"{(g.player p).name} declines to put an artifact onto the battlefield"
        else g
      return g.finishResolutionChoice
    | .extrapolatePick _ | .sacrificeOne _ =>
      return g.finishResolutionChoice
    | .discardChain .. | .discardFromRevealedHand .. | .createTokenCopy .. | .payPickThen .. =>
      return g.finishResolutionChoice
  | .objects ids =>
    if ids.toList.eraseDups.length != ids.size then
      throw "Choose each card only once"
    if ids.size > maxCount then
      throw s!"Choose at most {maxCount} card(s)"
    if ids.size < effMin then
      throw s!"Choose at least {effMin} ({spec.prompt})"
    if !ids.all (spec.candidates.contains ·) then
      match spec.action, ids.find? (!spec.candidates.contains ·) with
      | .sacrificeOne _, some badId =>
        let nm := ((g.findObject? badId).map g.name).getD "that object"
        throw s!"Can't sacrifice {nm}"
      | .attachEquipment _ _ false, some badId =>
        let nm := ((g.findObject? badId).map g.name).getD "that object"
        throw s!"{nm} is not an Equipment you control"
      | _, _ => throw "That object can't be chosen"
    if let some zk := spec.liveZone? then
      for id in ids do
        let some o := g.findObject? id | throw "no such object"
        let ok :=
          match zk with
          | .battlefield => o.isOnBattlefield && (!spec.requireUntapped || !o.status.tapped)
          | .hand => o.zone == Zone.hand p && isDiscardableCard o
          | .outside => o.zone == Zone.outside p
          | _ => o.zone.kind == zk
        if !ok then throw s!"{g.name o} can't be chosen"
    if distinctNames then
      let names := ids.filterMap (fun id => (g.findObject? id).map g.name)
      if names.toList.eraseDups.length != names.size then
        throw "Choose cards with different names"
    match spec.action with
    | .resumeInterp =>
      return (g.deliverObjectsChoice ids).finishResolutionChoice
    | .finishSearch dest after kind noneEligible shufflesLibrary =>
      return (g.finishLibrarySearch p ids dest after kind (noneEligible := noneEligible) (shufflesLibrary := shufflesLibrary)).finishResolutionChoice
    | .toHand | .creaturesToBattlefield | .landsTappedGainLife _
    | .keepDestroyRest | .amassArmy .. | .putCounters .. =>
      let cause := g.stashedCause.orElse (fun _ => spec.candidates[0]?.bind g.lastMoveCauseOf?)
      let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
      return (g.finishChooseCards p ids spec.action (cause := cause)).finishResolutionChoice
    | .sacrificeOne logSuffix =>
      match ids[0]? with
      | none => return g.finishResolutionChoice
      | some id =>
        let some o := g.findObject? id | throw "no such object"
        if !o.isOnBattlefield || !g.controlledBy o p then
          throw s!"Can't sacrifice {g.name o}"
        return (g.sacrificeToGraveyard o s!"{(g.player p).name} sacrifices {g.name o}{logSuffix}").finishResolutionChoice
    | .extrapolatePick revealer =>
      match ids[0]? with
      | none => return g.finishResolutionChoice
      | some id =>
        let some o := g.findObject? id | throw "no such object"
        let name := g.name o
        let (g, _) := g.move id (.hand revealer) none
        let g :=
          if g.sbaPaused then
            g.chainWork (.finishPostStep (.logPutsIntoHand revealer id name))
          else if (g.followMovedToZone? id (· == Zone.hand revealer)).isSome then
            g.logMsg s!"{(g.player revealer).name} puts {name} into their hand"
          else g
        return g.finishResolutionChoice
    | .riddlesSplit looked =>
      let faceDown := looked.filter (!ids.contains ·)
      return (g.continueRiddlesSplit p ids faceDown).finishResolutionChoice
    | .attachEquipment hostId _ anyNumber =>
      if ids.isEmpty then
        return (g.logMsg s!"{(g.player p).name} declines to attach Equipment").finishResolutionChoice
      let some host := g.findObject? hostId | return g.finishResolutionChoice
      if !host.isOnBattlefield then return g.finishResolutionChoice
      if !anyNumber then
        match ids[0]? with
        | none => return g.finishResolutionChoice
        | some id =>
          let some eq := g.findObject? id | throw "no such object"
          if !eq.isOnBattlefield || !g.controlledBy eq p || !g.isEquipment eq ||
              eq.attachedTo == some hostId || !g.canAttachEquipmentTo eq host then
            throw s!"Can't attach {g.name eq}"
          return (g.attachSourceTo eq host).finishResolutionChoice
      else
        let g := g.withBatch none fun g => Id.run do
          let mut g := g
          for id in ids do
            match g.findObject? id, g.findObject? hostId with
            | some eq, some h =>
              if eq.attachedTo != some hostId && g.canAttachEquipmentTo eq h then
                g := g.attachSourceTo eq h
            | _, _ => pure ()
          return g
        return g.finishResolutionChoice
    | .putFromHand tapped isArtifact =>
      match ids[0]? with
      | none =>
        let g :=
          if isArtifact then
            g.logMsg s!"{(g.player p).name} declines to put an artifact onto the battlefield"
          else g
        return g.finishResolutionChoice
      | some id =>
        let some o := g.findObject? id | throw "no such object"
        if !isDiscardableCard o || o.zone != Zone.hand p then
          throw s!"{g.name o} is not in your hand"
        if isArtifact && !g.isArtifact o then
          throw s!"{g.name o} is not an artifact card"
        let isLand := g.isLand o
        let name := g.name o
        let effCause? : Option EventCause :=
          g.topInterp?.bind fun st =>
            if st.ctx.oneShotEffectId.raw != 0 then
              some (.oneShotEffect (some st.ctx.oneShotEffectId) st.ctx.sourceId (some st.ctx.controller))
            else none
        let (g, newId) := g.putOntoBattlefield id p (tapped := tapped) (cause := effCause?)
        let artLog? : Option String :=
          if isArtifact then some s!"{(g.player p).name} puts {name} onto the battlefield" else none
        let g :=
          if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
            g.chainWork (.finishPostStep (.enteredBattlefieldSilent id (isLand && !isArtifact) artLog?))
          else
            match g.followMovedToZone? id (· == Zone.battlefield) with
            | some entered =>
              let g := match artLog? with | some msg => g.logMsg msg | none => g
              if isLand && !isArtifact then g.afterLandEnters entered
              else g.afterPermanentEnters entered
            | none =>
              let _ := newId
              g
        return g.finishResolutionChoice
    | .discardChain .. | .discardFromRevealedHand .. | .createTokenCopy .. | .payPickThen .. =>
      return g.finishResolutionChoice
  | _ => throw s!"Choose objects ({spec.prompt})"

/-- Handle `ResolutionChoice.chooseOption`. -/
private def answerChooseOption (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId)
    (kind : OptionChoiceKind) (answer : ChoiceAnswer) : Except String Game := do
  match kind with
  | .mode target available _ =>
    match target with
    | .interp isLibrary _ cardId? recordDilemma _ _ =>
      let idx? : Option Nat :=
        match answer with
        | .mode i => some i
        | .accept => if isLibrary then some 0 else none
        | .decline => if isLibrary then some 1 else none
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
          | some (.chooseBranch ..) | some (.afterLibraryTopBottom ..) => true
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
                  g.logMsg s!"{(g.player o.owner).name} puts {g.name o} on {side} of their library"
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
          match combineTriggerModes (modes.map (fun m => g.expandEachOpponentEffect p m (some obj.id) (sourceId := obj.sourceId))) sorted with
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
        let g := g.logMsg s!"{(g.player p).name} chooses mode {idx + 1} ({e.toNotation})"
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
        if chosen.size ≥ minTotal then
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
        let g := g.logMsg s!"{(g.player p).name} chooses mode {idx + 1}"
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
  | .subtype types mustBeInList _ =>
    match answer with
    | .mode idx =>
      let some sub := types[idx]? | throw "No such creature type"
      let g := g.logMsg s!"{(g.player p).name} chooses {sub}"
      match g.deliverStepOutcomeToInterp? { chosenSubtype? := some sub, succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none =>
        if mustBeInList then return (g.returnCreaturesNotOfType sub).finishResolutionChoice
        else
          let n := ((g.creaturesControlledBy p).filter (fun o => g.hasSubtype o sub)).size
          return (g.createTreasureTokens p n).finishResolutionChoice
    | .name t =>
      let some sub := CardSubtype.ofOracle? t |
        throw (if mustBeInList then "Choose an existing creature type" else "Choose a creature type")
      if mustBeInList && !types.contains sub then throw "Choose an existing creature type"
      let g := g.logMsg s!"{(g.player p).name} chooses {sub}"
      match g.deliverStepOutcomeToInterp? { chosenSubtype? := some sub, succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none =>
        if mustBeInList then return (g.returnCreaturesNotOfType sub).finishResolutionChoice
        else
          let n := ((g.creaturesControlledBy p).filter (fun o => g.hasSubtype o sub)).size
          return (g.createTreasureTokens p n).finishResolutionChoice
    | .decline =>
      if types.isEmpty then return g.finishResolutionChoice
      else throw "Choose a creature type"
    | _ => throw "Choose a creature type"
  | .parity _ =>
    match answer with
    | .mode m =>
      if m > 1 then throw "Choose 0 for even or 1 for odd"
      let g := g.logMsg s!"{(g.player p).name} chooses {if m == 0 then "even" else "odd"}"
      match g.deliverStepOutcomeToInterp? { chosenParity? := some (m == 1), succeeded := true } with
      | some g' => return g'.finishResolutionChoice
      | none => return g.finishResolutionChoice
    | _ => throw "Choose even (0) or odd (1)"
  | .keyword id options _ =>
    match answer with
    | .mode idx =>
      let some kw := options[idx]? | throw "No such choice"
      match g.findObject? id with
      | some o =>
        if o.isOnBattlefield then
          let g := g.logMsg s!"{(g.player p).name} chooses {ToOracle.toOracle {} kw}"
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
      let units : Array ManaUnit := Array.replicate perPick
        { mana := mt, source := src?, restriction := restriction?,
          riders := addSpec.riders, keepUntilEndOfTurn := addSpec.dontLoseUntilEot }
      let g := g.addManaUnits p units (cause := addSpec.cause?)
      let suffix := match restriction? with | some u => s!" ({u.label})" | none => ""
      let manaSym := String.intercalate "" (List.replicate perPick (toString mt))
      let g := g.logMsg s!"{(g.player p).name} adds {manaSym}{suffix}"
      let g :=
        if manaLeft == 1 && addSpec.damageYou > 0 then
          g.dealDamageToPlayer p addSpec.damageYou
            (source := src?.bind g.damageSourceById?) (cause := addSpec.cause?)
        else g
      if manaLeft > 1 then
        return g.change (.pending (.resolutionChoice p
          (.chooseOption (.color (manaLeft - 1) restriction? prompt addSpec))))
      return g.finishResolutionChoice
    else
      match answer with
      | .mode idx =>
        let some col := Color.all[idx]? | throw "Choose white, blue, black, red, or green (0-4)"
        let g := g.logMsg s!"{(g.player p).name} chooses {col.englishName}"
        match g.deliverStepOutcomeToInterp? { chosenColor? := some col, succeeded := true } with
        | some g' => return g'.finishResolutionChoice
        | none => return g.finishResolutionChoice
      | .name s =>
        let low := s.trimAscii.toString.toLower
        let some col := Color.all.find? (fun c => c.englishName.toLower == low) | throw "Choose a color"
        let g := g.logMsg s!"{(g.player p).name} chooses {col.englishName}"
        match g.deliverStepOutcomeToInterp? { chosenColor? := some col, succeeded := true } with
        | some g' => return g'.finishResolutionChoice
        | none => return g.finishResolutionChoice
      | _ => throw "Choose a color (mode 0-4 or color name)"
  | .counterKind tid kinds remIds chosen pick sourceId? nextInstr? restPicks paidTimes canDecline =>
    match answer with
    | .mode idx =>
      let some k := kinds[idx]? | throw "Choose a counter kind to remove"
      let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
      let some o := g.findObject? tid | throw "no such object"
      if o.status.counterCount k ≤ usedK then
        throw s!"{g.name o} doesn't have {k.countersPhrase (usedK + 1)} to remove"
      let chosen' := chosen.push (tid, k)
      match resolveCostCounterKinds g remIds chosen' with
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
              | some idx => acc.set! idx (k, acc[idx]!.2 + 1)
              | none => acc.push (k, 1)) #[]
          g.withBatch (some cause) fun g =>
            if removals.size == 1 then
              g.recordRemoveCounters targetId removals[0]!.1 removals[0]!.2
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
            if remKinds'.size == 1 then
              Array.replicate (min (lo - chosen'.size) (remCount chosen' remKinds'[0]!)) remKinds'[0]!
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
  | .attackTarget remaining optional cause =>
    let nextChoice (g : Game) (rest : Array ObjectId) : Game :=
      let liveRest := rest.filter fun id =>
        (g.findObject? id).any (fun o => o.isOnBattlefield && o.status.attacking && !(g.legalReselectAttackTargets o).isEmpty)
      match liveRest[0]? with
      | some nextId =>
        let nm := ((g.findObject? nextId).map g.name).getD "the attacking creature"
        (g.change (.pending (.resolutionChoice p (.chooseOption (.attackTarget liveRest optional cause))))).logMsg
          s!"{(g.player p).name} may reselect what {nm} is attacking"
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
          | .player pid => (g.player pid).name
          | .planeswalker pid | .battle pid => ((g.findObject? pid).map g.name).getD "that permanent"
        let snap := { g.snapshot o with attacking := true, attackingTarget := some tgt }
        let g := g.record (GameEvent.becameAttacking g.turnNumber snap tgt (cause := effCause))
          |>.logMsg s!"{g.name o} is now attacking {who}"
        return nextChoice g rest

/-- Answer a pending `Pending.resolutionChoice` for player `p`. -/
def answerResolutionChoice (g : Game) (p : PlayerId) (answer : ChoiceAnswer) : Except String Game := do
  let .resolutionChoice q choice := g.pending | throw "Nothing to choose now"
  if p != q then
    match choice with
    | .chooseObjects { action := .attachEquipment .., .. } =>
      throw s!"Only {(g.player q).name} may attach Equipment"
    | .chooseBool .. =>
      throw s!"Only {(g.player q).name} may accept or decline"
    | _ => throw s!"Only {(g.player q).name} may choose"
  g.withFreshTaskScopeM fun g => do
  let gPre := g
  let g := g.change (.pending .none)
  let resolvingForObj :=
    g.resolvingAbility <|>
      g.resolvingSpell <|>
      (g.currentResolvingContext?.bind Prod.fst)
  match choice with
  -- 1. chooseBool
  | .chooseBool prompt cost? maxTimes _ kind sourceId guard =>
    answerChooseBool g p resolvingForObj prompt cost? maxTimes kind sourceId guard answer
  -- 2. chooseObjects
  | .chooseObjects spec =>
    answerChooseObjects g p resolvingForObj spec answer
  -- 3. orderObjects
  | .orderObjects ids dest _ onTop =>
    let topOwner := match dest with | .library q => q | _ => p
    match answer with
    | .objects ordered =>
      if ordered.size != ids.size || ordered.toList.eraseDups.length != ordered.size ||
          !ordered.all (ids.contains ·) then
        throw (if onTop then "Put every card on top of your library in the order you choose (last listed on top)"
          else "Put every remaining card on the bottom, in the order you choose")
      if onTop then
        return (g.putIdsOnTop topOwner ordered).finishResolutionChoice
      let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
      let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
      return (g.moveIdsInOrder ordered dest (cause := cause)
        (log := s!"{(g.player p).name} puts the rest on the bottom of their library in the chosen order")).finishResolutionChoice
    | .decline =>
      if onTop then
        return (g.putIdsOnTop topOwner ids).finishResolutionChoice
      let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
      let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
      return (g.moveIdsInOrder ids dest (cause := cause)
        (log := s!"{(g.player p).name} puts the rest on the bottom of their library in the chosen order")).finishResolutionChoice
    | _ =>
      throw (if onTop then "Choose the order for the top of your library"
        else "Choose the order for the bottom of your library")
  -- 4. chooseOption
  | .chooseOption kind =>
    answerChooseOption g p resolvingForObj kind answer
  -- 5. castDuringResolution
  | .castDuringResolution spec =>
    match answer with
    | .decline =>
      match spec.cleanup with
      | .bottomExiledRandom owner others =>
        match spec.eligible[0]? with
        | some cardId =>
          let cause := g.lastMoveCauseOf? cardId
          return (g.requestOrderInto (others.push cardId) (.library owner)
            s!"{(g.player owner).name} puts the exiled cards on the bottom of their library in a random order"
            (cause := cause)).finishResolutionChoice
        | none => return g.finishResolutionChoice
      | .bottomLookedRandom allLooked =>
        let g := g.logMsg s!"{(g.player p).name} declines to cast a spell"
        let rest := allLooked.filter fun id => (g.findObject? id).any (·.zone == .library p)
        let msg := s!"{(g.player p).name} puts the rest on the bottom of their library in a random order"
        let g := if rest.isEmpty then g else g.requestOrderInto rest (.library p) msg
        return g.finishResolutionChoice
      | .ceaseCopy =>
        let g := spec.eligible.foldl (fun g copyId =>
          match g.findObject? copyId with
          | some o =>
            let objName := g.name o
            (g.ceaseToExist o.id (cause := some (.stateBased .copyOutsideStackOrBf))).logMsg
              s!"The copy of {objName} ceases to exist"
          | none => g) g
        return g.finishResolutionChoice
      | .multiExile _ =>
        let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
        let msg :=
          if spec.landsAllowed then s!"{(g.player p).name} declines to play a card"
          else s!"{(g.player p).name} declines to cast a spell"
        return ((g.change (.pendingMayCastFromExile none))
          |>.logMsg msg).finishResolutionChoice
      | .multiFreeCopies _ _ =>
        let g := g.withBatch none fun g =>
          spec.eligible.foldl (fun g id =>
            if (g.findObject? id).any (·.zone == .exile) then
              g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))
            else g) g
        return (g.change (.pendingFreeCopies none)).finishResolutionChoice
      | .none =>
        let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
        let msg :=
          if spec.grantHasteWhileControlled then
            s!"{(g.player p).name} declines to cast the suspended card"
          else if spec.landsAllowed then s!"{(g.player p).name} declines to play a card"
          else s!"{(g.player p).name} declines to cast a spell"
        return (g.logMsg msg).finishResolutionChoice
    | .accept =>
      if !spec.acceptSingle then
        throw "Choose a spell to cast, or decline"
      let some id := spec.eligible[0]? | throw "There is no card to cast"
      executeResolutionCast gPre g p spec id
    | .objects #[id] =>
      executeResolutionCast gPre g p spec id
    | _ =>
      throw (if spec.acceptSingle then "Accept, choose a spell to cast, or decline"
        else "Choose a spell to cast, or decline")
  -- 6. retargetStackObjects
  | .retargetStackObjects targets slotIdx staged strictErrors =>
    retargetStackObjectAtSlot g p targets slotIdx staged strictErrors answer
  -- 7. payProposalCost
  | .payProposalCost sourceId kind =>
    answerPayProposalCost gPre g p sourceId kind answer
  -- 8. chooseEnteringAttackTarget
  | .chooseEnteringAttackTarget remaining chosen cause =>
    match answer with
    | .decline =>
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
        return (g.commitEnteringAttackItems chosen' cause).finishResolutionChoice
    | ans =>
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
        return (g.commitEnteringAttackItems chosen' cause).finishResolutionChoice

/-- A legal default answer to `choice` for `p`. When `forAgent := false`
(`applyIdle`), uses conservative defaults; when `forAgent := true`
(`Agent.choose`), applies the heuristic agent's acceptance/cast preferences. -/
def defaultChoiceAction (g : Game) (p : PlayerId) (choice : ResolutionChoice)
    (forAgent : Bool := false) : Action :=
  match choice with
  -- 1. chooseBool
  | .chooseBool _ cost? maxTimes defaultAns _ sourceId guard =>
    match defaultAns with
    | .decline => .decline
    | .accept => .accept
    | .acceptIfPayable =>
      if maxTimes == 0 then .decline
      else
        match cost? with
        | none => .accept
        | some cost =>
          if g.canPayResolutionCost p cost sourceId guard 1 then .accept else .decline
    | .acceptForAgent =>
      if forAgent then .accept else .decline
    | .acceptForAgentUnlessBad =>
      if !forAgent then .decline
      else
        match g.topInterp?.bind (fun st => st.stack.back?) with
        | some (.onBoolChoice onYes ..) =>
          match onYes with
          | .life (.lose ..) | .moveZone _ .graveyard .discard _ => .decline
          | _ => .accept
        | _ => .accept
    | .payManaForAgent =>
      if !forAgent then .decline
      else
        match cost? with
        | some cost =>
          if g.canPayResolutionCost p cost sourceId guard 1 then .accept else .decline
        | none => .decline

  -- 2. chooseObjects
  | .chooseObjects spec =>
    let live :=
      match spec.action with
      | .discardFromRevealedHand victim permanentOnly => g.revealedHandChoices victim permanentOnly
      | .discardChain .. => g.discardableHandIds p
      | .createTokenCopy .. =>
        spec.candidates.filter fun id =>
          (g.findObject? id).isSome || (g.lastKnownBefore? id).isSome
      | _ => g.liveObjectCandidates p spec
    let emitSingleOrMulti (ids : Array ObjectId) : Action :=
      if ids.isEmpty then .decline
      else if ids.size == 1 && spec.acceptDiscardAlias &&
          (match spec.action with | .discardChain .. => true | _ => false) then
        .discard ids[0]!
      else if ids.size == 1 && spec.acceptCastAlias then
        .cast ids[0]!
      else if ids.size == 1 && spec.acceptSacrificeAlias &&
          (match spec.action with | .sacrificeOne _ => true | _ => false) then
        .sacrifice ids[0]!
      else .choosePermanents ids
    match spec.defaultPick with
    | .decline => .decline
    | .first count =>
      if live.isEmpty || count == 0 then .decline
      else emitSingleOrMulti (live.extract 0 count)
    | .last count =>
      if live.isEmpty || count == 0 then .decline
      else
        let n := Nat.min count live.size
        emitSingleOrMulti (live.extract (live.size - n) live.size)
    | .all =>
      let maxC := match spec.policy with | .range _ hi _ _ => hi | _ => live.size
      let picked := live.extract 0 maxC
      if picked.isEmpty then .decline else .choosePermanents picked
    | .newest =>
      let best := live.foldl (fun best id =>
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
    | .ownFirst count =>
      let yours := live.filter fun id => (g.findObject? id).any (g.controlledBy · p)
      let pick := if yours.isEmpty then live else yours
      if pick.isEmpty || count == 0 then .decline
      else .choosePermanents (pick.extract 0 count)
    | .distinctNames count =>
      let (picked, _) := live.foldl (fun (acc : Array ObjectId × Array String) id =>
        let (picked, names) := acc
        if picked.size >= count then acc
        else
          match g.findObject? id with
          | some o =>
            let nm := g.name o
            if names.contains nm then acc
            else (picked.push id, names.push nm)
          | none => acc) (#[], #[])
      if picked.size < (match spec.policy with | .range lo _ _ _ => lo | _ => 1) then .decline
      else .choosePermanents picked
    | .canAttachTo hostId =>
      let maxC := match spec.policy with | .range _ hi _ _ => hi | _ => live.size
      let ok := (live.filter fun id =>
        match g.findObject? id, g.findObject? hostId with
        | some eq, some host => eq.attachedTo != some hostId && g.canAttachEquipmentTo eq host
        | _, _ => false).extract 0 maxC
      match spec.action with
      | .attachEquipment _ _ true => if ok.isEmpty then .decline else .choosePermanents ok
      | _ => if ok.isEmpty then .decline else .choosePermanents (ok.extract 0 1)
    | .agentFirst count =>
      let minReq := match spec.policy with | .costPick pick _ _ => pick.count | .range lo _ _ _ => lo | _ => 1
      if !forAgent || live.size < minReq || count == 0 then .decline
      else emitSingleOrMulti (live.extract 0 count)
    | .agentLast count =>
      let minReq := match spec.policy with | .costPick pick _ _ => pick.count | .range lo _ _ _ => lo | _ => 1
      if !forAgent || live.size < minReq || count == 0 then .decline
      else
        let n := Nat.min count live.size
        emitSingleOrMulti (live.extract (live.size - n) live.size)
    | .agentAll =>
      let maxC := match spec.policy with | .range _ hi _ _ => hi | _ => live.size
      let picked := live.extract 0 maxC
      if !forAgent || picked.isEmpty then .decline
      else .choosePermanents picked
    | .agentCanAttachTo hostId =>
      if !forAgent then .decline
      else
        match live.find? (fun id =>
          match g.findObject? id, g.findObject? hostId with
          | some eq, some host => eq.attachedTo != some hostId && g.canAttachEquipmentTo eq host
          | _, _ => false) with
        | some id => .choosePermanents #[id]
        | none => .decline
    | .agentArtifactOrLastHand =>
      if !forAgent then .decline
      else
        match (g.permanentsOf p).find? (fun o =>
            g.isArtifact o && spec.candidates.contains o.id && !g.cantSacrificeObject p o) with
        | some o => .sacrifice o.id
        | none =>
          match (g.discardableHandIds p).reverse.find? (spec.candidates.contains ·) with
          | some id => .discard id
          | none => .decline

  -- 3. orderObjects
  | .orderObjects ids .. => .choosePermanents ids

  -- 4. chooseOption
  | .chooseOption kind =>
    match kind with
    | .mode target available _ =>
      match target with
      | .interp isLibrary _ _ _ defaultIdx _ =>
        if isLibrary then
          if defaultIdx == 0 then .chooseTop else .chooseBottom
        else
          match available[0]? with
          | some m => .chooseMode (if available.contains defaultIdx then defaultIdx else m)
          | none => .chooseMode defaultIdx
      | .stackTrigger objId minTotal _ chosen =>
        match g.findObject? objId with
        | none => if chosen.size ≥ minTotal then .decline else .chooseMode 0
        | some obj =>
          let modes := g.triggerModesOf obj
          match (List.range modes.size).find? (fun i =>
              !chosen.contains i && modes[i]?.any (g.triggerModeChoosable p obj)) with
          | some i => .chooseMode i
          | none => .decline
      | .stackTriggerUnused .. =>
        match available[0]? with
        | some m => .chooseMode m
        | none => .decline
      | .replaceDraw optional .. =>
        if optional then .decline else .chooseMode 0
    | .subtype types .. =>
      if types.isEmpty then .decline else .chooseMode 0
    | .parity _ => .chooseMode 0
    | .keyword _ options _ =>
      if options.isEmpty then .decline else .chooseMode 0
    | .player players .. =>
      if players.isEmpty then .decline else .chooseMode 0
    | .color manaLeft _ _ addSpec =>
      if manaLeft > 0 && addSpec.options.isEmpty then .decline else .chooseMode 0
    | .counterKind tid kinds _ chosen .. =>
      let validIdx? := (List.range kinds.size).find? fun idx =>
        let k := kinds[idx]!
        let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
        (g.findObject? tid).any (fun o => o.status.counterCount k > usedK)
      match validIdx? with
      | some idx => .chooseMode idx
      | none => .decline
    | .counterModify targetId kinds mode =>
      match g.findObject? targetId with
      | none => .decline
      | some o =>
        match mode with
        | .removeCounters lo _ chosen _ =>
          if chosen.size ≥ lo then .decline
          else
            let validIdx? := (List.range kinds.size).find? fun idx =>
              let k := kinds[idx]!
              o.status.counterCount k > (chosen.filter (· == k)).size
            match validIdx? with
            | some idx => .chooseMode idx
            | none => .decline
        | .putAnother _ =>
          let validIdx? := (List.range kinds.size).find? fun idx =>
            o.status.counterCount kinds[idx]! > 0
          match validIdx? with
          | some idx => .chooseMode idx
          | none => .decline
    | .attackTarget remaining optional _ =>
      if optional then .decline
      else
        match remaining[0]?.bind g.findObject? with
        | some o =>
          if o.isOnBattlefield && o.status.attacking && !(g.legalReselectAttackTargets o).isEmpty then
            .chooseMode 0
          else .decline
        | none => .decline

  -- 5. castDuringResolution
  | .castDuringResolution spec =>
    let shouldTry := if forAgent then spec.agentTryCast || spec.defaultTryCast else spec.defaultTryCast
    if !shouldTry then .decline
    else
      let searchList := if spec.isLookedLibrary then spec.eligible.reverse else spec.eligible
      match searchList.find? (canDefaultCastCard g p spec) with
      | some id => if spec.acceptSingle && !forAgent && spec.cleanup != .none then .accept else .cast id
      | none => .decline

  -- 6. retargetStackObjects
  | .retargetStackObjects .. => .decline

  -- 7. payProposalCost
  | .payProposalCost sourceId kind =>
    match kind with
    | .costPicks picks _ =>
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
        let allPicks := costPicksWithSacrificeOther picks (g.proposedSpell.any (·.needsSacrificeOther))
        match g.firstPayableCostPickSlice? p (some sourceId) allPicks
            (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc) with
        | some chosen => .choosePermanents chosen
        | none => .decline
    | .counterKinds _ _ tid kinds _ chosen =>
      if !g.proposalCostPromptStillPayable p (.resolutionChoice p (.payProposalCost sourceId kind)) then
        .decline
      else
        let validIdx? := (List.range kinds.size).find? fun idx =>
          let k := kinds[idx]!
          let usedK := (chosen.filter (fun (id', k') => id' == tid && k' == k)).size
          (g.findObject? tid).any (fun o => o.status.counterCount k > usedK)
        match validIdx? with
        | some idx => .chooseMode idx
        | none => .decline
    | .crew _ n =>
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
      let exclSelf := ((g.proposedSpell.bind (·.activation)).map (fun a => crewExcludesSelf a.cost)).getD true
      let filterExclSelf := exclSelf || tapSrc
      let cands := ((g.creaturesControlledBy p).filter (fun c =>
        (!filterExclSelf || c.id != sourceId) && !c.status.tapped)).qsort
        (fun a b =>
          let aNonMana := !manaSrcs.any (·.1.id == a.id)
          let bNonMana := !manaSrcs.any (·.1.id == b.id)
          if aNonMana != bNonMana then aNonMana else g.power a > g.power b)
      match g.firstPayableCrewSelection? p sourceId n allPicks
          (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc) (orderedCands? := some cands)
          (excludeSelf := exclSelf) with
      | some picked => .choosePermanents picked
      | none => .decline
    | .zemoBoastExile _ =>
      let col :=
        match g.findObject? sourceId <|> g.proposedSpell.map (·.original) with
        | some src => TextChange.applyColor (g.evalLayer3 src) .black
        | none => .black
      let cands := (g.player p).graveyard.filter (fun id =>
        (g.findObject? id).any (fun card => isDiscardableCard card && (g.colors card).contains col))
      if g.canPayZemoBoast p cands col then .choosePermanents cands else .decline
    | .teamworkCreatures need =>
      let picked := g.pickTeamworkCreatures p need
      let total := picked.foldl (fun acc id => acc + ((g.findObject? id).map g.power |>.getD 0)) 0
      if total < (need : Int) then .decline else .choosePermanents picked
    | .sacrificeArtifactOrCreature =>
      match (g.sacrificeCreatureOrArtifactChoices p sourceId)[0]? with
      | some sac => .sacrifice sac.id
      | none => .decline
    | .discardCard =>
      match (g.discardableHandIds p).back? with
      | some id => .discard id
      | none => .decline
    | .beholdQuality quality _ =>
      match (g.beholdQualityCandidates p quality)[0]? with
      | some id => .choosePermanents #[id]
      | none => .decline

  -- 8. chooseEnteringAttackTarget
  | .chooseEnteringAttackTarget remaining .. =>
    match remaining[0]? with
    | some item => if item.options.isEmpty then .decline else .chooseMode 0
    | none => .decline

end Game
end Mtg.Engine
