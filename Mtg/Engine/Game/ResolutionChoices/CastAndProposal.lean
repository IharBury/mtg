import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.ManaSolver.Flow
import Mtg.Engine.Game.ResolutionChoices.Common

/-!
# Resolution Casting & Proposal-Cost Choice Handlers (`Game.ResolutionChoices.CastAndProposal`)

`validateResolutionCast`, `executeResolutionCast`, `canDefaultCastCard`, and
`answerPayProposalCost`, compiling in parallel with `BoolAndObjects` and `Option`.
-/

namespace Mtg.Engine
namespace Game

@[noinline] private def validateResolutionPlayLand (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (o : GameObject) : Except String GameObject := do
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
  if g.cantPlayLandCardFromZone p o then
    throw "You can't play cards from that zone (CR 101.2)"
  if !g.isOnActiveTeam p then
    throw "You can't play a land during an opponent's turn (CR 305.3)"
  if g.loggedLandsPlayed p ≥ g.landPlaysAllowed p then
    throw "You have already played your land for the turn (CR 305.2)"
  return o

@[noinline] private def validateResolutionCastFilter (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) (o : GameObject)
    (rawFace : CardDef) (isAltFace : Bool) : Except String Unit := do
  if let .fromLibrary _ := spec.filter then
    if !spec.eligible.contains id then
      throw "That card is not among the cards you looked at"
    if g.cantCastFromZoneByRule p .library then
      throw "You can't cast spells from your library (CR 101.2)"
  if g.cantCastSpellsThisTurn p then
    throw "You can't cast spells this turn (CR 101.2)"
  if g.castSpellsOnlyAsSorcery p then
    throw s!"{g.playerName p} can cast spells only any time they could cast a sorcery"
  if g.cantCastCardFromZone p o then
    throw "You can't cast spells from that zone (CR 101.2)"
  if g.splitSecondOnStack then
    throw "A spell with split second is on the stack (CR 702.61a)"
  if g.combatLocksNonManaAbilities then
    throw "During combat, players can't cast spells (Yuriko, Blade of the Mighty)"
  if g.opponentsCantCastOnActiveTurn p then
    throw "Opponents can't cast spells during that player's turn"
  let evalO := unmaskExiledForPlay o
  match spec.filter with
  | .any => pure ()
  | .fromLibrary owner =>
    if o.zone != .library owner || !isCastableObject o then
      throw s!"{g.name o} can't be cast this way"
  | .fromExileNonland =>
    if o.zone != .exile || !isCastableObject o then
      throw s!"{g.name o} can't be cast this way"
  | .fromHandInstantOrSorcery owner =>
    let faceIsInstSorc := if isAltFace then rawFace.isInstant || rawFace.isSorcery else g.isInstantOrSorcery evalO
    if !isDiscardableCard o || o.zone != .hand owner || !faceIsInstSorc then
      throw s!"{rawFace.name} is no longer an instant or sorcery in your hand"
  | .fromGraveyardArtifactInstantOrSorcery =>
    if !isDiscardableCard o || o.zone != .graveyard o.owner then
      throw s!"{g.name o} is no longer in the graveyard"
    let faceOk :=
      if isAltFace then rawFace.isArtifact || rawFace.isInstant || rawFace.isSorcery
      else g.isArtifact evalO || g.isInstantOrSorcery evalO
    if !faceOk then
      throw s!"{rawFace.name} is not an artifact, instant, or sorcery"
    let faceIsLand := if isAltFace then rawFace.isLand else g.isLand evalO
    if faceIsLand then throw s!"{rawFace.name} can't be cast this way"
  if !isCastableObject o && !(spec.filter == .any && o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield) then
    throw s!"{g.name o} can't be cast"

@[noinline] private def validateResolutionCastFrontFace (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (o : GameObject) (rawFace : CardDef) (forcedPerm : Bool) :
    Except String Unit := do
  let isFromLibrary : Bool :=
    match spec.filter with | .fromLibrary _ => true | _ => false
  if let .multiFreeCopies budget _ := spec.cleanup then
    let mv := g.faceManaValue o (some rawFace)
    if mv > budget then
      throw s!"{rawFace.name} has mana value {mv}; only {budget} is left"
  else if let some mx := spec.maxManaValue? then
    if g.actualCastManaValue o rawFace > mx then
      if isFromLibrary then
        throw s!"{rawFace.name}'s mana value is greater than {mx}"
      else
        throw s!"{rawFace.name}'s mana value exceeds {mx} (CR 701.57a)"
  if g.spellNameForbidden rawFace.name then
    throw s!"Spells named {rawFace.name} can't be cast"
  if let some err := g.spellCastRuleForbiddenError? p o rawFace then
    throw err
  if let some err := g.castRestrictionError? p o.id rawFace then
    throw err
  if !g.graveyardCastThresholdMet p o.id rawFace then
    throw s!"{rawFace.name} cannot be cast right now"
  let tcs := g.evalLayer3 o
  if rawFace.isModal &&
      !rawFace.modes.any (fun e =>
        let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
        g.modeIsChoosable p m (some o.id)) &&
      !rawFace.allowsZeroTargets then
    if isFromLibrary then
      throw s!"{rawFace.name} has no legal target and can't be cast"
    else
      throw s!"{rawFace.name} has no mode with a legal target"
  if !rawFace.isModal && (rawFace.requiresTarget || rawFace.isAura) &&
      !g.castFaceHasLegalTarget p rawFace tcs (some o.id)
        (allowOverload := !forcedPerm) (allowCleave := !forcedPerm) &&
      !rawFace.allowsZeroTargets then
    if isFromLibrary && rawFace.isAura then
      throw s!"{rawFace.name} requires a target to enchant"
    else if isFromLibrary then
      throw s!"{rawFace.name} has no legal target and can't be cast"
    else
      throw s!"{rawFace.name} has no legal target"
  if let some err := g.mandatorySacrificeError? p o.id rawFace then
    throw err

/-- Unified cast legality validator for `ResolutionChoice.castDuringResolution`
(replacing per-card validators for free copies, exile casts, suspended spells,
looked-at spells, graveyard casts, and hand casts). -/
def validateResolutionCast (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) (asBackFace : Bool := false)
    (asAdventure : Bool := false) (asOmen : Bool := false) (asPrototyped : Bool := false)
    (asSplitRight : Bool := false) : Except String GameObject := do
  if !spec.eligible.contains id then
    throw "That card can't be cast this way"
  if let .multiExile castsLeft := spec.cleanup then
    if castsLeft == 0 then throw "No casts remain"
  if let .multiFreeCopies _ castsLeft := spec.cleanup then
    if castsLeft == 0 then throw "No copy casts remain"
  let some o := g.findObject? id | throw "no such object"
  let evalO := unmaskExiledForPlay o
  let bc := g.playBaseCard o
  let oName := bc.name
  let isFrontCall := !asBackFace && !asAdventure && !asOmen && !asPrototyped && !asSplitRight
  let allowsFront := spec.allowsFace id .front
  let allowsFaceDown := spec.allowsFace id .faceDown
  if isFrontCall then
    if !allowsFront && !allowsFaceDown then
      throw s!"That face of {oName} can't be cast this way"
  else
    let fk : CastFaceKind :=
      if asAdventure then .adventure
      else if asOmen then .omen
      else if asBackFace then .backFace
      else if asSplitRight then .splitRight
      else .prototyped
    if !spec.allowsFace id fk then
      throw s!"That face of {oName} can't be cast this way"
  -- CR 305.2 / 305.3 / 608.2g: playing a land as part of resolution bypasses spell-cast
  -- restrictions but still obeys active-turn and land-play-per-turn rules.
  if isFrontCall && allowsFront && spec.landsAllowed && g.isLand evalO then
    return (← validateResolutionPlayLand g p spec o)
  if asBackFace && !asAdventure && !asOmen && !asPrototyped && !asSplitRight && spec.landsAllowed && (g.modalLandBackFaceCardDef? o).isSome then
    return (← validateResolutionPlayLand g p spec o)
  let effBackFace := asBackFace || spec.castTransformed
  let isSplitCast := asSplitRight || (isFrontCall && !spec.castTransformed && bc.isSplitCard)
  let isAltFace := effBackFace || asAdventure || asOmen || asPrototyped || isSplitCast
  let rawFace ←
    if spec.castTransformed then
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
  validateResolutionCastFilter g p spec id o rawFace isAltFace
  let kwFace := { rawFace with keywords := if effBackFace || asAdventure || asOmen || asPrototyped || isSplitCast then rawFace.keywords else g.currentKeywords evalO }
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
  let faceMv := g.faceManaValue o (some rawFace)
  let payLifeOnlyUnpayable :=
    !isFreeCopy && (o.isCopy || spec.onlyExplicitPerm) && rawPerm.isNone &&
      hasPayLifePerm && !hasNonPayLifePerm &&
      !g.canPayLife p faceMv
  if payLifeOnlyUnpayable then
    throw s!"{g.playerName p} can't pay {faceMv} life to cast {rawFace.name} (CR 119.4)"
  if !isFreeCopy && (spec.payLifeInsteadOfMana || rawPerm.any (·.payLifeEqualManaValue)) &&
      !g.canPayLife p faceMv then
    throw s!"{g.playerName p} can't pay {faceMv} life to cast {rawFace.name} (CR 119.4)"
  let forcedPerm :=
    isFreeCopy || spec.payLifeInsteadOfMana ||
      ((o.isCopy || spec.onlyExplicitPerm) && hasPayLifePerm && !hasNonPayLifePerm) ||
      rawPerm.any (fun pm =>
        pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome ||
          pm.waterbendManaValue || pm.altCost?.isSome)
  let filterAllowsFaceDown :=
    match spec.filter with
    | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery => false
    | .any | .fromLibrary _ | .fromExileNonland => true
  let canMorph :=
    isFrontCall && !spec.castTransformed && allowsFaceDown && !forcedPerm && kwFace.morphCost?.isSome && kwFace.kicker.isNone &&
      filterAllowsFaceDown &&
      g.canPlayFaceDownFromOrigin p o (resolutionCast := !spec.onlyExplicitPerm) &&
      !g.spellNameForbidden "" &&
      (g.spellCastRuleForbiddenError? p o (morphCharacteristicFace kwFace.disguiseCost?.isSome)).isNone &&
      spec.maxManaValue?.all (0 ≤ ·)
  if isFrontCall && !allowsFront && !canMorph then
    throw s!"That face of {oName} can't be cast this way"
  let faceIsLand := if effBackFace || asAdventure || asOmen || isSplitCast then rawFace.isLand else g.isLand evalO
  if faceIsLand && !canMorph then
    match spec.filter with
    | .any => throw s!"{rawFace.name} can't be cast this way"
    | .fromLibrary _ => throw "A land cannot be cast"
    | _ => throw "A land can't be cast"
  if !canMorph then
    validateResolutionCastFrontFace g p spec o rawFace forcedPerm
  return o

@[noinline] private def executeResolutionPlayLand (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) (asBackFace : Bool := false) : Game :=
  match spec.cleanup with
  | .multiExile castsLeft =>
    let rest := spec.eligible.filter (· != id)
    let keepForCease := castsLeft <= 1 && spec.ceaseCopiesOnFinish && !rest.isEmpty
    let nextStash := if (castsLeft > 1 || keepForCease) && !rest.isEmpty then some (p, rest, castsLeft - 1) else none
    let nextSpec? := if (castsLeft > 1 || keepForCease) && !rest.isEmpty then some (nextMultiExileSpec (some spec) rest (castsLeft - 1)) else none
    let g := g.changes #[.pending .none, .pendingMayCastFromExile nextStash nextSpec?]
    let g := g.finishPlayLand p id (asBackFace := asBackFace)
    let g :=
      if g.pending == .none && keepForCease then
        g.reopenPendingMayCastFromExile
      else if g.pending != .none && nextStash.isSome then
        g.ensureFinishResolutionDriver
      else g
    if g.pending == .none then g.finishResolutionChoice else g
  | .bottomExiledRandom owner others =>
    let g := g.change (.pending .none)
    let g := g.finishPlayLand p id (asBackFace := asBackFace)
    let liveOthers := others.filter fun oid => (g.findObject? oid).any (·.zone == .exile)
    let g :=
      if liveOthers.isEmpty then g
      else
        let cause := g.lastMoveCauseOf? id
        g.requestOrderInto liveOthers (.library owner)
          s!"{g.playerName owner} puts the exiled cards on the bottom of their library in a random order"
          (cause := cause)
    if g.pending == .none then g.finishResolutionChoice else g
  | .bottomLookedRandom allLooked =>
    let g := g.change (.pending .none)
    let g := g.finishPlayLand p id (asBackFace := asBackFace)
    let rest := allLooked.filter fun oid => oid != id && (g.findObject? oid).any (·.zone == .library p)
    let g :=
      if rest.isEmpty then g
      else
        g.requestOrderInto rest (.library p)
          s!"{g.playerName p} puts the rest on the bottom of their library in a random order"
    if g.pending == .none then g.finishResolutionChoice else g
  | _ =>
    let g := g.change (.pending .none)
    let g := g.finishPlayLand p id (asBackFace := asBackFace)
    if g.pending == .none then g.finishResolutionChoice else g

@[noinline] private def resolutionCastFaceDownFlags (spec : ResolutionCastSpec)
    (id : ObjectId) (isAltFace : Bool) : Bool × Bool :=
  let filterAllowsFaceDown :=
    match spec.filter with
    | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery => false
    | .any | .fromLibrary _ | .fromExileNonland => true
  let allowFd := !isAltFace && filterAllowsFaceDown && spec.allowsFace id .faceDown
  let mustFd := !isAltFace && !spec.allowsFace id .front && allowFd
  (allowFd, mustFd)

@[noinline] private def executeResolutionCastMultiFreeCopies (gPre g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) (card : GameObject)
    (budget castsLeft : Nat) (asBackFace : Bool := false)
    (asAdventure : Bool := false) (asOmen : Bool := false) (asPrototyped : Bool := false)
    (asSplitRight : Bool := false) :
    Except String Game := do
  let bc := g.playBaseCard card
  let effBackFace := asBackFace || spec.castTransformed
  let isSplitCast :=
    asSplitRight || (!effBackFace && !asAdventure && !asOmen && !asPrototyped && bc.isSplitCard)
  let isAltFace := effBackFace || asAdventure || asOmen || asPrototyped || isSplitCast
  let face : CardDef :=
    if spec.castTransformed then (g.transformedBackFaceCardDef? card).getD bc
    else if asBackFace then (g.modalBackFaceCardDef? card).getD bc
    else if asAdventure then (bc.adventure.map (·.toCardDef)).getD bc
    else if asOmen then (bc.omenFace.map (·.toCardDef)).getD bc
    else if asPrototyped then
      (bc.prototypeSpec?.map fun (mc, pw, tw) => bc.prototypedCardDef mc pw tw).getD bc
    else if asSplitRight then (bc.rightSplitCardDef?).getD bc
    else if bc.isSplitCard then bc.leftSplitCardDef
    else bc
  let mv := g.faceManaValue card (some face)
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
  let (allowFaceDown, mustCastFaceDown) := resolutionCastFaceDownFlags spec id isAltFace
  let initialMv := if mustCastFaceDown then 0 else mv
  let (g', newId) ← gPre.beginSpellProposal {
    caster := p
    card
    origPerm
    way
    isCopy := some true
    overridePrinted := if isAltFace then some face else none
    adventurerCard := if asAdventure || asOmen || isSplitCast then some card.printed else none
    asBackFace := effBackFace
    unprototypedCard := if asPrototyped then some bc else none
    asPrototyped
    moveCause := some (.gameRule .spellCast)
    grantPriorityOnComplete := false
    resolutionCast := true
    resolutionIgnoreTiming := true
    allowFaceDown
    mustCastFaceDown
    freeCopiesBudget? := some budget
    resolutionOnlyExplicitPerm := spec.onlyExplicitPerm
    maxCastManaValue? := some budget
    isFlashbackCast := false
    alternativeCost := altCostUsed
    payLifeWhenPerm := !isFree
    extraChanges := #[
      .pending .none,
      .pendingFreeCopies
        (some (p, rest, budget - initialMv, castsLeft - 1))
        (some (nextFreeCopiesSpec (some spec) rest (budget - initialMv) (castsLeft - 1)))]
    castLog? := some (if isFree then
      s!"{g.playerName p} casts a copy of {face.name} without paying its mana cost"
     else
      s!"{g.playerName p} casts a copy of {face.name}")
    drainResCast := false
  }
  return if g'.pending == .none && (g'.findObject? newId).any (·.zone == .stack) then
    g'.finishResolutionChoice
  else g'

@[noinline] private def executeResolutionCastWithCleanup (gPre : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) (postCleanup : PostCastCleanup)
    (withoutManaCost onlyExplicitPerm grantHaste : Bool) (asBackFace : Bool := false)
    (asAdventure : Bool := false) (asOmen : Bool := false) (asPrototyped : Bool := false)
    (asSplitRight : Bool := false) : Game :=
  let effBackFace := asBackFace || spec.castTransformed
  let isAltFace := effBackFace || asAdventure || asOmen || asPrototyped || asSplitRight
  let (allowFaceDown, mustCastFaceDown) := resolutionCastFaceDownFlags spec id isAltFace
  let g := gPre.pushProposalScope p (.spell false)
  let g := if g.continuations.isEmpty then g.change (.pushContinuationFrame {}) else g
  let g := g.changes #[.postCastCleanup (some postCleanup), .pending .none]
  let g := g.castAsPartOfResolution p id (withoutManaCost := withoutManaCost)
    (exileInstantSorceryInstead := spec.exileInstantSorceryInstead)
    (bottomOfLibraryOnGraveyard := spec.bottomOfLibraryOnGraveyard)
    (callerCheckpoint := true)
    (maxManaValue? := spec.maxManaValue?.map Int.toNat)
    (onlyExplicitPerm := onlyExplicitPerm)
    (grantHasteWhileControlled := grantHaste)
    (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
    (anyMana := spec.anyMana)
    (extraGenericCost := spec.extraGenericCost)
    (extraCostSpec? := spec.extraCostSpec?)
    (altCostSpec? := spec.altCostSpec?)
    (grantCreatureHasteAndEndStepSacrifice := spec.grantCreatureHasteAndEndStepSacrifice)
    (asBackFace := effBackFace)
    (asAdventure := asAdventure)
    (asOmen := asOmen)
    (castTransformed := spec.castTransformed)
    (asPrototyped := asPrototyped)
    (allowFaceDown := allowFaceDown)
    (mustCastFaceDown := mustCastFaceDown)
    (asSplitRight := asSplitRight)
  if g.pending != .none then g
  else if g.proposedSpell.isNone && g.postCastCleanup.isSome then
    let g := g.runPostCastCleanup
    if g.pending != .none then g else g.finishResolutionChoice
  else g.finishResolutionChoice

@[noinline] private def executeResolutionCastMultiExile (gPre : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) (castsLeft : Nat) (asBackFace : Bool := false)
    (asAdventure : Bool := false) (asOmen : Bool := false) (asPrototyped : Bool := false)
    (asSplitRight : Bool := false) : Game :=
  let effBackFace := asBackFace || spec.castTransformed
  let isAltFace := effBackFace || asAdventure || asOmen || asPrototyped || asSplitRight
  let (allowFaceDown, mustCastFaceDown) := resolutionCastFaceDownFlags spec id isAltFace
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
    (bottomOfLibraryOnGraveyard := spec.bottomOfLibraryOnGraveyard)
    (callerCheckpoint := true)
    (maxManaValue? := spec.maxManaValue?.map Int.toNat)
    (onlyExplicitPerm := spec.onlyExplicitPerm)
    (grantHasteWhileControlled := spec.grantHasteWhileControlled)
    (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
    (anyMana := spec.anyMana)
    (extraGenericCost := spec.extraGenericCost)
    (extraCostSpec? := spec.extraCostSpec?)
    (altCostSpec? := spec.altCostSpec?)
    (grantCreatureHasteAndEndStepSacrifice := spec.grantCreatureHasteAndEndStepSacrifice)
    (asBackFace := effBackFace)
    (asAdventure := asAdventure)
    (asOmen := asOmen)
    (castTransformed := spec.castTransformed)
    (asPrototyped := asPrototyped)
    (allowFaceDown := allowFaceDown)
    (mustCastFaceDown := mustCastFaceDown)
    (asSplitRight := asSplitRight)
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
  if g.pending == .none then g.finishResolutionChoice else g

/-- Execute a validated `ResolutionChoice.castDuringResolution` cast with its
configured `ResolutionCastCleanup`. -/
def executeResolutionCast (gPre g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (id : ObjectId) (asBackFace : Bool := false)
    (asAdventure : Bool := false) (asOmen : Bool := false) (asPrototyped : Bool := false)
    (asSplitRight : Bool := false) : Except String Game := do
  let card ← validateResolutionCast g p spec id (asBackFace := asBackFace) (asAdventure := asAdventure) (asOmen := asOmen) (asPrototyped := asPrototyped) (asSplitRight := asSplitRight)
  -- CR 305.1 / 608.2g: playing a land directly as part of resolution.
  if !asBackFace && !asAdventure && !asOmen && !asPrototyped && !asSplitRight && spec.allowsFace id .front && spec.landsAllowed && g.isLand (unmaskExiledForPlay card) then
    return executeResolutionPlayLand g p spec id
  if asBackFace && !asAdventure && !asOmen && !asPrototyped && !asSplitRight && spec.landsAllowed && (g.modalLandBackFaceCardDef? card).isSome then
    return executeResolutionPlayLand g p spec id (asBackFace := true)
  match spec.cleanup with
  | .multiFreeCopies budget castsLeft =>
    executeResolutionCastMultiFreeCopies gPre g p spec id card budget castsLeft
      (asBackFace := asBackFace) (asAdventure := asAdventure) (asOmen := asOmen) (asPrototyped := asPrototyped)
      (asSplitRight := asSplitRight)
  | .bottomExiledRandom owner others =>
    let postCleanup : PostCastCleanup :=
      if owner == p then .cascadeBottom p id others else .grimaBottom owner id others
    return executeResolutionCastWithCleanup gPre p spec id postCleanup
      spec.withoutPaying spec.onlyExplicitPerm spec.grantHasteWhileControlled
      (asBackFace := asBackFace) (asAdventure := asAdventure) (asOmen := asOmen) (asPrototyped := asPrototyped)
      (asSplitRight := asSplitRight)
  | .bottomLookedRandom allLooked =>
    return executeResolutionCastWithCleanup gPre p spec id (.lookedBottom p id allLooked)
      spec.withoutPaying false false
      (asBackFace := asBackFace) (asAdventure := asAdventure) (asOmen := asOmen) (asPrototyped := asPrototyped)
      (asSplitRight := asSplitRight)
  | .ceaseCopy =>
    let isFree :=
      let perms := gPre.playPermissionsFor p card
      if spec.withoutPaying then perms.isEmpty || perms.any (·.withoutManaCost) else false
    return executeResolutionCastWithCleanup gPre p spec id (.copyCeaseToExist id)
      isFree true spec.grantHasteWhileControlled
      (asBackFace := asBackFace) (asAdventure := asAdventure) (asOmen := asOmen) (asPrototyped := asPrototyped)
      (asSplitRight := asSplitRight)
  | .multiExile castsLeft =>
    return executeResolutionCastMultiExile gPre p spec id castsLeft
      (asBackFace := asBackFace) (asAdventure := asAdventure) (asOmen := asOmen) (asPrototyped := asPrototyped)
      (asSplitRight := asSplitRight)
  | .none | .investigateOnDecline .. =>
    let effBackFace := asBackFace || spec.castTransformed
    let isAltFace := effBackFace || asAdventure || asOmen || asPrototyped || asSplitRight
    let (allowFaceDown, mustCastFaceDown) := resolutionCastFaceDownFlags spec id isAltFace
    let g := gPre.pushProposalScope p (.spell false)
    let g := g.change (.pending .none)
    let g' := g.castAsPartOfResolution p id (withoutManaCost := spec.withoutPaying)
      (exileInstantSorceryInstead := spec.exileInstantSorceryInstead)
      (bottomOfLibraryOnGraveyard := spec.bottomOfLibraryOnGraveyard)
      (callerCheckpoint := true)
      (maxManaValue? := spec.maxManaValue?.map Int.toNat)
      (onlyExplicitPerm := spec.onlyExplicitPerm)
      (grantHasteWhileControlled := spec.grantHasteWhileControlled)
      (payLifeInsteadOfMana := spec.payLifeInsteadOfMana)
      (anyMana := spec.anyMana)
      (extraGenericCost := spec.extraGenericCost)
      (altCostSpec? := spec.altCostSpec?)
      (madnessCast := spec.madnessFallbackOwner?.isSome)
      (grantCreatureHasteAndEndStepSacrifice := spec.grantCreatureHasteAndEndStepSacrifice)
      (asBackFace := effBackFace)
      (asAdventure := asAdventure)
      (asOmen := asOmen)
      (asPrototyped := asPrototyped)
      (castTransformed := spec.castTransformed)
      (allowFaceDown := allowFaceDown)
      (mustCastFaceDown := mustCastFaceDown)
      (asSplitRight := asSplitRight)
    let g' :=
      if spec.ceaseCopiesOnFinish && g'.pending == .none && g'.proposedSpell.isNone then
        g'.ceaseExiledCopies spec.eligible
      else g'
    let g' :=
      match spec.madnessFallbackOwner? with
      | some mOwner =>
        if g'.pending == .none && g'.proposedSpell.isNone then
          match g'.findObject? id with
          | some exObj =>
            if exObj.zone == .exile then
              let nm := g'.name exObj
              let (g'', _) := g'.move id (.graveyard mOwner) none (cause := some (.gameRule .spellCast))
              g''.logMsg s!"{nm} is put into {g''.playerName mOwner}'s graveyard (madness, CR 702.35a)"
            else g'
          | none => g'
        else g'
      | none => g'
    return if g'.pending == .none then g'.finishResolutionChoice else g'

@[noinline] private def canDefaultCastFaceTargets (g : Game) (p : PlayerId)
    (o : GameObject) (face : CardDef) (isAltFace : Bool := false)
    (allowCleanAlt : Bool := true) : Bool :=
  let tcs := g.evalLayer3 o
  let isLandFace := if isAltFace then face.isLand else g.isLand o
  !isLandFace && !g.spellNameForbidden face.name &&
    (g.spellCastRuleForbiddenError? p o face).isNone &&
    (g.castRestrictionError? p o.id face).isNone &&
    g.graveyardCastThresholdMet p o.id face &&
    (g.mandatorySacrificeError? p o.id face).isNone &&
    if face.isModal then
      face.modes.any (fun e =>
        let m := if tcs.isEmpty then e else TextChange.applyEffect tcs e
        g.modeIsChoosable p m (some o.id)) ||
        face.allowsZeroTargets
    else if face.requiresTarget || face.isAura then
      g.castFaceHasLegalTarget p face tcs (some o.id)
        (allowOverload := allowCleanAlt) (allowCleave := allowCleanAlt) || face.allowsZeroTargets
    else true

@[noinline] private def canDefaultCastMorphFace (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (o : GameObject) (kwFace : CardDef)
    (forcedPerm fromHand : Bool) : Bool :=
  let filterAllowsFaceDown :=
    match spec.filter with
    | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery => false
    | .any | .fromLibrary _ | .fromExileNonland => true
  let fdFace := morphCharacteristicFace kwFace.disguiseCost?.isSome
  !forcedPerm && kwFace.morphCost?.isSome && kwFace.kicker.isNone &&
    filterAllowsFaceDown &&
    g.canPlayFaceDownFromOrigin p o (resolutionCast := !spec.onlyExplicitPerm) &&
    !g.spellNameForbidden "" &&
    (g.spellCastRuleForbiddenError? p o fdFace).isNone &&
    spec.maxManaValue?.all (0 ≤ ·) &&
    (let morphObj :=
       { o with
         id := noSourceSentinelId
         controller := some p
         printed := fdFace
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

@[noinline] private def canDefaultCastImpendingFace (g : Game) (p : PlayerId)
    (o : GameObject) (rawFace kwFace : CardDef)
    (forcedPerm mvOk fromHand : Bool) : Bool :=
  !forcedPerm &&
    match kwFace.impending with
    | some (_, alt) =>
      mvOk && canDefaultCastFaceTargets g p o rawFace (allowCleanAlt := false) &&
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

@[noinline] private def canDefaultCastSpellFace (g : Game) (p : PlayerId)
    (spec : ResolutionCastSpec) (o : GameObject) (fk : CastFaceKind) : Bool :=
  if !spec.allowsFace o.id fk then false
  else
  let evalO := unmaskExiledForPlay o
  let bc := g.playBaseCard o
  let castableObj :=
    isCastableObject o || (spec.filter == .any && o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield)
  if !castableObj then false
  else if fk == .faceDown then
    if spec.castTransformed then false
    else
      let zoneOk :=
        match spec.filter with
        | .any => true
        | .fromLibrary owner =>
          spec.eligible.contains o.id && o.zone == .library owner &&
            !g.cantCastFromZoneByRule p .library
        | .fromExileNonland => o.zone == .exile
        | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery => false
      if !zoneOk then false
      else
        let kwFace := { bc with keywords := g.currentKeywords evalO }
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
          else g.paidResolutionOrigPerm? p o (face? := some bc)
        let forcedPerm :=
          isFree || spec.payLifeInsteadOfMana ||
            ((o.isCopy || spec.onlyExplicitPerm) && hasPayLifePerm && !hasNonPayLifePerm) ||
            rawPerm.any (fun pm =>
              pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome ||
                pm.waterbendManaValue || pm.altCost?.isSome)
        canDefaultCastMorphFace g p spec o kwFace forcedPerm (o.zone == .hand p)
  else
  let rawFace? : Option CardDef :=
    match fk with
    | .front =>
      if spec.castTransformed then g.transformedBackFaceCardDef? o
      else if bc.isSplitCard then some bc.leftSplitCardDef
      else some bc
    | .splitRight => bc.rightSplitCardDef?
    | .faceDown => none
    | .adventure => bc.adventure.map (·.toCardDef)
    | .omen => bc.omenFace.map (·.toCardDef)
    | .backFace => g.modalBackFaceCardDef? o
    | .prototyped => bc.prototypeSpec?.map fun (mc, pw, tw) => bc.prototypedCardDef mc pw tw
  match rawFace? with
  | none => false
  | some rawFace =>
  let isAltFace := fk != .front || spec.castTransformed || bc.isSplitCard
  let filterOk :=
    match spec.filter with
    | .any => true
    | .fromLibrary owner =>
      spec.eligible.contains o.id && o.zone == .library owner &&
        !g.cantCastFromZoneByRule p .library
    | .fromExileNonland => o.zone == .exile
    | .fromHandInstantOrSorcery owner =>
      isDiscardableCard o && o.zone == .hand owner &&
        (if isAltFace then rawFace.isInstant || rawFace.isSorcery else g.isInstantOrSorcery evalO)
    | .fromGraveyardArtifactInstantOrSorcery =>
      o.zone == .graveyard o.owner && isDiscardableCard o &&
        (if isAltFace then rawFace.isArtifact || rawFace.isInstant || rawFace.isSorcery
         else g.isArtifact evalO || g.isInstantOrSorcery evalO)
  if !filterOk then false
  else
  let evalFaceObj :=
    if isAltFace then
      { evalO with
        printed := rawFace
        status := { evalO.status with transformed := false, faceDown := false }
        adventurerCard := if fk == .adventure || fk == .omen then some bc else none
        unprototypedCard := if fk == .prototyped then some bc else none }
    else evalO
  let kwFace := { rawFace with keywords := if isAltFace then rawFace.keywords else g.currentKeywords evalO }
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
  let faceMv := g.faceManaValue o (some rawFace)
  let payLifeOnlyUnpayable :=
    !isFree && (o.isCopy || spec.onlyExplicitPerm) && rawPerm.isNone &&
      hasPayLifePerm && !hasNonPayLifePerm &&
      !g.canPayLife p faceMv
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
        extraGenericCost := basePm.extraGenericCost + spec.extraGenericCost
        extraCost? := spec.extraCostSpec?.orElse (fun _ => basePm.extraCost?) }
    else
      let basePm := rawPerm.getD { player := p, ignoreTiming := true }
      some { basePm with
        payLifeEqualManaValue := basePm.payLifeEqualManaValue || spec.payLifeInsteadOfMana
        anyMana := basePm.anyMana || spec.anyMana
        extraGenericCost := basePm.extraGenericCost + spec.extraGenericCost
        extraCost? := spec.extraCostSpec?.orElse (fun _ => basePm.extraCost?) }
  let forcedPerm :=
    isFree || spec.payLifeInsteadOfMana ||
      ((o.isCopy || spec.onlyExplicitPerm) && hasPayLifePerm && !hasNonPayLifePerm) ||
      rawPerm.any (fun pm =>
        pm.withoutManaCost || pm.payLifeEqualManaValue || pm.prepareSource.isSome ||
          pm.waterbendManaValue || pm.altCost?.isSome)
  let fromHand := o.zone == .hand p
  let mvOk :=
    match spec.cleanup with
    | .multiFreeCopies budget _ => faceMv ≤ budget
    | _ => spec.maxManaValue?.all fun mx => Int.ofNat (g.actualCastManaValue evalFaceObj rawFace) ≤ mx
  let faceOk :=
    !payLifeOnlyUnpayable && mvOk &&
      canDefaultCastFaceTargets g p evalFaceObj rawFace (isAltFace := isAltFace) (allowCleanAlt := !forcedPerm) &&
      (!origPerm.any (·.payLifeEqualManaValue) || g.canPayLife p faceMv) &&
      g.canPaySpellCostFromSources p evalFaceObj
        (g.playManaCost { evalFaceObj with controller := some p } rawFace
          (origPerm := origPerm) (flashback := some false) (explicitAltCost := false)
          (useImplicitPermissions := false))
        (fromHand := fromHand) &&
      g.canPayAnnouncedAdditionalFromSources p evalFaceObj (origPerm := origPerm)
        (flashback := some false) (useImplicitPermissions := false) (fromHand := fromHand)
        (faceOverride? := if isAltFace then some rawFace else none)
  faceOk || (fk == .front && canDefaultCastImpendingFace g p o rawFace kwFace forcedPerm mvOk fromHand)

/-- Choose the first legal and affordable cast/play `Action` for `id` under
`spec` (checking front face, face-down morph/disguise, Adventure, Omen, modal
back face, and prototype in accordance with `spec.allowedFaces`). -/
def defaultResolutionCastAction? (g : Game) (p : PlayerId) (spec : ResolutionCastSpec)
    (id : ObjectId) (forAgent : Bool := false) : Option Action :=
  let castsOk :=
    match spec.cleanup with
    | .multiExile castsLeft | .multiFreeCopies _ castsLeft => castsLeft > 0
    | _ => true
  if !castsOk then none
  else match g.findObject? id with
  | none => none
  | some o =>
    let evalO := unmaskExiledForPlay o
    let canPlayLandZone :=
      let zoneOk :=
        match spec.filter with
        | .any => true
        | .fromLibrary owner => o.zone == .library owner
        | .fromExileNonland => o.zone == .exile
        | .fromHandInstantOrSorcery _ | .fromGraveyardArtifactInstantOrSorcery => false
      zoneOk && !o.printed.isToken && !o.isCopy && !g.cantPlayLandCardFromZone p o &&
        g.isOnActiveTeam p && g.loggedLandsPlayed p < g.landPlaysAllowed p
    let landAct? : Option Action :=
      if !spec.landsAllowed || !canPlayLandZone then none
      else if spec.allowsFace id .front && g.isLand evalO then
        some (if spec.acceptSingle && !forAgent && spec.cleanup != .none then .accept else .cast id)
      else if spec.allowsFace id .backFace && (g.modalLandBackFaceCardDef? o).isSome then
        some (.playBackFaceLand id)
      else none
    match landAct? with
    | some act => some act
    | none =>
      if g.cantCastSpellsThisTurn p || g.castSpellsOnlyAsSorcery p ||
          g.cantCastCardFromZone p o ||
          g.splitSecondOnStack || g.combatLocksNonManaAbilities ||
          g.opponentsCantCastOnActiveTurn p then
        none
      else
        let faces : Array CastFaceKind := #[.front, .splitRight, .faceDown, .adventure, .omen, .backFace, .prototyped]
        faces.findSome? fun fk =>
          if canDefaultCastSpellFace g p spec o fk then
            match fk with
            | .front | .faceDown =>
              some (if spec.acceptSingle && !forAgent && spec.cleanup != .none then .accept else .cast id)
            | .splitRight => some (.castSplitRight id)
            | .adventure => some (.castAdventure id)
            | .omen => some (.castOmen id)
            | .backFace => some (.castBackFace id)
            | .prototyped => some (.castPrototyped id)
          else none

/-- Unified check whether `p` can legally and affordably cast `id` under `spec`
for `defaultChoiceAction`. -/
def canDefaultCastCard (g : Game) (p : PlayerId) (spec : ResolutionCastSpec)
    (id : ObjectId) : Bool :=
  (defaultResolutionCastAction? g p spec id).isSome

@[noinline] private def answerPayProposalCostPicks (gPre g : Game) (p : PlayerId)
    (sourceId : ObjectId) (kind : ProposalCostKind) (answer : ChoiceAnswer) :
    Except String Game := do
  match kind, answer with
  | .costPicks picks paid, .objects ids =>
    let some prop := g.proposedSpell | throw "No activation is being paid for"
    let some pick := picks[0]? | throw "No cost is left to pay"
    let tapSrc := prop.tapSource
    let untapSrc := prop.untapSource && !prop.untapSourcePaid
    let sacSrc :=
      prop.sacrificeSource ||
        prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      prop.discardSource ||
        prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let exileGySrc := prop.activation.any (fun a => a.cost.exileSourceFromGraveyard)
    if !(gPre.sourceStillPayable prop && gPre.canPayLife prop.caster prop.payLife) ||
        !gPre.costPicksPayable p (some sourceId)
          (costPicksWithSacrificeOther picks prop.needsSacrificeOther)
          (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
          (discardOrExileHandSource := discSrc)
          (exileGraveyardSource := exileGySrc)
          (untapSource := untapSrc) then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    if let .custom (.removeCounters _ none _ _ allowedKinds) := pick then
      g.validateRemoveCountersPick p (some sourceId) pick none ids
        (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
        (discardOrExileHandSource := discSrc)
        (exileGraveyardSource := exileGySrc)
        (untapSource := untapSrc)
        (allowedKinds := allowedKinds)
      match resolveCostCounterKinds g ids #[] allowedKinds with
      | .inl (tid, kinds, remIds, acc) =>
        return g.change (.pending (.resolutionChoice p
          (.payProposalCost sourceId (.counterKinds picks paid tid kinds remIds acc))))
      | .inr finalChosen =>
        return (← finishProposalCostPick g p prop sourceId picks pick
          (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) tapSrc sacSrc discSrc exileGySrc untapSrc)
    finishProposalCostPick g p prop sourceId picks pick ids #[] tapSrc sacSrc discSrc exileGySrc untapSrc
  | .costPicks _ false, .decline =>
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .costPicks picks true, .decline =>
    let tapSrc := gPre.proposedSpell.any (·.tapSource)
    let untapSrc := gPre.proposedSpell.any (fun p => p.untapSource && !p.untapSourcePaid)
    let sacSrc :=
      gPre.proposedSpell.any fun prop =>
        prop.sacrificeSource ||
          prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      gPre.proposedSpell.any fun prop =>
        prop.discardSource ||
          prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let exileGySrc :=
      gPre.proposedSpell.any fun prop =>
        prop.activation.any (fun a => a.cost.exileSourceFromGraveyard)
    let allPicks :=
      costPicksWithSacrificeOther picks (gPre.proposedSpell.any (·.needsSacrificeOther))
    if picks.isEmpty || !gPre.proposalCostPromptStillPayable p gPre.pending ||
        (!allPicks.isEmpty &&
          !gPre.costPicksPayable p (some sourceId) allPicks
            (tapSource := tapSrc) (sacrificeOrExileSource := sacSrc)
            (discardOrExileHandSource := discSrc)
            (exileGraveyardSource := exileGySrc)
            (untapSource := untapSrc)) then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    throw "Part of the cost is already paid; the activation can't be cancelled"
  | .costPicks .., _ => throw "Choose what to pay the cost with, or decline to cancel"
  | .counterKinds picks paid tid kinds remIds chosen, .mode idx =>
    let some k := kinds[idx]? | throw "Choose a counter kind to remove"
    let some prop := g.proposedSpell | throw "No activation is being paid for"
    let some pick := picks[0]? | throw "No cost is left to pay"
    let tapSrc := prop.tapSource
    let untapSrc := prop.untapSource && !prop.untapSourcePaid
    let sacSrc :=
      prop.sacrificeSource ||
        prop.activation.any (fun a => a.cost.sacrificeSource || a.cost.exileSourceFromBattlefield)
    let discSrc :=
      prop.discardSource ||
        prop.activation.any (fun a => a.cost.discardSource || a.cost.exileSourceFromHand)
    let exileGySrc := prop.activation.any (fun a => a.cost.exileSourceFromGraveyard)
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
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
        (.payProposalCost sourceId (.counterKinds picks paid nextTid nextKinds nextRemIds nextAcc))))
    | .inr finalChosen =>
      finishProposalCostPick g p prop sourceId picks pick
        (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) tapSrc sacSrc discSrc exileGySrc untapSrc
  | .counterKinds _ false .., .decline =>
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .counterKinds _ true .., .decline =>
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    throw "Part of the cost is already paid; the activation can't be cancelled"
  | .counterKinds _ paid .., _ =>
    if !paid then throw "Choose a counter kind to remove, or decline"
    else throw "Choose a counter kind to remove"
  | _, _ => return g

@[noinline] private def answerPayProposalCrew (gPre g : Game) (p : PlayerId)
    (sourceId abilityId : ObjectId) (n : Nat) (answer : ChoiceAnswer) :
    Except String Game := do
  match answer with
  | .objects ids =>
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
    let isSaddle := ((prop?.bind (·.activation)).map (fun a => match a.tag? with | some (.saddle _) => true | _ => false)).getD false
    let cause := some (EventCause.costPayment (if isSaddle then .saddle else .crew) p (some abilityId))
    let g := g.withProposalAction .costAction fun g =>
      g.withBatch cause fun g =>
        crew.foldl (fun g c =>
          match g.findObject? c.id with
          | some cur => g.becomeTapped cur (cause := cause)
          | none => g) g
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    let g :=
      if paused then
        g.chainWork (.finishPostStep .markNonManaCostPaid)
      else if g.proposedSpell.isSome then
        g.changeProposal (.choiceCostPaid true)
      else g
    let g := g.logMsg s!"{g.playerName p} {if isSaddle then "saddles" else "crews"} {vName}"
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
  | .decline =>
    let exclSelf :=
      ((gPre.proposedSpell.bind (·.activation)).map (fun a => crewExcludesSelf a.cost)).getD true ||
        gPre.proposedSpell.any (·.tapSource)
    let totalAvail :=
      ((gPre.creaturesControlledBy p).filter (fun c => (!exclSelf || c.id != sourceId) && !c.status.tapped)).foldl
        (fun acc c => acc + gPre.effectiveCrewPower c sourceId) 0
    if totalAvail < n || !gPre.proposalCostPromptStillPayable p gPre.pending then
      gPre.reverseProposedSpell? (resumeContinuation := true)
        (extraLog := if totalAvail < n then some s!"{gPre.playerName p} doesn't crew" else none)
    else if gPre.proposedSpell.any (·.cost.includesManaPayment) then
      throw "Part of the cost is already paid; the activation can't be cancelled"
    else
      throw "Choose creatures to tap to crew (CR 602.2b)"
  | _ => throw "Choose creatures to tap, or decline"

@[noinline] private def answerPayProposalZemoAndTeamwork (gPre g : Game) (p : PlayerId)
    (sourceId : ObjectId) (kind : ProposalCostKind) (answer : ChoiceAnswer) :
    Except String Game := do
  match kind, answer with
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
    let allCands := (((gPre.findPlayer? p).map (·.graveyard)).getD #[]).filter (fun id =>
      (gPre.findObject? id).any (fun card => isDiscardableCard card && (gPre.colors card).contains col))
    if !gPre.canPayZemoBoast p allCands col || !gPre.proposalCostPromptStillPayable p gPre.pending then
      gPre.reverseProposedSpell? (resumeContinuation := true)
        (extraLog := if !gPre.canPayZemoBoast p allCands col then some s!"{gPre.playerName p} doesn't boast" else none)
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
  | _, _ => return g

@[noinline] private def answerPayProposalSacrifice (gPre g : Game) (p : PlayerId)
    (sourceId : ObjectId) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .objects #[id] =>
    if gPre.proposedSpell.isSome && !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    let some sac := g.findObject? id | throw "no such object"
    if !g.canSacrificeAsCreatureOrArtifact p sourceId sac then
      throw s!"Can't sacrifice {g.name sac}"
    let forObject := g.proposedSpell.map (·.spellId) <|> some sourceId
    let spellPropId? :=
      g.proposedSpell.bind (fun pr => if pr.kind == .spell then some pr.spellId else none)
    let isResCastSac := g.proposedSpell.any (·.resolutionCast)
    let isTurnFaceUpSac := g.proposedSpell.any (fun pr => pr.kind.isSpecialAction)
    let g := g.withProposalAction .costAction fun g =>
      let g := g.sacrificeToGraveyard sac
        s!"{g.playerName p} sacrifices {g.name sac}"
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
        if !paused && (g.discardableHandIdsMatching prop.caster prop.discardCardPred?).isEmpty then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let nextP := Pending.resolutionChoice prop.caster (.payProposalCost prop.spellId (.discardCard prop.discardCardPred?))
        let what := match prop.discardCardPred? with | some (.hasType .land) => "a land card" | _ => "a card"
        let prompt := s!"{g.playerName prop.caster} must discard {what}"
        if paused then
          return (g.change (.consecutivePasses 0)).chainWork
            (.restorePending nextP (promptLog := some prompt))
        else
          let g := g.changes #[.pending nextP, .consecutivePasses 0]
          return g.logMsg prompt
      else if prop.needsJumpStartDiscard then
        if !paused && (g.discardableHandIds prop.caster).isEmpty then
          return (← g.reverseProposedSpell? (resumeContinuation := true))
        let nextP := Pending.resolutionChoice prop.caster (.payProposalCost prop.spellId (.discardCard none))
        let prompt := s!"{g.playerName prop.caster} must discard a card (jump-start)"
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
        | .unlockDoor rightDoor => pure (g.completeUnlockDoor prop.caster prop.spellId rightDoor)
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
  | .decline =>
    if (gPre.proposedSpell.isNone || gPre.proposalCostPromptStillPayable p gPre.pending) &&
        !(gPre.sacrificeCreatureOrArtifactChoices p sourceId).isEmpty then
      throw "You must sacrifice an artifact or creature"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | _ => throw "Choose an artifact or creature to sacrifice"

@[noinline] private def answerPayProposalDiscard (gPre g : Game) (p : PlayerId)
    (filter? : Option ObjectPred) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .discard id | .objects #[id] =>
    let some prop := gPre.proposedSpell | throw "No spell is waiting for an additional cost"
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    if let some pred := filter? then
      let some card := gPre.findObject? id | throw "no such card"
      if !EvalExpr.evalObjectPred gPre { controller := p } (.live card) pred then
        throw s!"{gPre.name card} cannot be discarded for this cost"
    let isResCast := prop.resolutionCast
    let g ← g.withProposalActionM .costAction fun g => do
      let (g, _) ← g.discardPendingCard p p id
        (cause := some (.costPayment .discard p (some prop.spellId)))
      return g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.discard id])
        (cause := some (.costPayment .discard p (some prop.spellId))))
    let paused := match g.pending with | .chooseReplacement .. => true | _ => false
    if prop.needsDiscardCard && prop.needsJumpStartDiscard then
      let g := g.change (.proposal (.needsDiscardCard false))
      if !paused && (g.discardableHandIds prop.caster).isEmpty then
        return (← g.reverseProposedSpell? (resumeContinuation := true))
      let nextP := Pending.resolutionChoice prop.caster (.payProposalCost prop.spellId (.discardCard none))
      let prompt := s!"{g.playerName prop.caster} must discard a card (jump-start)"
      if paused then
        return (g.change (.consecutivePasses 0)).chainWork
          (.restorePending nextP (promptLog := some prompt))
      else
        let g := g.changes #[.pending nextP, .consecutivePasses 0]
        return g.logMsg prompt
    let g :=
      if prop.needsDiscardCard then g.change (.proposal (.needsDiscardCard false))
      else if prop.needsJumpStartDiscard then g.change (.proposal (.needsJumpStartDiscard false))
      else g
    if prop.kind == .turnFaceUp then
      return g.completeTurnFaceUp prop.caster prop.spellId
    if let .unlockDoor rightDoor := prop.kind then
      return g.completeUnlockDoor prop.caster prop.spellId rightDoor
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
  | .decline =>
    if (gPre.proposedSpell.isNone || gPre.proposalCostPromptStillPayable p gPre.pending) &&
        !(gPre.discardableHandIdsMatching p filter?).isEmpty then
      throw "You must discard a card"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | _ => throw "Choose a card to discard"

@[noinline] private def answerPayProposalDelve (gPre g : Game) (p : PlayerId)
    (maxCards : Nat) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .decline | .objects #[] =>
    let some _ := gPre.proposedSpell | throw "No spell is waiting for delve"
    let g := g.changes #[
      .pending .none,
      .proposal (.delveDone true),
      .proposal (.delveExiled 0)]
    return g.advanceProposalWindow .afterPhyrexian
  | .objects ids =>
    let some prop := gPre.proposedSpell | throw "No spell is waiting for delve"
    if ids.toList.eraseDups.length != ids.size then
      throw "Choose each graveyard card only once for delve"
    if ids.size > maxCards then
      throw s!"You may exile at most {maxCards} card(s) with delve"
    let gy := ((g.findPlayer? p).map (·.graveyard)).getD #[]
    for id in ids do
      if !gy.contains id || !(g.findObject? id).any isDiscardableCard then
        throw "Choose cards from your graveyard to exile for delve (CR 702.66a)"
    let delveCause := EventCause.costPayment .exile p (some prop.spellId)
    let g := g.withProposalAction .costAction fun g0 => Id.run do
      let mut g0 := g0
      for id in ids do
        let (g1, _) := g0.move id .exile none (verb := some .exile) (actor := some p)
          (cause := some delveCause)
        g0 := g1
      g0 := g0.record (GameEvent.announced g0.turnNumber prop.spellId
        (costs := #[.delve ids]) (cause := some delveCause))
      return g0.logMsg s!"{g0.playerName p} exiles {ids.size} card(s) from their graveyard (delve)"
    let newCost := prop.cost.reduceGeneric ids.size
    let g := g.changes #[
      .pending .none,
      .proposal (.cost newCost),
      .proposal (.delveDone true),
      .proposal (.delveExiled ids.size)]
    return g.advanceProposalWindow .afterPhyrexian
  | _ =>
    throw s!"Choose up to {maxCards} card(s) from your graveyard to exile for delve, or decline"

@[noinline] private def answerPayProposalBeholdAndGainLife (gPre g : Game) (p : PlayerId)
    (kind : ProposalCostKind) (answer : ChoiceAnswer) : Except String Game := do
  match kind, answer with
  | .beholdQuality quality grantPriority, .objects #[id] =>
    let some prop := gPre.proposedSpell | throw "No spell is waiting for an additional cost"
    if !gPre.proposalCostPromptStillPayable p gPre.pending then
      return (← gPre.reverseProposedSpell? (resumeContinuation := true))
    let g ← g.commitProposedBehold prop quality id
    let prop' := g.proposedSpell.getD prop
    let nextStage :=
      if prop'.needsBeholdChosen.size < prop'.needsBeholdCount then .behold else .sneak
    g.finishProposedSpellCosts nextStage grantPriority
  | .beholdQuality quality _, .decline =>
    let excl := (gPre.proposedSpell.map fun pr => pr.needsBeholdChosen.push pr.spellId).getD #[]
    let creaOnly := gPre.proposedSpell.any (·.needsChooseTypeBehold > 0)
    if (gPre.proposedSpell.isNone || gPre.proposalCostPromptStillPayable p gPre.pending) &&
        !(gPre.beholdQualityCandidates p quality excl (creaturesOnly := creaOnly)).isEmpty then
      throw s!"Choose a {quality} you control or reveal a {quality} card from your hand"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .beholdQuality quality _, _ =>
    throw s!"Choose a {quality} you control or reveal a {quality} card from your hand"
  | .havePlayerGainLife amt opponents, .mode idx =>
    let some prop := gPre.proposedSpell | throw "No spell is waiting for an alternative cost"
    let some opp := opponents[idx]? | throw "Choose a legal opponent to gain life"
    if !g.stillInGame opp || g.playerCantGainLife opp then
      throw s!"{g.playerName opp} can't gain life (CR 119.7)"
    let hasAltGainLife := prop.altCostSpec?.any fun cs =>
      cs.items.any fun | .havePlayerGainLife .. => true | _ => false
    let hasEntGainLife := prop.entwinePendingCostSpec?.any fun cs =>
      cs.items.any fun | .havePlayerGainLife .. => true | _ => false
    let hasEscGainLife := prop.escalatePendingCostSpec?.any fun cs =>
      cs.items.any fun | .havePlayerGainLife .. => true | _ => false
    let (propChange, costRole) : ProposalChange × String :=
      if hasAltGainLife then
        let strippedAlt := prop.altCostSpec?.map fun cs =>
          cs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
        (.altCostSpec strippedAlt, "an alternative cost")
      else if hasEntGainLife then
        let strippedEnt := prop.entwinePendingCostSpec?.map fun cs =>
          cs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
        (.entwinePendingCostSpec strippedEnt, "an additional cost")
      else if hasEscGainLife then
        let strippedEsc := prop.escalatePendingCostSpec?.map fun cs =>
          cs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
        (.escalatePendingCostSpec strippedEsc, "an additional cost")
      else
        let strippedBb := prop.buybackPendingCostSpec?.map fun cs =>
          cs.eraseFirstItem fun | .havePlayerGainLife .. => true | _ => false
        (.buybackPendingCostSpec strippedBb, "an additional cost")
    let g := g.changes #[.pending .none, .proposal propChange]
    let g := g.withProposalAction .costAction fun g0 =>
      (g0.gainLife opp amt (cause := some (.costPayment .life prop.caster (some prop.spellId))))
        |>.logMsg s!"{g0.playerName p} has {g0.playerName opp} gain {amt} life as {costRole}"
    if let .chooseReplacement .. := g.pending then
      return g.chainWork (.finishProposedSpellCosts .finalize (!prop.resolutionCast))
    g.finishProposedSpellCosts .finalize (!prop.resolutionCast)
  | .havePlayerGainLife amt opponents, .decline =>
    if opponents.any (fun opp => gPre.stillInGame opp && !gPre.playerCantGainLife opp) then
      throw s!"Choose an opponent to gain {amt} life"
    gPre.reverseProposedSpell? (resumeContinuation := true)
  | .havePlayerGainLife amt _, _ =>
    throw s!"Choose an opponent to gain {amt} life (mode)"
  | _, _ => return g

@[noinline] private def answerPayProposalWaterbend (gPre g : Game) (p : PlayerId)
    (maxTaps : Nat) (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .decline | .objects #[] =>
    let some _ := gPre.proposedSpell | throw "No spell or ability is waiting for waterbend"
    let g := g.changes #[.pending .none, .proposal (.waterbendDone true)]
    return g.advanceProposalWindow .afterPhyrexian
  | .objects ids =>
    let some prop := gPre.proposedSpell | throw "No spell or ability is waiting for waterbend"
    if ids.toList.eraseDups.length != ids.size then
      throw "Choose each permanent only once for waterbend"
    if ids.size > maxTaps then
      throw s!"You may tap at most {maxTaps} permanent(s) for waterbend"
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      if !(o.isOnBattlefield && g.controlledBy o p && !o.status.tapped &&
          (g.isArtifact o || g.isCreature o)) then
        throw s!"{g.name o} can't be tapped for waterbend (CR 701.67a)"
      if prop.tapSource && prop.sourceId == some id then
        throw s!"{g.name o} is needed to pay \{T}"
    let wbCause := EventCause.costPayment .waterbend p (some prop.spellId)
    let g := g.withProposalAction .costAction fun g0 =>
      g0.withBatch (some wbCause) fun gB =>
        ids.foldl (fun acc id =>
          match acc.findObject? id with
          | some o => acc.becomeTapped o (cause := some wbCause)
          | none => acc) gB
    let newCost := prop.cost.reduceGeneric ids.size
    let newCap := prop.waterbendGenericCap - ids.size
    let g := g.changes #[
      .pending .none,
      .proposal (.cost newCost),
      .proposal (.waterbendGenericCap newCap),
      .proposal (.waterbendTapIds (prop.waterbendTapIds ++ ids)),
      .proposal (.waterbendDone true)]
    return g.advanceProposalWindow .afterPhyrexian
  | _ =>
    throw s!"Choose up to {maxTaps} untapped artifact(s)/creature(s) to tap for waterbend, or decline"

@[noinline] private def answerPayProposalHarmonizeTap (gPre g : Game) (p : PlayerId)
    (answer : ChoiceAnswer) : Except String Game := do
  match answer with
  | .decline | .objects #[] =>
    let some _ := gPre.proposedSpell | throw "No spell is waiting for harmonize"
    let g := g.changes #[.pending .none, .proposal (.harmonizeTapDone true)]
    return g.advanceProposalWindow .afterPhyrexian
  | .objects #[cid] =>
    let some prop := gPre.proposedSpell | throw "No spell is waiting for harmonize"
    let some o := g.findObject? cid | throw "no such object"
    if !(o.isOnBattlefield && g.controlledBy o p && !o.status.tapped && g.isCreature o) then
      throw s!"{g.name o} can't be tapped for harmonize (CR 702.180a)"
    let red := (g.power o).toNat
    let oName := g.name o
    let harmCause := EventCause.costPayment .tap p (some prop.spellId)
    let g := g.withProposalAction .costAction fun g0 =>
      match g0.findObject? cid with
      | some cur =>
        (g0.becomeTapped cur (cause := some harmCause)).logMsg
          s!"{g0.playerName p} taps {oName} to reduce the harmonize cost by \{{red}} (CR 702.180a)"
      | none => g0
    let newCost := prop.cost.reduceGeneric red
    let g := g.changes #[
      .pending .none,
      .proposal (.cost newCost),
      .proposal (.harmonizeTapDone true),
      .proposal (.harmonizeTapId (some cid))]
    return g.advanceProposalWindow .afterPhyrexian
  | _ =>
    throw "Choose up to one untapped creature you control to tap for harmonize, or decline"

@[noinline] private def answerPayProposalSacDiscardBehold (gPre g : Game) (p : PlayerId)
    (sourceId : ObjectId) (kind : ProposalCostKind) (answer : ChoiceAnswer) :
    Except String Game := do
  match kind with
  | .sacrificeArtifactOrCreature => answerPayProposalSacrifice gPre g p sourceId answer
  | .discardCard filter? => answerPayProposalDiscard gPre g p filter? answer
  | .delve maxCards => answerPayProposalDelve gPre g p maxCards answer
  | .waterbend maxTaps => answerPayProposalWaterbend gPre g p maxTaps answer
  | .harmonizeTap => answerPayProposalHarmonizeTap gPre g p answer
  | .beholdQuality .. | .havePlayerGainLife .. =>
    answerPayProposalBeholdAndGainLife gPre g p kind answer
  | _ => return g

/-- Handle `ResolutionChoice.payProposalCost` for all `ProposalCostKind` forms
(CR 601.2h / 602.2b / 701.4b / 701.67 / 702.66 / 702.122 / 702.180 / 702.194). -/
def answerPayProposalCost (gPre g : Game) (p : PlayerId)
    (sourceId : ObjectId) (kind : ProposalCostKind) (answer : ChoiceAnswer) :
    Except String Game :=
  let answer : ChoiceAnswer :=
    match kind, answer with
    | .costPicks .., .discard id => .objects #[id]
    | _, a => a
  match kind with
  | .costPicks .. | .counterKinds .. =>
    answerPayProposalCostPicks gPre g p sourceId kind answer
  | .crew abilityId n =>
    answerPayProposalCrew gPre g p sourceId abilityId n answer
  | .zemoBoastExile .. | .teamworkCreatures .. =>
    answerPayProposalZemoAndTeamwork gPre g p sourceId kind answer
  | .sacrificeArtifactOrCreature | .discardCard _ | .beholdQuality ..
  | .delve .. | .waterbend .. | .harmonizeTap | .havePlayerGainLife .. =>
    answerPayProposalSacDiscardBehold gPre g p sourceId kind answer

end Game
end Mtg.Engine
