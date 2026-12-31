import Mtg.Engine.Game.Casting
import Mtg.Engine.Game.ProposalReversal.ControlCleanup
import Mtg.Engine.Game.Pumps

/-!
# Interpreter Shared Helpers & `StepOutcome` Summarization

Shared context evaluation, target-slot CR 608.2b validation, CR 614.6 event-slice
`StepOutcome` summarization, play-permission grants, and post-entry helpers used
across all `Mtg.Engine.Game.Interpreter.*` action-family modules.
-/

namespace Mtg.Engine
namespace Game

/-! ### CR 614.6 Event-Slice `StepOutcome` Summarization -/

private def pushUniq {α : Type} [BEq α] (xs : Array α) (x : α) : Array α :=
  if xs.contains x then xs else xs.push x

/-- Whether `e` matches `eid` for CR 608.2c / 614.6 `StepOutcome` summarization:
excludes `.stateBased`, `.turnBased`, and CR 708.9 `.gameRule .faceDownReveal` causes
and lower `EffectId`s. -/
def stepOutcomeCauseMatches (eid : EffectId) (e : GameEvent) : Bool :=
  match e.cause? with
  | none => true
  | some c =>
    match c.oneShotEffectId? with
    | some id => id.raw >= eid.raw
    | none =>
      match c with
      | .stateBased _ | .turnBased _ | .gameRule .faceDownReveal => false
      | _ => true

/-- Fold one matching `GameEvent` into `(out, movedByPlayer)` for `summarizeStepOutcome`. -/
def summarizeStepOutcomeEvent (state : StepOutcome × Array (PlayerId × Nat)) (e : GameEvent)
    (controller? : Option PlayerId := none) :
    StepOutcome × Array (PlayerId × Nat) :=
  let (out, movedByPlayer) := state
  match e.change with
  | .engine _ => (out, movedByPlayer)
  | .rules r =>
    match r with
    | .zone (.moved before after fromZone toZone _ actor? _ _ meldSec) =>
      let sameLibrary := match fromZone, toZone with
        | .library p1, .library p2 => p1 == p2
        | _, _ => false
      if sameLibrary then (out, movedByPlayer)
      else
      let who := actor?.getD before.owner
      let (movedByPlayer', nextCount) :=
        if meldSec then (movedByPlayer, out.maxMovedPerPlayer)
        else
          match h : movedByPlayer.findIdx? (·.1 == who) with
          | some idx =>
            have hi : idx < movedByPlayer.size := (Array.findIdx?_eq_some_iff_getElem.mp h).1
            let nc := (movedByPlayer[idx]'hi).2 + 1
            (movedByPlayer.set idx (who, nc) hi, nc)
          | none =>
            (movedByPlayer.push (who, 1), 1)
      let objs :=
        match after.id.orElse (fun _ => before.id) with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      let pw := if meldSec then 0 else (before.power.orElse (fun _ => after.power)).getD 0
      -- CR 713.8e: A melded permanent leaving the battlefield counts as 1 object/permanent
      -- (`movedCount`) and 2 physical cards (`movedCardsCount?`).
      -- CR 111.6 / 707.2 / 707.10: Tokens and non-battlefield spell/card copies are not cards,
      -- while a nontoken permanent under a Layer 1 copy effect on the battlefield is still a card
      -- (matching `viewIsCard` in `EvalExprViews.lean`).
      let isNonCard (eo : EventObject) (z : Zone) : Bool :=
        eo.token || (z != .battlefield && eo.isCopy)
      let isCard := !isNonCard before fromZone && !isNonCard after toZone
      let fromHand := match fromZone with | .hand _ => true | _ => false
      let toGy := match toZone with | .graveyard _ => true | _ => false
      ({ out with
        movedCount := if meldSec then out.movedCount else out.movedCount + 1
        movedCardsCount? := some (out.movedCardsCount?.getD 0 + if isCard then 1 else 0)
        movedFromHandCount := out.movedFromHandCount + if isCard && fromHand then 1 else 0
        movedToGraveyardCount := out.movedToGraveyardCount + if isCard && toGy then 1 else 0
        maxMovedPerPlayer := max out.maxMovedPerPlayer nextCount
        objects := objs
        sumPower := out.sumPower + pw
        succeeded := true }, movedByPlayer')
    | .zone (.created eo _) =>
      let objs :=
        match eo.id with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      let isTempExileCopy := eo.zone == .exile && eo.isCopy
      ({ out with
        createdCount := out.createdCount + 1
        objects := objs
        sumPower := out.sumPower + eo.power.getD 0
        succeeded := out.succeeded || !isTempExileCopy }, movedByPlayer)
    | .damage (.dealt pkts) =>
      let out' := pkts.foldl (fun acc pkt =>
        if pkt.amount > 0 then
          let acc := { acc with damageDealt := acc.damageDealt + pkt.amount, succeeded := true }
          match pkt.recipient with
          | .permanent eo | .battle eo =>
            match eo.id with
            | some oid => { acc with objects := pushUniq acc.objects oid }
            | none => acc
          | .player pid =>
            { acc with players := pushUniq acc.players pid }
        else acc) out
      (out', movedByPlayer)
    | .life (.gained p n) =>
      if n > 0 then
        ({ out with
          lifeChanged := out.lifeChanged + Int.ofNat n
          players := pushUniq out.players p
          succeeded := true }, movedByPlayer)
      else (out, movedByPlayer)
    | .life (.lost p n _ _) =>
      if n > 0 then
        ({ out with
          lifeChanged := out.lifeChanged + Int.ofNat n
          controllerLifeLost :=
            if controller? == some p then out.controllerLifeLost + Int.ofNat n
            else out.controllerLifeLost
          players := pushUniq out.players p
          succeeded := true }, movedByPlayer)
      else (out, movedByPlayer)
    | .permanent (.counters (.object eo) _ (.put n) _)
    | .permanent (.counters (.object eo) _ (.removed n) _) =>
      if n > 0 then
        let objs :=
          match eo.id with
          | some oid => pushUniq out.objects oid
          | none => out.objects
        ({ out with
          countersChanged := out.countersChanged + Int.ofNat n
          objects := objs
          succeeded := true }, movedByPlayer)
      else (out, movedByPlayer)
    | .permanent (.counters (.player p) _ (.put n) _)
    | .permanent (.counters (.player p) _ (.removed n) _) =>
      if n > 0 then
        ({ out with
          countersChanged := out.countersChanged + Int.ofNat n
          players := pushUniq out.players p
          succeeded := true }, movedByPlayer)
      else (out, movedByPlayer)
    | .permanent (.tapped eo _ _) | .permanent (.untapped eo) =>
      let objs :=
        match eo.id with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      ({ out with movedCount := out.movedCount + 1, objects := objs, succeeded := true }, movedByPlayer)
    | .permanent (.phasedOut eo _) =>
      let objs :=
        match eo.id with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      ({ out with movedCount := out.movedCount + 1, objects := objs, succeeded := true }, movedByPlayer)
    | .permanent (.transformed eo _) | .permanent (.turnedFaceUp eo _) | .permanent (.turnedFaceDown eo)
    | .permanent (.phasedIn eo _)
    | .permanent (.designation eo _ true) =>
      let objs :=
        match eo.id with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      ({ out with objects := objs, succeeded := true }, movedByPlayer)
    | .permanent (.attached _ hostId) =>
      ({ out with succeeded := true, objects := pushUniq out.objects hostId }, movedByPlayer)
    | .combat (.removedFromCombat eo) =>
      let objs :=
        match eo.id with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      ({ out with objects := objs, succeeded := true }, movedByPlayer)
    | .player (.surveilled p top ..) =>
      ({ out with
        players := pushUniq out.players p
        putOnTopCount := out.putOnTopCount + top.size
        succeeded := true }, movedByPlayer)
    | .player (.scried p ..) | .player (.fatesealed p ..)
    | .player (.proliferated p ..) | .player (.timeTraveled p ..) | .player (.ringTempted p ..) =>
      ({ out with players := pushUniq out.players p, succeeded := true }, movedByPlayer)
    | .player (.searched p _ found) =>
      let objs := found.foldl pushUniq out.objects
      ({ out with
        players := pushUniq out.players p
        objects := objs
        succeeded := out.succeeded || !found.isEmpty }, movedByPlayer)
    | .player (.revealed p ids) =>
      let objs := ids.foldl pushUniq out.objects
      ({ out with
        players := pushUniq out.players p
        objects := objs
        movedCount := out.movedCount + ids.size
        revealedCount := out.revealedCount + ids.size
        succeeded := out.succeeded || !ids.isEmpty }, movedByPlayer)
    | .stackObject (.copied _ copy _) =>
      let objs :=
        match copy.id with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      ({ out with createdCount := out.createdCount + 1, objects := objs, succeeded := true }, movedByPlayer)
    | .cast (.spellCast eo p _) =>
      let objs :=
        match eo.id with
        | some oid => pushUniq out.objects oid
        | none => out.objects
      ({ out with players := pushUniq out.players p, objects := objs, succeeded := true }, movedByPlayer)
    | _ => (out, movedByPlayer)

/-- Apply `override?` to summarized `out`: `some {}` returns `{}`, while any
non-empty `ov` merges with `out` preserving `succeeded`, `chosenName?`, and
taking `max` on count/damage fields. -/
def mergeStepOutcomeResult (out : StepOutcome) (override? : Option StepOutcome) : StepOutcome :=
  match override? with
  | none => out
  | some ov =>
    if ov == {} then {}
    else
      { objects := if ov.objects.isEmpty then out.objects else ov.objects
        players := if ov.players.isEmpty then out.players else ov.players
        secondaryPlayers := if ov.secondaryPlayers.isEmpty then out.secondaryPlayers else ov.secondaryPlayers
        movedCount := max out.movedCount ov.movedCount
        movedCardsCount? :=
          match out.movedCardsCount?, ov.movedCardsCount? with
          | _, some n => some (max (out.movedCardsCount?.getD 0) n)
          | some m, none => some m
          | none, none => none
        revealedCount := max out.revealedCount ov.revealedCount
        maxMovedPerPlayer := max out.maxMovedPerPlayer ov.maxMovedPerPlayer
        createdCount := max out.createdCount ov.createdCount
        damageDealt := max out.damageDealt ov.damageDealt
        excessDamage := max out.excessDamage ov.excessDamage
        lifeChanged := if ov.lifeChanged != 0 then ov.lifeChanged else out.lifeChanged
        countersChanged := if ov.countersChanged != 0 then ov.countersChanged else out.countersChanged
        sumPower := if ov.sumPower != 0 then ov.sumPower else out.sumPower
        chosenNumber := if ov.chosenNumber != 0 then ov.chosenNumber else out.chosenNumber
        chosenSubtype? := ov.chosenSubtype?.orElse (fun _ => out.chosenSubtype?)
        chosenCardType? := ov.chosenCardType?.orElse (fun _ => out.chosenCardType?)
        chosenColor? := ov.chosenColor?.orElse (fun _ => out.chosenColor?)
        chosenParity? := ov.chosenParity?.orElse (fun _ => out.chosenParity?)
        chosenName? := ov.chosenName?.orElse (fun _ => out.chosenName?)
        chosenKeywords := if ov.chosenKeywords.isEmpty then out.chosenKeywords else ov.chosenKeywords
        dieResult := if ov.dieResult != 0 then ov.dieResult else out.dieResult
        oddCount := max out.oddCount ov.oddCount
        evenCount := max out.evenCount ov.evenCount
        rolledSixCount := max out.rolledSixCount ov.rolledSixCount
        matchingManaValueCount := max out.matchingManaValueCount ov.matchingManaValueCount
        movedFromHandCount := max out.movedFromHandCount ov.movedFromHandCount
        movedToGraveyardCount := max out.movedToGraveyardCount ov.movedToGraveyardCount
        putOnTopCount := max out.putOnTopCount ov.putOnTopCount
        headsCount := max out.headsCount ov.headsCount
        optACount := max out.optACount ov.optACount
        optBCount := max out.optBCount ov.optBCount
        succeeded := out.succeeded || ov.succeeded
        clashWon := out.clashWon || ov.clashWon
        controllerLifeLost := if ov.controllerLifeLost != 0 then ov.controllerLifeLost else out.controllerLifeLost
        chosenSubtypes := if ov.chosenSubtypes.isEmpty then out.chosenSubtypes else ov.chosenSubtypes
        chosenLandOrNonland? := ov.chosenLandOrNonland?.orElse (fun _ => out.chosenLandOrNonland?)
        chosenDirectionRight? := ov.chosenDirectionRight?.orElse (fun _ => out.chosenDirectionRight?) }

/-- Summarize post-replacement `RulesEvent`s recorded in `g.events[startIdx..]`
whose `EventCause.oneShotEffectId?` matches `eid` (CR 608.2c / 614.6). Events
explicitly tagged with a different `EffectId` are excluded; untagged events from
interactive sub-choices inside the bound scope are included when no other
`EffectId` claims them. `override?` merges explicit choice/excess metadata. -/
def summarizeStepOutcome (g : Game) (startIdx : Nat) (eid : EffectId)
    (override? : Option StepOutcome := none) (controller? : Option PlayerId := none) : StepOutcome :=
  let slice := g.events.extract (min startIdx g.events.size) g.events.size
  let (out, _) := slice.foldl (fun st e =>
    if stepOutcomeCauseMatches eid e then summarizeStepOutcomeEvent st e controller? else st) ({}, #[])
  mergeStepOutcomeResult out override?

/-! ### Target Slot Construction & CR 608.2b Validation -/

/-- Partition flat announced `targets` into per-slot arrays using `spec` and
`skippedOptionalSlots`, validating each target against its slot at resolution
entry (CR 608.2b). Returns `(legalSlots, illegalTargets)`. -/
def buildLegalTargetSlots (g : Game) (controller : PlayerId) (spec : TargetSpec)
    (targets : Array Target) (sourceId : Option ObjectId)
    (skipped : Array Nat := #[]) : Array (Array Target) × Array Target := Id.run do
  let stackSelf := g.resolvingAbility.orElse (fun _ => g.resolvingSpell)
  if spec.slots.isEmpty then
    return (#[targets], #[])
  let posIndices := Game.activeTargetPosIndices spec targets skipped
  let announcedSlots := Game.targetSlotsForPosIndices spec posIndices targets
  let numSlots := spec.slots.size
  let mut slotsOut : Array (Array Target) := Array.replicate numSlots #[]
  let mut illegals : Array Target := #[]
  let isLegalInSlot (slot : TargetSlot) (t : Target) : Bool :=
    let legal := g.legalTargetsForSlot controller slot sourceId stackSelf announcedSlots
    legal.contains t ||
      (g.stack.isEmpty && slot.targetsStackSpell &&
        match t with
        | .card id => (g.findObject? id).any (·.zone == .stack)
        | _ => false)
  for idx in [0:targets.size] do
    if let some t := targets[idx]? then
      let pos := posIndices[idx]?.getD idx
      let si := if !spec.isMultiSlot then 0 else spec.slotIndexOfPos pos
      let slot := spec.slots[si]?.getD (spec.slotAtPos pos)
      if isLegalInSlot slot t then
        slotsOut := slotsOut.modify si (·.push t)
      else if skipped.isEmpty && spec.isMultiSlot && slot.allowsZero &&
          (slotsOut[si]?.getD #[]).isEmpty &&
          (announcedSlots[si + 1]?.getD #[]).isEmpty &&
          (spec.slots[si + 1]?.any fun nextSlot => isLegalInSlot nextSlot t) then
        slotsOut := slotsOut.modify (si + 1) (·.push t)
      else
        illegals := illegals.push t
  if !spec.constraintPosGroups.isEmpty then
    let hasLiveOrLki : Target → Bool
      | .player _ => true
      | .permanent oid | .card oid =>
        (g.findObject? oid).isSome || (GameEvent.lastKnownBefore? g.events oid).isSome
    let allPairs : Array (Nat × Target) :=
      targets.mapIdx fun i t => (posIndices[i]?.getD i, t)
    let mut badSlots : Array Nat := #[]
    for (gc, grp) in spec.constraintPosGroups do
      let allInGrp :=
        (if !spec.isMultiSlot then targets
         else allPairs.filterMap fun (s, t) => if grp.contains s then some t else none).filter hasLiveOrLki
      if !allInGrp.isEmpty && !g.satisfiesGroupConstraint controller sourceId gc allInGrp (useLki := true) then
        for pos in grp do
          let si := if !spec.isMultiSlot then 0 else spec.slotIndexOfPos pos
          if !badSlots.contains si then
            badSlots := badSlots.push si
    for si in badSlots do
      if hsi : si < slotsOut.size then
        for t in slotsOut[si]'hsi do
          if !illegals.contains t then
            illegals := illegals.push t
        slotsOut := slotsOut.set si #[] hsi
  return (slotsOut, illegals)

/-! ### Evaluation Helpers for `InterpCtx` -/

def interpCause (g : Game) (ctx : InterpCtx) : EventCause :=
  if ctx.oneShotEffectId.raw != 0 then
    .oneShotEffect (some ctx.oneShotEffectId) ctx.sourceId (some ctx.controller)
  else
    g.resolveOptionalCause none (fallbackSrc := ctx.sourceId) (fallbackCtrl := some ctx.controller)

def interpEnv (g : Game) (ctx : InterpCtx) : EvalEnv :=
  let base := EvalEnv.ofInterpCtx g ctx
  let srcSnap0 :=
    ctx.sourceSnapshot.orElse fun _ => ctx.sourceId.bind g.lastKnownBefore?
  let srcSnap :=
    match ctx.lastKnownPower, ctx.lastKnownToughness with
    | none, none => srcSnap0
    | p?, t? =>
      match srcSnap0 with
      | some eo =>
        some { eo with
          power := p?.orElse (fun _ => eo.power)
          toughness := t?.orElse (fun _ => eo.toughness) }
      | none =>
        some { (default : EventObject) with
          id := ctx.sourceId, owner := ctx.controller, controller := some ctx.controller,
          types := #[.creature], power := p?, toughness := t? }
  let trigSnap :=
    ctx.triggerSubjectSnapshot.orElse fun _ => ctx.triggerSubjectId.bind g.lastKnownBefore?
  let costPaid :=
    if !base.costPaidObjects.isEmpty then base.costPaidObjects
    else (g.resolvingAbility.map g.boastExiledOf).getD #[]
  let eventAmt :=
    if ctx.lastKnownPower.isSome then base.eventAmount
    else (g.resolvingAbility.bind g.lastKnownPowerOf?).getD base.eventAmount
  { base with
    sourceSnapshot := srcSnap
    triggerSubjectSnapshot := trigSnap
    costPaidObjects := costPaid
    eventAmount := eventAmt }

def evalInterpCountRange (g : Game) (env : EvalEnv) (r : ExprCountRange) : Nat × Nat :=
  match r with
  | .exact v =>
    let n := (EvalExpr.evalValue g env v).toNat
    (n, n)
  | .upTo v => (0, (EvalExpr.evalValue g env v).toNat)
  | .between lo hi =>
    ((EvalExpr.evalValue g env lo).toNat, (EvalExpr.evalValue g env hi).toNat)
  | .anyNumber => (0, 1000)

def resolveDestPlayer (g : Game) (env : EvalEnv) (o : GameObject) (who : DestOwnerSpec) :
    PlayerId :=
  match who with
  | .owner => o.owner
  | .controller => env.controller
  | .player pe => (EvalExpr.evalPlayer g env pe)[0]?.getD env.controller

private def viewToLiveObject? (g : Game) : ObjectView → Option GameObject
  | .live o => some o
  | .lki eo =>
    -- CR 406.3a: `inZones .exile` emits stripped `.lki` views for face-down exiled cards so
    -- predicates cannot inspect hidden characteristics; resolve back to the live exiled
    -- `GameObject` when an effect acts on the matched cards (e.g. Flamewar, Brash Veteran).
    if eo.zone == .exile && eo.faceDown then
      eo.id.bind fun oid => (g.findObject? oid).filter (fun o => o.zone == .exile && o.status.faceDown)
    else none

def resolveLiveObjects (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Array GameObject :=
  match expr with
  | .inZones zs _ =>
    if zs.zones.contains .exile then
      (EvalExpr.evalObjects g env expr).filterMap (viewToLiveObject? g)
    else
      (EvalExpr.evalObjects g env expr).filterMap ObjectView.live?
  | _ => (EvalExpr.evalObjects g env expr).filterMap ObjectView.live?

/-- Like `resolveLiveObjects`, with `Game.spellCouldTargetPerm` wired so expressions using
`ObjectPred.couldBeTargetedByTriggerSpell` run through `Game.targetSpecOf` and
`Game.validTargetArrayForEntry` / `Game.legalTargetsForSlot` (Exterminator Magmarch). -/
def resolveLiveObjectsWithTargeting (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Array GameObject :=
  match expr with
  | .inZones zs _ =>
    if zs.zones.contains .exile then
      (EvalExpr.evalObjectsWith EvalExpr.fullTargetingOps g env expr).filterMap (viewToLiveObject? g)
    else
      (EvalExpr.evalObjectsWith EvalExpr.fullTargetingOps g env expr).filterMap ObjectView.live?
  | _ => (EvalExpr.evalObjectsWith EvalExpr.fullTargetingOps g env expr).filterMap ObjectView.live?

def resolveObjectIds (g : Game) (env : EvalEnv) (expr : ObjectExpr) : Array ObjectId :=
  (EvalExpr.evalObjects g env expr).filterMap ObjectView.id?

def relaxSpellKindForCastFilterTransform : ExprTransform := {
  onObjectPred := fun
    | .isKind .spell => .not (.hasType .land)
    | p => p
}

/-- Evaluate a cast/play eligibility filter (`GrantPlayPermSpec.filter?`) against
a card outside the stack: `.isKind .spell` (which normally checks `zone == .stack`)
is relaxed to `.not (.hasType .land)` so effects like Captain Benjamin Sisko
("cast any number of spells with mana value ...") match castable nonland cards
before they are put onto the stack (CR 112.1 / 601.2). -/
def evalCastFilter (g : Game) (env : EvalEnv) (o : GameObject) (pred : ObjectPred) : Bool :=
  EvalExpr.evalObjectPred g env (.live o)
    (relaxSpellKindForCastFilterTransform.mapObjectPred pred)

/-- Split any top-level zone/object filter predicate off a cast-candidate
`ObjectExpr` so resolution-time cast eligibility can evaluate the predicate
against each castable face (front, Adventure, Omen, modal back face, prototype)
instead of rejecting a card based solely on its front face
(CR 601.2 / 712.8 / 715.3 / 718.3 / 721.3). -/
def splitCastCandidateExpr : ObjectExpr → ObjectExpr × Option ObjectPred
  | .inZones zs pred =>
    if pred == .anyObject then (.inZones zs .anyObject, none)
    else (.inZones zs .anyObject, some pred)
  | .filter inner pred =>
    let (base, innerPred?) := splitCastCandidateExpr inner
    match innerPred? with
    | none => (base, some pred)
    | some p0 => (base, some (.all #[p0, pred]))
  | other => (other, none)

/-- Return the castable/playable `CastFaceKind`s of `o` that satisfy `extraPred?`,
`permSpec` (`filter?`, `landsAllowed`, `asAdventureOnly`, `freeCast`,
`payLifeInsteadOfMana`), and optional mana-value bounds (`maxMv?`,
`lesserRefMv?`) (CR 601.2 / 712.8 / 715.3 / 718.3 / 721.3). -/
def matchingCastFaces (g : Game) (env : EvalEnv) (o : GameObject)
    (extraPred? : Option ObjectPred) (permSpec : GrantPlayPermSpec)
    (maxMv? : Option Nat := none) (lesserRefMv? : Option Nat := none)
    (allowCopies : Bool := false) : Array CastFaceKind :=
  let evalO := Game.unmaskExiledForPlay o
  let bc := g.playBaseCard o
  let castableOrCopy :=
    isCastableObject o ||
      (allowCopies && o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield)
  let forcedPerm := permSpec.freeCast || permSpec.payLifeInsteadOfMana
  let kwFace := { bc with keywords := g.currentKeywords evalO }
  let canMorph :=
    kwFace.morphCost?.isSome && !forcedPerm && !g.spellNameForbidden ""
  let faceMatchesPreds (faceObj : GameObject) : Bool :=
    extraPred?.all (evalCastFilter g env faceObj) &&
    permSpec.filter?.all (evalCastFilter g env faceObj)
  let altFaceObj (fk : CastFaceKind) (f : CardDef) : GameObject :=
    { evalO with
      printed := f
      status := { evalO.status with transformed := false, faceDown := false }
      adventurerCard := if fk == .adventure || fk == .omen then some bc else none
      unprototypedCard := if fk == .prototyped then some bc else none }
  let spellMvOk (face? : Option CardDef) : Bool :=
    let mv := g.faceManaValue o face?
    maxMv?.all (mv ≤ ·) && lesserRefMv?.all (mv < ·)
  Id.run do
    let mut out : Array CastFaceKind := #[]
    if !permSpec.asAdventureOnly then
      if bc.isSplitCard then
        let lf := bc.leftSplitCardDef
        if castableOrCopy && !lf.isLand && spellMvOk (some lf) && faceMatchesPreds (altFaceObj .front lf) then
          out := out.push .front
        if let some rf := bc.rightSplitCardDef? then
          if castableOrCopy && !rf.isLand && spellMvOk (some rf) && faceMatchesPreds (altFaceObj .splitRight rf) then
            out := out.push .splitRight
      else
        let frontLand := g.isLand evalO
        let frontPlayLand := frontLand && permSpec.landsAllowed && !o.isCopy && !o.printed.isToken
        let frontCastSpell := !frontLand && castableOrCopy && spellMvOk none
        if (frontPlayLand && faceMatchesPreds evalO) ||
            (frontCastSpell && faceMatchesPreds evalO) then
          out := out.push .front
      let frontMorph :=
        castableOrCopy && canMorph &&
          maxMv?.all (0 ≤ ·) && lesserRefMv?.all (0 < ·) &&
          (let fd := morphCharacteristicFace kwFace.disguiseCost?.isSome
           faceMatchesPreds { evalO with
             printed := fd
             status := { evalO.status with transformed := false, faceDown := false } })
      if frontMorph then
        out := out.push .faceDown
    if castableOrCopy then
      if let some adv := bc.adventure then
        let f := adv.toCardDef
        if !f.isLand && spellMvOk (some f) && faceMatchesPreds (altFaceObj .adventure f) then
          out := out.push .adventure
    if !permSpec.asAdventureOnly && castableOrCopy then
      if let some om := bc.omenFace then
        let f := om.toCardDef
        if !f.isLand && spellMvOk (some f) && faceMatchesPreds (altFaceObj .omen f) then
          out := out.push .omen
    if !permSpec.asAdventureOnly then
      if let some bf := g.modalBackFaceCardDef? o then
        if castableOrCopy && !bf.isLand && spellMvOk (some bf) && faceMatchesPreds (altFaceObj .backFace bf) then
          out := out.push .backFace
      else if permSpec.landsAllowed && !o.isCopy && !o.printed.isToken then
        if let some lbf := g.modalLandBackFaceCardDef? o then
          if faceMatchesPreds (altFaceObj .backFace lbf) then
            out := out.push .backFace
    if !permSpec.asAdventureOnly && castableOrCopy then
      if let some (mc, pw, tw) := bc.prototypeSpec? then
        let f := bc.prototypedCardDef mc pw tw
        if !f.isLand && spellMvOk (some f) && faceMatchesPreds (altFaceObj .prototyped f) then
          out := out.push .prototyped
    return out

/-- Resolve an optional explicit player expression (`copier?`, `beneficiary?`) to a living
player, defaulting to `fallback` only when `pe?` is `none`. When `pe?` is `some pe`, an
empty evaluation or all-departed result returns `none` rather than falling back to
`fallback` (CR 800.4a). -/
def resolveLivingPlayerOpt (g : Game) (env : EvalEnv) (pe? : Option PlayerExpr)
    (fallback : PlayerId) : Option PlayerId :=
  match pe? with
  | none => if g.stillInGame fallback then some fallback else none
  | some pe => (EvalExpr.evalPlayer g env pe).find? g.stillInGame

/-- Resolve a `MoveChoiceSpec.chooser` to a living player, returning `none` if the
resolved chooser has left the game or an explicit `.player pe` evaluates to empty
(CR 800.4a / 800.4g). -/
def resolveLivingMoveChooser (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser : DestOwnerSpec) : Option PlayerId :=
  match chooser with
  | .controller | .owner =>
    if g.stillInGame ctx.controller then some ctx.controller else none
  | .player pe => (EvalExpr.evalPlayer g env pe).find? g.stillInGame

def resolvePlayPerm (g : Game) (env : EvalEnv) (spec : GrantPlayPermSpec)
    (beneficiaryOverride? : Option PlayerId := none) :
    PlayPermission × EffectDuration :=
  let dur := (EvalExpr.evalDuration g env spec.duration).getD .untilEndOfTurn
  let whileEx :=
    match spec.duration with
    | .whileInZone _ .exile | .indefinite => true
    | _ =>
      match dur with | .whileInZone _ .exile | .indefinite => true | _ => false
  let reqSub? : Option CardSubtype :=
    match spec.condition? with
    | some (.exists (.inZones .battlefield (.all #[.hasSubtype (.literal sub), .controlledBy .you]))) =>
      some sub
    | _ => none
  let reqCond? : Option (Condition × Option ObjectId) :=
    if reqSub?.isSome then none
    else spec.condition?.map (·, env.sourceId)
  let beneficiary :=
    beneficiaryOverride?.getD
      ((spec.beneficiary?.bind fun pe => (EvalExpr.evalPlayer g env pe).find? g.stillInGame).getD env.controller)
  let maxMv? := spec.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
  let perm : PlayPermission := {
    player := beneficiary
    whileExiled := whileEx
    withoutManaCost := spec.freeCast
    payLifeEqualManaValue := spec.payLifeInsteadOfMana
    anyMana := spec.anyManaColor || spec.anyManaType
    requireSubtype := reqSub?
    requireCondition? := reqCond?
    ignoreTiming := spec.castNow
    landsAllowed := spec.landsAllowed && !spec.waterbendManaValue && spec.altCost?.isNone
    allowLandsWithoutManaCost := spec.landsAllowed && spec.freeCast && !spec.waterbendManaValue && spec.altCost?.isNone
    extraGenericCost :=
      if spec.extraGenericCostOpponentOnly && (beneficiary == env.controller || g.areTeammates env.controller beneficiary) then 0
      else spec.extraGenericCost
    reduceGenericCost := spec.reduceGenericCost
    asAdventureOnly := spec.asAdventureOnly
    grantCreatureHasteAndEndStepSacrifice := spec.grantCreatureHasteAndEndStepSacrifice
    bottomOfLibraryOnGraveyard := spec.bottomOfLibraryOnGraveyard
    waterbendManaValue := spec.waterbendManaValue
    duringYourTurnOnly := spec.duringYourTurnOnly
    altCost? := spec.altCost?
    landEntersTapped := spec.landEntersTapped
    afterTurn := if spec.afterCurrentTurn then some g.turnNumber else none
    maxManaValue? := maxMv?
    filter? := spec.filter?
    optionalFreeCastFilter? := spec.optionalFreeCastFilter?
    mayLookAt := spec.mayLookAt
    faceDown := spec.mayLookAt
    ownerDrawsOnPlay := spec.ownerDrawsOnPlay
    dealDamageToEachPlayerOnPlay := spec.dealDamageToEachPlayerOnPlay
    dealDamageSourceId? := env.sourceId
    grantKeywords := spec.grantKeywords
  }
  (perm, dur)

def grantPlayPermToMoved (g : Game) (env : EvalEnv) (fromId : ObjectId)
    (spec : GrantPlayPermSpec) (cause : EventCause) : Game :=
  if spec.maxCasts? == some 0 then g
  else
  match resolveLivingPlayerOpt g env spec.beneficiary? env.controller with
  | none => g
  | some beneficiary =>
  (g.followMovedAllToZone fromId (· == .exile)).foldl (fun g moved =>
    let (perm0, dur0) := resolvePlayPerm g env spec (beneficiaryOverride? := some beneficiary)
    let perm0 :=
      if moved.status.faceDown then { perm0 with mayLookAt := true, faceDown := true }
      else perm0
    let maxMv? := spec.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
    let lesserMvOk : Bool :=
      if !spec.lesserMvThanOwnedCard || moved.owner == beneficiary then true
      else
        let sameCause (c : EventCause) : Bool :=
          c == cause ||
            match cause.oneShotEffectId?, c.oneShotEffectId? with
            | some a, some b => a == b
            | _, _ => false
        let ownExiled? : Option GameObject := Id.run do
          let mut i := g.events.size
          while i > 0 do
            i := i - 1
            if hi : i < g.events.size then
              let ev := g.events[i]'hi
              if ev.turn != g.turnNumber then break
              if let .rules _ (.zone (.moved _ after _ .exile ..)) evCause _ := ev then
                if sameCause evCause then
                  if after.owner == beneficiary then
                    if let some aid := after.id then
                      if let some o := g.findObject? aid then
                        return some o
          return none
        match ownExiled? with
        | some ownCard => g.faceManaValue moved none < g.faceManaValue ownCard none
        | none => false
    let evalMoved := Game.unmaskExiledForPlay moved
    let eligibleMoved :=
      if spec.asFlashback then
        isDiscardableCard moved &&
          (!g.isLand evalMoved || spec.landsAllowed) &&
          spec.filter?.all (evalCastFilter g env evalMoved) &&
          maxMv?.all (fun m => g.faceManaValue moved none ≤ m)
      else
        isCastableObject moved &&
          !(matchingCastFaces g env moved none spec maxMv?).isEmpty
    if !g.stillInGame perm0.player || !eligibleMoved || !lesserMvOk then g
    else if spec.asFlashback then
      g.createEffect (.flashbackUntilEot moved.id spec.altCost?) (cause := some cause)
    else
      let (perm, dur) : PlayPermission × EffectDuration :=
        match spec.duration with
        | .whileInZone _ .exile | .indefinite =>
          ({ perm0 with whileExiled := true }, EffectDuration.whileInZone moved.id .exile)
        | .untilAnotherExiledWith _ =>
          ({ perm0 with whileExiled := true }, dur0)
        | _ => (perm0, dur0)
      let turnEnds :=
        match dur with
        | .untilEndOfNextTurnOf _ | .untilEndOfStepOnNextTurnOf _ _ => 2
        | .whileInZone _ .exile | .indefinite | .untilAnotherExiledWith _ => 0
        | _ => 1
      g.createEffect (.playPermission moved.id perm (turnEnds := turnEnds) (d := dur))
        (cause := some cause)) g

/-- Compute a uniform `liveZone?` guard for `ResolutionChoice.chooseObjects` when
all candidates share one live zone compatible with `liveObjectCandidates`. -/
def uniformLiveZone (chooser : PlayerId) (cands : Array GameObject) : Option ZoneKind :=
  if cands.isEmpty then none
  else if cands.all (·.isOnBattlefield) then some .battlefield
  else if cands.all (fun o => o.zone == .hand chooser && isDiscardableCard o) then some .hand
  else if cands.all (·.zone == .exile) then some .exile
  else if cands.all (fun o => match o.zone with | .graveyard _ => true | _ => false) then some .graveyard
  else if cands.all (fun o => o.zone == .outside chooser) then some .outside
  else none

/-- Remove any IDs in `movedIds` that are no longer in exile from `linkedExile`
and `leaveTriggerExile` on each live source object in `srcIds`. -/
def unlinkExileIds (g : Game) (srcIds movedIds : Array ObjectId) : Game :=
  let leftExile := movedIds.filter fun oid =>
    !(g.findObject? oid).any (·.zone == .exile)
  if leftExile.isEmpty then g
  else
    srcIds.foldl (fun g sid =>
      match g.findObject? sid with
      | some src =>
        let g := g.changeObject src.id (.linkedExile (src.linkedExile.filter (!leftExile.contains ·)))
        g.changeObject src.id (.leaveTriggerExile (src.leaveTriggerExile.filter (!leftExile.contains ·)))
      | none => g) g

/-- Create the spell-exile replacement effect (e.g. Teferi's Protection, CR 608.2c / 614.6). -/
def teferiExileSpell (g : Game) : Game :=
  match g.resolvingSpell.bind g.findObject? with
  | some spell =>
    g.createEffect (.exileInstantSorceryInstead spell.id)
      |>.logMsg s!"{g.name spell} will be exiled"
  | none => g

def applyDackOnHits (g : Game) (controller : PlayerId) (hits : Array ObjectId)
    (cause : EventCause) : Game :=
  let g :=
    if hits.any (fun id => (g.followMovedToZone? id (· == Zone.battlefield)).isSome) then
      g.withBatch (some cause) fun g =>
        hits.foldl (fun g id =>
          match g.followMovedToZone? id (· == Zone.battlefield) with
          | some o =>
            g.record (GameEvent.designation g.turnNumber (g.snapshot o) (.goaded controller false) true (cause := cause))
          | none => g) g
    else g
  let opps := g.livingOpponents controller
  if opps.isEmpty || !hits.any (fun id => (g.followMovedToZone? id (· == Zone.battlefield)).isSome) then g
  else
    g.withBatch (some cause) fun g =>
      Id.run do
        let mut g := g
        let mut i := 0
        for id in hits do
          match opps[i]?, g.followMovedToZone? id (· == Zone.battlefield) with
          | some opp, some o =>
            g := g.changeControl o opp.id (cause := some cause)
            i := i + 1
          | _, _ => pure ()
        return g

def applyAfterTokensEnter (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (startEventIdx : Nat) (p : PlayerId) (mods : EnterMods) (cause : EventCause) : Game :=
  let createdIds := g.tokensCreatedSince startEventIdx
  let (g, anyPrompt) := createdIds.foldl (fun (acc : Game × Bool) tid =>
    let (g, anyP) := acc
    match g.findObject? tid with
    | none => (g, anyP)
    | some tok =>
      if !tok.isOnBattlefield then (g, anyP)
      else
        let g :=
          if !mods.grantKeywordsUntilEot.isEmpty then
            (g.createEffect (.keywordsUntilEot tok.id mods.grantKeywordsUntilEot) (cause := some cause))
              |>.logMsg s!"{g.name tok} gains {KeywordAbility.joinedAnd mods.grantKeywordsUntilEot} until end of turn"
          else g
        let g :=
          if !mods.grantKeywordsIndefinite.isEmpty then
            (g.createEffect
              (.layered (.objects #[tok.id]) (.abilities { keywords := mods.grantKeywordsIndefinite } .none) .indefinite)
              (cause := some cause))
              |>.logMsg s!"{g.name tok} gains {KeywordAbility.joinedAnd mods.grantKeywordsIndefinite}"
          else g
        let g :=
          if mods.goaded || mods.goadIndefinitely then
            g.record (GameEvent.designation g.turnNumber (g.snapshot tok)
              (.goaded ctx.controller false) true (cause := cause))
          else g
        let g :=
          if mods.attacksThisCombatIfAble then
            g.createEffect
              (.layered (.objects #[tok.id])
                (.abilities { staticAbilities := #[StaticAbility.attacksEachCombatIfAble] } .none)
                .untilEndOfCombat)
              (cause := some cause)
          else g
        let g :=
          match mods.mustAttackPlayer? with
          | some tgtPExpr =>
            (EvalExpr.evalPlayer g env tgtPExpr).foldl (fun g tgtP =>
              if g.stillInGame tgtP then
                g.createEffect (.gameRule (.mustAttackPlayer tok.id tgtP) .untilEndOfTurn)
                  (cause := some cause)
              else g) g
          | none => g
        let g :=
          if mods.linkCreatedToSource then
            match ctx.sourceId with
            | some srcId =>
              if (g.findObject? srcId).isSome then g.changeObject srcId (.pushLinkedObject tok.id)
              else g
            | none => g
          else g
        let g :=
          match mods.linkObjects? with
          | some linkExpr =>
            let linkedIds := resolveObjectIds g env linkExpr
            if linkedIds.isEmpty then g
            else
              g.changes #[
                .object tok.id (.leaveTriggerExile linkedIds),
                .object tok.id (.linkedObjects linkedIds)]
          | none => g
        let g :=
          match mods.attachTo? with
          | some hostExpr =>
            match (resolveLiveObjects g env hostExpr)[0]? with
            | some host =>
              if host.isOnBattlefield then
                match g.findObject? tid with
                | some curTok =>
                  if curTok.attachedTo != some host.id then g.attachSourceTo curTok host else g
                | none => g
              else g
            | none => g
          | none => g
        let g :=
          match mods.delayedAction? with
          | some .sacrificeAtEndStep =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endStepSacrifice tid, cause }
          | some .sacrificeAtYourEndStep =>
            let sacEff : Effect := { body := .moveZone (.stepObjects ⟨0⟩) .graveyard .sacrifice {} }
            g.registerDelayedTrigger {
              controller := p
              source := some tok
              kind := .generic .stepYourEndStep .perOccurrence none sacEff true .indefinite
              stepEnv := #[(⟨0⟩, { objects := #[tid] })]
              cause
            }
          | some (.sacrificeAtEndStepUnless cond) =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endStepSacrificeUnless tid cond, cause }
          | some (.exileAtEndStepUnless cond) =>
            let trigSrc := (env.sourceId.bind g.findObject?).orElse (fun _ => some tok)
            g.registerDelayedTrigger { controller := p, source := trigSrc, kind := .endStepExileUnless tid cond env.sourceId, cause }
          | some .exileAtEndStep => g
          | some .destroyAtEndStep =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endStepDestroy tid, cause }
          | some .exileAtEndOfCombat =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endOfCombatExile tid, cause }
          | some .sacrificeAtEndOfCombat =>
            g.registerDelayedTrigger { controller := p, source := some tok, kind := .endOfCombatSacrifice tid, cause }
          | some .sacrificeAtNextUpkeep =>
            let sacEff : Effect := { body := .moveZone (.stepObjects ⟨0⟩) .graveyard .sacrifice {} }
            g.registerDelayedTrigger {
              controller := p
              source := some tok
              kind := .generic .stepEachUpkeep .perOccurrence none sacEff true .indefinite
              stepEnv := #[(⟨0⟩, { objects := #[tid] })]
              cause
            }
          | some .exileWhenSourceLeaves => g
          | none => g
        let prompted :=
          match g.findObject? tid with
          | some cur => cur.isOnBattlefield && !g.enteringCausesNoTriggers cur
          | none => false
        (g, anyP || prompted)) (g, false)
  let g :=
    match mods.blocking? with
    | some atkExpr =>
      if g.step.phase == .combat then
        match (resolveLiveObjects g env atkExpr).find? (fun a => a.isOnBattlefield && a.status.attacking) with
        | some atk =>
          -- CR 509.4a / 506.3e / 805.10a: a creature put onto the battlefield blocking an
          -- attacking creature only blocks it if the entering creature's controller is a
          -- defending player for that attacker (including a 2HG teammate).
          match g.defendingPlayerOfStatus atk.status with
          | none => g
          | some defP =>
            let blockingToks := createdIds.filterMap fun tid =>
              (g.findObject? tid).filter fun tok =>
                tok.isOnBattlefield && g.isCreature tok &&
                  let tokCtrl := (g.controllerOf tok).getD tok.owner
                  defP == tokCtrl || g.areTeammates defP tokCtrl
            if blockingToks.isEmpty then g
            else
              let prevBlockerCount := (g.blockersOf atk.id).size
              -- CR 509.4 / 509.1h / 509.3c–e: entering blocking sets blocking status without
              -- firing declared-blocker triggers (`blockersDeclared`). If the attacker was
              -- unblocked, it becomes blocked (`becameBlocked`, firing 509.3c/d/e); if it was
              -- already blocked, `addedBlockers` fires 509.3d ("becomes blocked by a creature")
              -- and 509.3e ("becomes blocked by N or more creatures" when total newly reaches N)
              -- without re-firing 509.3c ("becomes blocked").
              let g := blockingToks.foldl (fun g tok =>
                (g.change (.object tok.id (.blocking #[atk.id]))).logMsg
                  s!"{g.name tok} enters blocking {g.name atk}") g
              let totalBlockerCount := (g.blockersOf atk.id).size
              let newIds := blockingToks.map (·.id)
              let blkSnaps := newIds.filterMap fun tid => (g.findObject? tid).map g.snapshot
              if !atk.status.blocked then
                g.withBatch (some cause) fun g =>
                  g.record (GameEvent.becameBlocked g.turnNumber
                    { (g.snapshot atk) with blocked := true } newIds (cause := some cause)
                    (blockerSnapshots := blkSnaps))
              else
                g.withBatch (some cause) fun g =>
                  g.record (GameEvent.addedBlockers g.turnNumber
                    (g.snapshot atk) newIds prevBlockerCount totalBlockerCount (cause := some cause)
                    (blockerSnapshots := blkSnaps))
        | none => g
      else g
    | none => g
  -- CR 603.7b / 614.1a: "Exile them at the beginning of the next end step" creates a single
  -- delayed triggered ability for all tokens created by the effect (including extra copies
  -- created by replacement effects such as token doublers), so it can be countered as a unit
  -- and exiles the surviving tokens together if it resolves.
  let g :=
    match mods.delayedAction? with
    | some .exileAtEndStep =>
      let liveCreatedIds := createdIds.filter fun tid =>
        (g.findObject? tid).any (·.isOnBattlefield)
      if h1 : liveCreatedIds.size == 1 then
        let tid := liveCreatedIds[0]'(by
          have h := beq_iff_eq.mp h1
          omega)
        g.registerDelayedTrigger {
          controller := p
          source := g.findObject? tid
          kind := .endStepExile tid
          cause
        }
      else if !liveCreatedIds.isEmpty then
        let trigSrc :=
          (env.sourceId.bind g.findObject?).orElse fun _ =>
            liveCreatedIds[0]?.bind g.findObject?
        let exEff : Effect := {
          body := .moveZone (.filter (.stepObjects ⟨0⟩) (.inZone .battlefield)) .exile .exile {}
        }
        g.registerDelayedTrigger {
          controller := p
          source := trigSrc
          kind := .atNextStep .end exEff
          stepEnv := #[(⟨0⟩, { objects := liveCreatedIds, succeeded := true })]
          cause
        }
      else g
    | _ => g
  let g :=
    if mods.delayedAction? == some .exileWhenSourceLeaves && !createdIds.isEmpty then
      -- Mysterio, Master of Illusion: only register the leave-the-battlefield exile delayed
      -- trigger if the source permanent is still on the battlefield when the tokens are created.
      match ctx.sourceId.bind g.findObject? with
      | some srcObj =>
        if srcObj.isOnBattlefield then
          let exEff : Effect := { body := .moveZone (.stepObjects ⟨0⟩) .exile .exile {} }
          g.registerDelayedTrigger {
            controller := p
            source := some srcObj
            kind := .generic (.permanentLeaves (.sameAs .this)) .perOccurrence none exEff true .indefinite
            stepEnv := #[(⟨0⟩, { objects := createdIds })]
            cause
          }
        else g
      | none => g
    else g
  if (anyPrompt || !g.waitingTriggers.isEmpty) && g.currentBatch.isNone && g.pending == .none then
    g.promptTriggerTargetsIfNeeded
  else g

/-- Deliver a `StepOutcome` override (e.g. tracked excess damage) directly into the
nearest enclosing `InterpCont.bindClose` frame on `stack` or on an outer suspended
`TaskFrame.interp` in `g.tasks`, replacing global magic `VarId` registers. -/
def deliverStepOutcomeOverride (g : Game) (stack : Array InterpCont)
    (ov : StepOutcome) (appendObjects : Bool := false) : Game × Array InterpCont := Id.run do
  let mut i := stack.size
  while i > 0 do
    i := i - 1
    if h : i < stack.size then
      if let .bindClose v sIdx eid body prev? := stack[i]'h then
        let merged := mergeStepOutcomeOverride prev? ov appendObjects
        return (g, stack.set i (.bindClose v sIdx eid body (some merged)) h)
  return (g.deliverStepOutcomeToInterp? ov appendObjects |>.getD g, stack)

/-- Restrict `cands` to those attaining the maximum (`wantMax = true`) or
minimum (`wantMax = false`) value of `metric`. -/
def filterExtremeMetric (g : Game) (cands : Array GameObject)
    (wantMax : Bool) (metric : ObjectMetric) : Array GameObject :=
  let scored : Array (GameObject × Int) := cands.filterMap fun o =>
    let val? : Option Int :=
      match metric with
      | .one => some 1
      | .name => if (g.name o).isEmpty then none else some 1
      | .stat sk => EvalExpr.viewStat? g (.live o) sk
      | .counterCount k? => some (Int.ofNat (EvalExpr.viewCounterCount (.live o) k?))
      | .colorCount => some (Int.ofNat (g.colors o).count)
      | .timesAttackedThisTurn =>
        let (lo, hi) := g.turnEventRange g.turnNumber
        let n := (g.events.extract lo hi).foldl (fun acc ev =>
          match ev.change with
          | .rules (.combat (.attackersDeclared _ decls)) =>
            if decls.any (fun (eo, _) => eo.id == some o.id) then acc + 1 else acc
          | _ => acc) 0
        some (Int.ofNat n)
    val?.map (o, ·)
  match scored[0]? with
  | none => #[]
  | some (_, v0) =>
    let best := scored.foldl (fun acc (_, v) => if wantMax then max acc v else min acc v) v0
    (scored.filter (·.2 == best)).map Prod.fst

/-- Return `(mandatoryExtra, optionalExtra)` extra vote counts for `p` (CR 701.38c–d,
e.g., *The Valeyard* grants one optional extra vote). -/
def extraVotesCountFor (g : Game) (p : PlayerId) : Nat × Nat :=
  let (effMand, effOpt) := g.activeEffects.foldl (fun (m, o) (_, s) =>
    match s with
    | .playerRule q (.extraVote n opt) d =>
      if q == p && g.durationActive d then
        if opt then (m, o + n) else (m + n, o)
      else (m, o)
    | _ => (m, o)) (0, 0)
  let (statMand, statOpt) := g.battlefieldAndEmblems.foldl (fun acc src =>
    let srcCtrl := (g.controllerOf src).getD src.owner
    let sEnv : EvalEnv := { controller := srcCtrl, sourceId := some src.id }
    (g.staticAbilities src).foldl (fun a ab =>
      match ab with
      | .ruleModifying cond? rm =>
        if cond?.all (EvalExpr.evalCondition g sEnv) then
          rm.flatten.foldl (fun (m, o) r =>
            match r with
            | .player (.extraVote who n opt) =>
              if EvalExpr.matchesPlayerFilter g sEnv who p then
                if opt then (m, o + n) else (m + n, o)
              else (m, o)
            | _ => (m, o)) a
        else a
      | _ => a) acc) (0, 0)
  (effMand + statMand, effOpt + statOpt)

/-- Expand `baseVoters` into `(voter, isOptionalExtra)` entries honoring CR 701.38c–d
mandatory and optional extra votes (leaving `baseVoters` unexpanded when `allowExtra = false`,
such as non-vote choices like *Seize the Spotlight*). -/
def expandVoterQueue (g : Game) (baseVoters : Array PlayerId) (allowExtra : Bool := true) :
    Array (PlayerId × Bool) :=
  baseVoters.foldl (fun acc q =>
    if !allowExtra then acc.push (q, false)
    else
      let (mand, opt) := g.extraVotesCountFor q
      acc ++ Array.replicate (1 + mand) (q, false) ++ Array.replicate opt (q, true)) #[]

end Game
end Mtg.Engine
