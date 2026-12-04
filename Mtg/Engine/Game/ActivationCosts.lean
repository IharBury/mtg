import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Game.ActivationCosts.Search
import Mtg.Engine.Game.Entering
import Mtg.Engine.Game.Timing

/-!
# Activation costs (CR 601.2h / 602.2b)

Paying life (CR 118.3b), the source's own costs ({T}, sacrificing or
discarding it, counters), and costs paid with objects the player chooses:
sacrificing, discarding, exiling, or tapping them.
-/

namespace Mtg.Engine

/-- The cost phrase of `pick`, for prompts and logs. Relocated out of `-O1`
`Mtg.Engine.GameCore` (`Pending.lean`) into `-O0` `Mtg.Engine.Game` so
`GameCore` carries zero `ToOracle` dependencies. -/
def CostPick.phrase : CostPick → String
  | .custom item => ToOracle.toOracle { capitalize := false } item

namespace Game

/-- Forward reference to `ProposalResume.reverseProposedSpell` (resolved at link time via `@[export]`). -/
@[extern "mtg_game_reverse_proposed_spell"]
private opaque reverseProposedSpellFwd (g : Game) (resumeContinuation : Bool := false)
    (extraLog : Option String := none)
    (alwaysGrantPriority : Bool := false)
    (skipDepartureReconcile : Bool := false)
    (suppressPriorityGrant : Bool := false) : Game := g

/-- Remove an indestructible counter as a cost (ruling 357). -/
def payRemoveIndestructibleCounter (g : Game) (o : GameObject)
    (forObject : Option ObjectId := none) : Except String Game := do
  if o.status.indestructibleCounters == 0 then
    throw s!"{g.name o} has no indestructible counter"
  let oName := g.name o
  let ctrl := g.controllerOf o
  let p := ctrl.getD o.owner
  let g := g.recordRemoveCounters o.id .indestructible 1 (byPlayer := ctrl) (noActor := ctrl.isNone)
    (cause := some (.costPayment .removeCounters p forObject))
  return g.logMsg s!"{oName} loses an indestructible counter"

/-- Pay `n` life as a cost (CR 118.3b / 119.4 / 119.8). Payment of life is not damage. -/
def payLifeCost (g : Game) (p : PlayerId) (n : Nat)
    (forObject : Option ObjectId := none)
    (cause : Option EventCause := some (.costPayment .life p forObject)) : Except String Game := do
  if n == 0 then
    return g
  let pl := g.player p
  if pl.life < (n : Int) then
    throw s!"{pl.name} cannot pay {n} life"
  if g.lifeLocked p || g.lifeCantChange p then
    throw s!"{pl.name} cannot pay {n} life (life total can't change)"
  let effCause :=
    g.resolveOptionalCause cause (fallbackCtrl := some p)
      (defaultCause := .costPayment .life p forObject)
  return (g.record (GameEvent.life g.turnNumber p n false false false
    (cause := effCause))).logMsg
    s!"{pl.name} pays {n} life ({pl.life - (n : Int)} life)"

/-- Pay one or more already-validated `ids` for `pick` on `abilityId` / `sourceId`,
chaining `.payCostPickItems` if an earlier move or sacrifice pauses on
`Pending.chooseReplacement` (`pick.count >= 2`), and returning whether every
item in `ids` was paid or queued across a replacement pause. -/
def payCostPickItemsChecked (g : Game) (p : PlayerId) (abilityId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game × Bool :=
  if g.sbaPaused then
    (g.chainWork
      (.payCostPickItems p abilityId sourceId pick ids counterKinds), true)
  else
    let abortOrNoop (g0 : Game) : Game :=
      if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
        g0.reverseProposedSpellFwd (resumeContinuation := true)
      else g0
    let itemPayable (g0 : Game) (id : ObjectId) : Bool :=
      match g0.findObject? id with
      | some o => g0.costPickAllows p sourceId pick o
      | none => false
    let counterKindsPayable : Bool :=
      match pick with
      | .custom (.removeCounters _ none _) =>
        counterKinds.isEmpty ||
          (counterKinds.size == ids.size &&
            (List.range ids.size).all fun i =>
              let id := ids[i]!
              let k := counterKinds[i]!
              let neededK := (List.range ids.size).foldl (fun acc j =>
                if ids[j]! == id && counterKinds[j]! == k then acc + 1 else acc) 0
              (g.findObject? id).any (fun o => o.status.counterCount k >= neededK))
      | _ => true
    if g.over || !g.stillInGame p || !ids.all (itemPayable g) || !counterKindsPayable then
      (abortOrNoop g, false)
    else
      let forObj : Option ObjectId := abilityId
      let run (g : Game) : Game × Bool := Id.run do
        let name := (g.player p).name
        let mut g := g
        for i in [0:ids.size] do
          if g.over || !g.stillInGame p then
            return (if g.currentBatch.isNone then abortOrNoop g else g, false)
          let id := ids[i]!
          match g.findObject? id with
          | none =>
            return (if g.currentBatch.isNone then abortOrNoop g else g, false)
          | some o =>
            if !g.costPickAllows p sourceId pick o then
              return (if g.currentBatch.isNone then abortOrNoop g else g, false)
            match pick with
            | .custom (.tapObjects ..) =>
              let records :=
                g.isCreature o && (
                  (abilityId.bind g.findObject?).any (fun ab =>
                    ab.abilityEffect.any (fun e => Effect.usesCostPaidObjects e.body)) ||
                  (g.proposedSpell.bind (·.activation)).any (·.cost.bindVar?.isSome))
              let pw := g.power o
              let oName := g.name o
              g := (g.becomeTapped o (cause := some (.costPayment .tap p forObj))).logMsg
                s!"{name} taps {oName} to pay a cost"
              if records then
                if let some aid := abilityId then
                  if (g.findObject? aid).isSome then
                    g := g.setStackEntryLastKnown aid (lastKnownPower := some pw)
            | .custom (.putOnLibrary _ _ _ pos) =>
              let oName := g.name o
              g := (g.move id (.library o.owner) none (cause := some (.costPayment .putOnLibrary p forObj))
                (libraryPosition := pos)).1
              g := g.logMsg s!"{name} puts {oName} on the library to pay a cost"
            | .custom (.exile ..) =>
              let msg :=
                if o.zone == .graveyard o.owner then s!"{name} exiles {g.name o} from their graveyard"
                else s!"{name} exiles {g.name o}"
              g := (g.move id .exile none (cause := some (.costPayment .exile p forObj))).1
              if g.sbaPaused then
                g := g.chainWork (.finishPostStep (.logExiledIfInExile id msg))
              else if (g.followMovedToZone? id (· == .exile)).isSome then
                g := g.logMsg msg
            | .custom (.returnToHand ..) =>
              let oName := g.name o
              g := (g.move id (.hand o.owner) none (cause := some (.costPayment .returnToHand p forObj))).1
              g := g.logMsg s!"{name} returns {oName} to its owner's hand"
            | .custom (.removeCounters _ kind? _) =>
              let chosenKind? : Option CounterKind :=
                match kind? with
                | some k => if o.status.counterCount k > 0 then some k else none
                | none =>
                  match counterKinds[i]? with
                  | some k => if o.status.counterCount k > 0 then some k else none
                  | none => (o.status.toCounterBag.find? (fun (_, n) => n > 0)).map Prod.fst
              match chosenKind? with
              | some k =>
                let oName := g.name o
                g := g.recordRemoveCounters id k 1 (byPlayer := some p)
                  (cause := some (.costPayment .removeCounters p forObj))
                g := g.logMsg s!"{name} removes {k.countersPhrase 1} from {oName} to pay a cost"
              | none =>
                return (if g.currentBatch.isNone then abortOrNoop g else g, false)
            | _ =>
              if o.isOnBattlefield then
                let records :=
                  g.isCreature o && (
                    (abilityId.bind g.findObject?).any (fun ab =>
                      ab.abilityEffect.any (fun e => Effect.usesCostPaidObjects e.body)) ||
                    (g.proposedSpell.bind (·.activation)).any (·.cost.bindVar?.isSome))
                let pw := g.power o
                let oName := g.name o
                g := g.sacrificeToGraveyard o s!"{name} sacrifices {oName}"
                  (cause := some (.costPayment .sacrifice p forObj))
                if records then
                  if g.sbaPaused then
                    g := g.chainWork
                      (.finishPostStep (.recordCostSacrificedPower abilityId id pw))
                  else if !(g.findObject? id).any (·.isOnBattlefield) then
                    if let some aid := abilityId then
                      if (g.findObject? aid).isSome then
                        g := g.setStackEntryLastKnown aid (lastKnownPower := some pw)
              else
                let msg := s!"{name} discards {g.name o}"
                let owner := o.owner
                g := (g.move id (.graveyard owner) none (verb := some .discard) (actor := some p)
                  (cause := some (.costPayment .discard p forObj))).1
                -- CR 614.6 / 701.9a: log the discard only once the card reaches
                -- its owner's graveyard.
                if g.sbaPaused then
                  g := g.chainWork
                    (.finishPostStep (.logDiscardIfInGraveyard id owner msg))
                else if (g.followMovedToZone? id (· == .graveyard owner)).isSome then
                  g := g.logMsg msg
            if g.sbaPaused then
              let rem := ids.extract (i + 1) ids.size
              let remKinds := counterKinds.extract (i + 1) counterKinds.size
              if !rem.isEmpty then
                g := g.chainWork
                  (.payCostPickItems p abilityId sourceId pick rem remKinds)
              return (g, true)
        return (g, true)
      if pick.isTapPick then
        if g.currentBatch.isSome || ids.size ≤ 1 then run g
        else
          let (gAfter, ok) := g.withBatchReturn (some (.costPayment .tap p forObj)) run
          if !ok && gAfter.currentBatch.isNone then (abortOrNoop gAfter, false)
          else (gAfter, ok)
      else run g

/-- Pay one or more already-validated `ids` for `pick` on `abilityId` / `sourceId`,
chaining `.payCostPickItems` if an earlier move or sacrifice pauses on
`Pending.chooseReplacement` (`pick.count >= 2`). -/
def payCostPickItems (g : Game) (p : PlayerId) (abilityId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[]) : Game :=
  (g.payCostPickItemsChecked p abilityId sourceId pick ids
    (counterKinds := counterKinds)).1

/-- Pay a combined net loyalty delta `k` on `o` (CR 606.3 / 606.4 / 606.5 / 606.6 / 118.11). -/
def payLoyaltyDelta (g : Game) (p : PlayerId) (o : GameObject) (k : Int)
    (forObject : Option ObjectId := none) : Game :=
  let oName := g.name o
  let markPaid (g : Game) : Game :=
    if g.proposedSpell.isSome then g.changeProposal (.loyaltyPaid true) else g
  if k > 0 then
    g.withProposalAction .costAction fun g =>
      let g := markPaid g
      g.putCountersDeferredLog o.id .loyalty k.natAbs (some p) .countArePutOn
        (cause := some (.costPayment .loyalty p forObject))
  else if k < 0 then
    let g := g.withProposalAction .costAction fun g =>
      let g := markPaid g
      g.recordRemoveCounters o.id .loyalty k.natAbs (byPlayer := some p)
        (cause := some (.costPayment .loyalty p forObject))
    g.logMsg s!"{-k} loyalty counter(s) are removed from {oName}"
  else
    g.withProposalAction .costAction fun g =>
      markPaid g

/-- Pay a single loyalty cost symbol on `o` (CR 606.3 / 606.4 / 118.11). -/
def payLoyaltyCost (g : Game) (p : PlayerId) (o : GameObject) (sym : LoyaltySymbol)
    (forObject : Option ObjectId := none) : Game :=
  let chosenX := ((forObject.bind g.findObject?).bind (·.chosenX)).getD 0
  g.payLoyaltyDelta p o (sym.netDelta chosenX) (forObject := forObject)

/-- Remaining resumable battlefield counter/crew/stun source-cost steps executed by
`Game.paySourceCounterSteps` (shared across `ActivationCosts` and `ManaAbilities`). -/
structure SourceCounterPlan where
  removeStory : Bool := false
  removeIndestructible : Bool := false
  removePlusOnes? : Option Nat := none
  /-- Log `removes 0 +1/+1 counters` when `removePlusOnes? == some 0` (activation path). -/
  logZeroPlusOnes : Bool := true
  loyaltyDelta? : Option Int := none
  crewPower? : Option Nat := none
  crewIds : Array ObjectId := #[]
  crewSourceLabel : String := ""
  putStun : Bool := false
  /-- When `some sinceIdx`, skip steps already paid since `sinceIdx` for `(sourceId, forObject)`. -/
  checkAlreadyPaidSince? : Option Nat := none
deriving Inhabited

def SourceCounterPlan.hasAny (plan : SourceCounterPlan) : Bool :=
  plan.removeStory || plan.removeIndestructible || plan.removePlusOnes?.isSome ||
    plan.loyaltyDelta?.isSome || plan.crewPower?.isSome || !plan.crewIds.isEmpty || plan.putStun

def SourceCounterPlan.toExtraCostStage (plan : SourceCounterPlan) : ActivationExtraCostStage :=
  if plan.removeIndestructible || plan.removePlusOnes?.isSome || plan.loyaltyDelta?.isSome then
    .removeCounters
  else if plan.putStun then
    .stunAndSacrifice
  else
    .sacrificeAndExile

/-- Build the unpaid battlefield counter/stun `SourceCounterPlan` for an `ActivatedAbility`. -/
def sourceCounterPlanForAbility (g : Game) (sourceId : ObjectId) (forObject : Option ObjectId)
    (a : ActivatedAbility) (chosenX removePlusOnes : Nat) (sinceIdx : Nat) : SourceCounterPlan :=
  { removeStory :=
      a.cost.removeStoryCounter &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .story) sinceIdx
    removeIndestructible :=
      a.cost.removeIndestructibleCounter &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .indestructible) sinceIdx
    removePlusOnes? :=
      if a.cost.removeAnyNumberPlusOne &&
          !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .plusOnePlusOne) sinceIdx then
        some removePlusOnes
      else none
    logZeroPlusOnes := true
    loyaltyDelta? := a.cost.netLoyaltyDelta chosenX
    putStun :=
      a.cost.putStunCounterOnSource &&
        !g.sourceCounterCostPaidFor sourceId forObject .putCounters (some .stun) sinceIdx
    checkAlreadyPaidSince? := some sinceIdx }

/-- Upfront validation of unpaid battlefield counter/loyalty costs on `src` before
mutating state (shared by `payCostPick` and `payActivationExtraCosts`). -/
def validateSourceBattlefieldCounters (g : Game) (src : GameObject) (forObject : Option ObjectId)
    (a : ActivatedAbility) (chosenX removePlusOnes sinceIdx : Nat) : Except String Unit := do
  if a.cost.removeStoryCounter &&
      !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some .story) sinceIdx &&
      src.status.story == 0 then
    throw s!"{g.name src} has no story counter"
  if a.cost.removeIndestructibleCounter &&
      !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some .indestructible) sinceIdx &&
      src.status.indestructibleCounters == 0 then
    throw s!"{g.name src} has no indestructible counter"
  if a.cost.removeAnyNumberPlusOne &&
      !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some .plusOnePlusOne) sinceIdx &&
      src.status.plusOnePlusOne < removePlusOnes then
    throw s!"{g.name src} doesn't have {removePlusOnes} +1/+1 counters"
  if let some k := a.cost.netLoyaltyDelta chosenX then
    let loyaltyAlreadyPaid :=
      g.proposedSpell.any (·.loyaltyPaid) ||
        g.sourceCounterCostPaidFor src.id forObject .loyalty (some .loyalty) sinceIdx
    if !loyaltyAlreadyPaid then
      if g.loyaltyActivatedThisTurn src.id then
        throw s!"{g.name src}'s loyalty ability was already activated this turn (CR 606.3)"
      if k < 0 && (src.status.loyaltyCounters : Int) < -k then
        throw s!"{g.name src} doesn't have {-k} loyalty counters to remove (CR 606.4)"

/-- Outcome of one resumable pass of `Game.paySourceCounterSteps`. -/
inductive SourceStepOutcome where
  | done (g : Game)
  | paused (g : Game) (remaining : SourceCounterPlan)
  | failed (g : Game) (err : String)

/-- Unified resumable runner for battlefield source counter, loyalty, crew, and
stun-counter cost steps (CR 601.2h / 605.3 / 606.4 / 702.122a), shared by
`payCostPick`, `payActivationExtraCosts`, `finishActivationExtraCosts`,
`activateManaAbility`, and `finishActivateManaAbilityPicksCore`. -/
def paySourceCounterSteps (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (plan : SourceCounterPlan) : SourceStepOutcome := Id.run do
  let mut g := g
  let label := plan.crewSourceLabel
  let alreadyPaid (k : CostKind) (ck : CounterKind) : Bool :=
    match plan.checkAlreadyPaidSince? with
    | some sinceIdx => g.sourceCounterCostPaidFor sourceId forObject k (some ck) sinceIdx
    | none => false
  let liveSource (g0 : Game) : Option GameObject :=
    match g0.findObject? sourceId with
    | some cur => if cur.isOnBattlefield && g0.controlledBy cur p then some cur else none
    | none => none
  let missingErr : String :=
    if label.isEmpty then "The source is no longer on the battlefield"
    else s!"{label} is no longer on the battlefield"
  if plan.removeStory && !alreadyPaid .removeCounters .story then
    if g.over || !g.stillInGame p then return .failed g missingErr
    let some curSrc := liveSource g | return .failed g missingErr
    if curSrc.status.story == 0 then
      return .failed g s!"{g.name curSrc} doesn't have a story counter to remove"
    let srcName := g.name curSrc
    g := g.recordRemoveCounters sourceId .story 1 (byPlayer := some p)
      (cause := some (.costPayment .removeCounters p forObject))
    g := g.logMsg s!"{(g.player p).name} removes a story counter from {srcName}"
    if g.sbaPaused then
      return .paused g { plan with removeStory := false }
  if plan.removeIndestructible && !alreadyPaid .removeCounters .indestructible then
    if g.over || !g.stillInGame p then return .failed g missingErr
    let some curSrc := liveSource g | return .failed g missingErr
    if curSrc.status.indestructibleCounters == 0 then
      return .failed g s!"{g.name curSrc} doesn't have an indestructible counter to remove"
    let srcName := g.name curSrc
    g := g.recordRemoveCounters sourceId .indestructible 1 (byPlayer := some p)
      (cause := some (.costPayment .removeCounters p forObject))
    g := g.logMsg s!"{srcName} loses an indestructible counter"
    if g.sbaPaused then
      return .paused g { plan with removeStory := false, removeIndestructible := false }
  if let some cnt := plan.removePlusOnes? then
    if (cnt > 0 || plan.logZeroPlusOnes) && !alreadyPaid .removeCounters .plusOnePlusOne then
      if g.over || !g.stillInGame p then return .failed g missingErr
      let some curSrc := liveSource g | return .failed g missingErr
      if curSrc.status.plusOnePlusOne < cnt then
        return .failed g s!"{g.name curSrc} doesn't have {cnt} +1/+1 counters"
      let srcName := g.name curSrc
      if cnt > 0 then
        g := g.recordRemoveCounters sourceId .plusOnePlusOne cnt (byPlayer := some p)
          (cause := some (.costPayment .removeCounters p forObject))
      g := g.logMsg s!"{(g.player p).name} removes {cnt} +1/+1 counters from {srcName}"
      if g.sbaPaused then
        return .paused g
          { plan with removeStory := false, removeIndestructible := false, removePlusOnes? := none }
  if let some k := plan.loyaltyDelta? then
    let loyaltyAlreadyPaid :=
      g.proposedSpell.any (·.loyaltyPaid) || alreadyPaid .loyalty .loyalty
    if !loyaltyAlreadyPaid then
      if g.over || !g.stillInGame p then return .failed g missingErr
      let some curSrc := liveSource g | return .failed g missingErr
      if g.loyaltyActivatedThisTurn curSrc.id then
        return .failed g s!"{g.name curSrc}'s loyalty ability was already activated this turn (CR 606.3)"
      if k < 0 && (curSrc.status.loyaltyCounters : Int) < -k then
        return .failed g s!"{g.name curSrc} doesn't have {-k} loyalty counters to remove (CR 606.4)"
      g := g.payLoyaltyDelta p curSrc k (forObject := forObject)
      if g.sbaPaused then
        let remStun := plan.putStun && !alreadyPaid .putCounters .stun
        return .paused g
          { plan with
            removeStory := false
            removeIndestructible := false
            removePlusOnes? := none
            loyaltyDelta? := none
            putStun := remStun }
  if let some crewN := plan.crewPower? then
    let mut crewPow : Int := 0
    for cid in plan.crewIds do
      match g.findObject? cid with
      | some curCrew =>
        if !curCrew.isOnBattlefield || !g.controlledBy curCrew p || !g.isCreature curCrew || curCrew.status.tapped then
          return .failed g s!"{g.name curCrew} can't be tapped to pay {label}'s crew cost"
        crewPow := crewPow + g.effectiveCrewPowerInt curCrew sourceId
      | none => return .failed g "no such object"
    if crewPow < Int.ofNat crewN then
      return .failed g s!"Tap creatures with total power {crewN} or more to activate {label}"
  for cid in plan.crewIds do
    match g.findObject? cid with
    | some curCrew =>
      if !curCrew.isOnBattlefield || !g.controlledBy curCrew p || !g.isCreature curCrew || curCrew.status.tapped then
        return .failed g s!"{g.name curCrew} can't be tapped to pay {label}'s crew cost"
      g := g.becomeTapped curCrew (cause := some (.costPayment .tap p forObject))
      g := g.logMsg s!"{(g.player p).name} taps {g.name curCrew} for {label}"
    | none => return .failed g "no such object"
  if plan.putStun && !alreadyPaid .putCounters .stun then
    if g.over || !g.stillInGame p then return .failed g missingErr
    let some _ := liveSource g | return .failed g missingErr
    g := g.putCountersDeferredLog sourceId .stun 1 (some p) (.playerPutsOn p)
      (cause := some (.costPayment .putCounters p forObject))
    if let .chooseReplacement .. := g.pending then
      return .paused g
        { plan with
          removeStory := false
          removeIndestructible := false
          removePlusOnes? := none
          loyaltyDelta? := none
          crewPower? := none
          crewIds := #[]
          putStun := false }
  return .done g

/-- Self-removal zone-change step for `Game.paySourceZoneRemoval`. -/
inductive SourceRemovalKind where
  | sacrificeBf
  | exileBf
  | exileHand
  | exileGraveyard
  | discardHand (isCycling : Bool := false)
deriving DecidableEq, Inhabited, BEq

/-- Execute a single self-removal zone change for `sourceId` (sacrifice/exile
from battlefield, exile from hand/graveyard, or discard from hand), deferring
post-move logs when `Pending.chooseReplacement` pauses the move. Returns
`(g', ok)` where `ok = false` when `sourceId` is missing or no longer in the
required zone/control. -/
def paySourceZoneRemoval (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (kind : SourceRemovalKind) : Game × Bool :=
  match g.findObject? sourceId with
  | none => (g, false)
  | some src =>
    match kind with
    | .sacrificeBf =>
      if !src.isOnBattlefield || !g.controlledBy src p then (g, false)
      else
        (g.sacrificeToGraveyard src s!"{(g.player p).name} sacrifices {g.name src}"
          (cause := some (.costPayment .sacrifice p forObject)), true)
    | .exileBf =>
      if !src.isOnBattlefield || !g.controlledBy src p then (g, false)
      else
        let msg := s!"{(g.player p).name} exiles {g.name src}"
        let g := (g.move sourceId .exile none (cause := some (.costPayment .exile p forObject))).1
        let g :=
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep (.logExiledIfInExile sourceId msg))
          else if (g.followMovedToZone? sourceId (· == .exile)).isSome then
            g.logMsg msg
          else g
        (g, true)
    | .exileHand =>
      if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then (g, false)
      else
        let msg := s!"{(g.player p).name} exiles {g.name src} from their hand"
        let g := (g.move sourceId .exile none (cause := some (.costPayment .exile p forObject))).1
        let g :=
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep (.logExiledIfInExile sourceId msg))
          else if (g.followMovedToZone? sourceId (· == .exile)).isSome then
            g.logMsg msg
          else g
        (g, true)
    | .exileGraveyard =>
      if !(src.zone == .graveyard src.owner && src.owner == p && isDiscardableCard src) then (g, false)
      else
        let msg := s!"{(g.player p).name} exiles {g.name src} from their graveyard"
        let g := (g.move sourceId .exile none (cause := some (.costPayment .exile p forObject))).1
        let g :=
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep (.logExiledIfInExile sourceId msg))
          else if (g.followMovedToZone? sourceId (· == .exile)).isSome then
            g.logMsg msg
          else g
        (g, true)
    | .discardHand isCycling =>
      if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then (g, false)
      else
        let msg := s!"{(g.player p).name} discards {g.name src}"
        let costKind : CostKind := if isCycling then .cycle else .discard
        let (g, _) := g.move sourceId (.graveyard src.owner) none (verb := some .discard)
          (actor := some p) (cause := some (.costPayment costKind p forObject))
        let g :=
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep (.logDiscardIfInGraveyard sourceId src.owner msg))
          else if (g.followMovedToZone? sourceId (· == .graveyard src.owner)).isSome then
            g.logMsg msg
          else g
        (g, true)

/-- Validate that every chosen object in `ids` satisfies `pick`'s filter and
holds enough matching counters (and per-kind counters when `counterKinds` is
provided) for a `.custom (.removeCounters _ kind? _)` cost (CR 118.3 / 122.1). -/
def validateRemoveCountersPick (g : Game) (p : PlayerId) (sourceId : Option ObjectId)
    (pick : CostPick) (kind? : Option CounterKind) (ids : Array ObjectId)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (counterKinds : Array CounterKind := #[]) : Except String Unit := do
  if ids.size != pick.count then
    throw s!"Choose {pick.count} to {pick.phrase}"
  for id in ids do
    let some o := g.findObject? id | throw "no such object"
    if !g.costPickAllows p sourceId pick o
        (tapSource := tapSource)
        (sacrificeOrExileSource := sacrificeOrExileSource)
        (discardOrExileHandSource := discardOrExileHandSource) then
      throw s!"{g.name o} can't be used to {pick.phrase}"
  for id in ids.toList.eraseDups do
    let needed := (ids.filter (· == id)).size
    let some o := g.findObject? id | throw "no such object"
    if matchingCounterCount o kind? < needed then
      throw s!"{g.name o} doesn't have {needed} counter(s) to remove"
  if kind?.isNone && !counterKinds.isEmpty then
    if counterKinds.size != ids.size then
      throw "Choose a counter kind to remove"
    for i in [0:ids.size] do
      let id := ids[i]!
      let k := counterKinds[i]!
      let neededK := (List.range ids.size).foldl (fun acc j =>
        if ids[j]! == id && counterKinds[j]! == k then acc + 1 else acc) 0
      let some o := g.findObject? id | throw "no such object"
      if o.status.counterCount k < neededK then
        throw s!"{g.name o} doesn't have {k.countersPhrase neededK} to remove"

/-- Pay `pick` with `ids` for the ability `abilityId` of `sourceId`
(CR 601.2h). The power of a creature sacrificed for an ability that refers
to it is recorded on the ability (Tom, Bert, and William). -/
def payCostPick (g : Game) (p : PlayerId) (abilityId sourceId : Option ObjectId) (pick : CostPick)
    (ids : Array ObjectId)
    (tapSource : Bool := false)
    (sacrificeOrExileSource : Bool := false)
    (discardOrExileHandSource : Bool := false)
    (counterKinds : Array CounterKind := #[]) : Except String Game :=
  g.withProposalActionM .costAction fun g =>
  g.withFreshTaskScopeM fun g => do
  if let .custom (.removeCounters _ kind? _) := pick then
    g.validateRemoveCountersPick p sourceId pick kind? ids
      (tapSource := tapSource)
      (sacrificeOrExileSource := sacrificeOrExileSource)
      (discardOrExileHandSource := discardOrExileHandSource)
      (counterKinds := counterKinds)
  else
    if ids.size != pick.count || ids.toList.eraseDups.length != ids.size then
      throw s!"Choose {pick.count} to {pick.phrase}"
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      if !g.costPickAllows p sourceId pick o
          (tapSource := tapSource)
          (sacrificeOrExileSource := sacrificeOrExileSource)
          (discardOrExileHandSource := discardOrExileHandSource) then
        throw s!"{g.name o} can't be used to {pick.phrase}"
  let sinceIdx := (g.targetProposalCheckpoint?.map (·.eventsSize)).getD g.events.size
  let abortMissingSource (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellFwd (resumeContinuation := true)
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
            if !g.controlledBy src p then
              throw "You don't control that permanent"
            if tapNeeded && src.status.tapped then
              throw s!"{g.name src} is already tapped"
            if let some a := effAb? then
              g.validateSourceBattlefieldCounters src forObj a effX effRemovePlusOnes sinceIdx
            if tapNeeded then
              match g.findObject? sid with
              | some curSrc =>
                if !curSrc.isOnBattlefield || !g.controlledBy curSrc p || curSrc.status.tapped then
                  return abortMissingSource g
                g := g.becomeTapped curSrc (cause := some (.costPayment .tap p forObj))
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
                      rem.removeIndestructible rem.removePlusOnes? rem.loyaltyDelta? rem.putStun)
                g' := g'.chainWork (.payCostPickItems p abilityId sourceId pick ids counterKinds)
                return g'
  return g.payCostPickItems p abilityId sourceId pick ids (counterKinds := counterKinds)

/-- Finish the remaining steps of `payActivationExtraCosts` after an earlier
counter or sacrifice step paused on `Pending.chooseReplacement` or `sbaPaused`. -/
def finishActivationExtraCosts (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (forObject : Option ObjectId) (sacrificeSource exileSource : Bool)
    (stage : ActivationExtraCostStage := .sacrificeAndExile)
    (sinceIdx : Nat := 0)
    (removeIndestructible : Bool := false)
    (removePlusOnes : Option Nat := none)
    (loyaltyDelta : Option Int := none)
    (putStun : Bool := false) : Game := Id.run do
  if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
    return g.chainWork
      (.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource stage sinceIdx
        removeIndestructible removePlusOnes loyaltyDelta putStun)
  let abortOrNoop (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellFwd (resumeContinuation := true)
    else g0
  if g.over || !g.stillInGame p then
    return abortOrNoop g
  let mut g := g
  let counterPlan : SourceCounterPlan :=
    match stage with
    | .removeCounters =>
      { removeIndestructible
        removePlusOnes? := removePlusOnes
        logZeroPlusOnes := true
        loyaltyDelta? := loyaltyDelta
        putStun
        checkAlreadyPaidSince? := some sinceIdx }
    | .stunAndSacrifice =>
      { putStun := true, checkAlreadyPaidSince? := some sinceIdx }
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
            rem.loyaltyDelta? rem.putStun)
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

/-- Pay `{T}`, life, discard, and/or sacrifice the source, and the source's
counter costs, as part of an activation cost (CR 601.2h / 118.3b / 702.29).
Costs paid with chosen objects are paid by `payCostPick`. -/
def payActivationExtraCosts (g : Game) (p : PlayerId) (sourceId : ObjectId)
    (tapSource sacrificeSource : Bool) (payLife : Nat := 0)
    (discardSource : Bool := false)
    (ab : Option ActivatedAbility := none) (removePlusOnes : Nat := 0)
    (forObject? : Option ObjectId := none) :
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
    tapSource || sacrificeOrExileSource || removePlusOnes > 0 || ab.any (·.needsBattlefieldSource)
  if (rawFromGy && rawFromHand) || (rawFromGy && rawFromExile) || (rawFromHand && rawFromExile) ||
      ((rawFromGy || rawFromHand || rawFromExile) && needsBfSource) then
    throw "Ability cost cannot be paid from that zone"
  let hasUnpaidBfSourceCost : Bool :=
    (tapSource && !g.sourceTappedForCost sourceId forObject sinceIdx) ||
      (sacrificeOrExileSource && !g.sourceSacrificedForCost sourceId forObject sinceIdx) ||
      exileSource ||
      (ab.any (·.cost.isLoyalty) &&
        !(g.proposedSpell.any (·.loyaltyPaid) ||
          g.sourceCounterCostPaidFor sourceId forObject .loyalty (some .loyalty) sinceIdx)) ||
      ((removePlusOnes > 0 || ab.any (·.cost.removeAnyNumberPlusOne)) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .plusOnePlusOne) sinceIdx) ||
      (ab.any (·.cost.removeStoryCounter) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .story) sinceIdx) ||
      (ab.any (·.cost.removeIndestructibleCounter) &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .indestructible) sinceIdx) ||
      (ab.any (fun a =>
        a.cost.putStunCounterOnSource &&
          !g.sourceCounterCostPaidFor sourceId forObject .putCounters (some .stun) sinceIdx))
  let alreadySacrificedForCost :=
    !sacrificeOrExileSource && !discardSource && !rawFromGy && !rawFromHand && !rawFromExile &&
      (g.sourceSacrificedForCost sourceId forObject sinceIdx ||
        (!hasUnpaidBfSourceCost && g.sourceRemovedByCostSince p sourceId sinceIdx))
  let alreadyDiscardedFromHandForCost :=
    !sacrificeOrExileSource && !discardSource && !rawFromGy && !rawFromExile && !needsBfSource &&
      ab.any (·.isFromHand) &&
      !ab.any (·.cost.exileSourceFromHand) &&
      g.sourceDiscardedFromHandForCost sourceId forObject sinceIdx
  let abortMissingSource (g0 : Game) : Game :=
    if !g0.hasActiveManaProposalScope && g0.proposedSpell.isSome then
      g0.reverseProposedSpellFwd (resumeContinuation := true)
    else g0
  let some src := g.findObject? sourceId | do
    if alreadySacrificedForCost || alreadyDiscardedFromHandForCost then
      if !g.canPayLife p payLife then
        throw s!"{(g.player p).name} cannot pay {payLife} life"
      return (← g.payLifeCost p payLife (forObject := forObject))
    throw "The source is no longer in play"
  if ab.any (·.cost.exileSourceFromHand) then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileHand
    return if ok then g' else abortMissingSource g'
  if discardSource then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    let (g', ok) := g.paySourceZoneRemoval p sourceId forObject (.discardHand (ab.any (·.isCycling)))
    return if ok then g' else abortMissingSource g'
  let fromGraveyardAb := rawFromGy && !rawFromHand && !rawFromExile && !needsBfSource
  if fromGraveyardAb then
    if !(src.zone == .graveyard src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your graveyard"
    let g ← g.payLifeCost p payLife (forObject := forObject)
    if ab.any (·.cost.exileSourceFromGraveyard) then
      let (g', ok) := g.paySourceZoneRemoval p sourceId forObject .exileGraveyard
      return if ok then g' else abortMissingSource g'
    return g
  let fromHandAb :=
    !discardSource && !ab.any (·.cost.exileSourceFromHand) &&
      ab.any (·.isFromHand) && !rawFromGy && !rawFromExile && !needsBfSource
  if fromHandAb && !alreadyDiscardedFromHandForCost then
    if !(src.zone == .hand src.owner && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in your hand"
    if !g.canPayLife p payLife then
      throw s!"{(g.player p).name} cannot pay {payLife} life"
    return (← g.payLifeCost p payLife (forObject := forObject))
  let fromExileAb := rawFromExile && !rawFromGy && !rawFromHand && !needsBfSource
  if fromExileAb then
    if !(src.zone == .exile && src.owner == p && isDiscardableCard src) then
      throw s!"{g.name src} is not in exile"
    if !g.canPayLife p payLife then
      throw s!"{(g.player p).name} cannot pay {payLife} life"
    return (← g.payLifeCost p payLife (forObject := forObject))
  if !src.isOnBattlefield then
    if alreadySacrificedForCost || alreadyDiscardedFromHandForCost then
      if !g.canPayLife p payLife then
        throw s!"{(g.player p).name} cannot pay {payLife} life"
      return (← g.payLifeCost p payLife (forObject := forObject))
    throw "The source is no longer on the battlefield"
  if !g.controlledBy src p && !alreadySacrificedForCost then
    throw "You don't control that permanent"
  let tapNeeded := tapSource && !g.sourceTappedForCost sourceId forObject sinceIdx
  if tapNeeded && src.status.tapped then
    throw s!"{g.name src} is already tapped"
  if !g.canPayLife p payLife then
    throw s!"{(g.player p).name} cannot pay {payLife} life"
  let chosenX := ((forObject.bind g.findObject?).bind (·.chosenX)).getD 0
  if let some a := ab then
    g.validateSourceBattlefieldCounters src forObject a chosenX removePlusOnes sinceIdx
  let mut g := g
  if tapNeeded then
    match g.findObject? sourceId with
    | some curSrc =>
      if !curSrc.isOnBattlefield || !g.controlledBy curSrc p || curSrc.status.tapped then
        return abortMissingSource g
      g := g.becomeTapped curSrc (cause := some (.costPayment .tap p forObject))
    | none => return abortMissingSource g
  g := (← g.payLifeCost p payLife (forObject := forObject))
  if let some a := ab then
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
              rem.loyaltyDelta? rem.putStun)
        else
          g := g'
        return g
  return g.finishActivationExtraCosts p sourceId forObject sacrificeSource exileSource
    .sacrificeAndExile (sinceIdx := sinceIdx)

/-- Mark a boast activation used for the turn. -/
def markBoastUsed (g : Game) (o : GameObject) : Game :=
  match g.findObject? o.id with
  | some o =>
    let ctrl := (g.controllerOf o).getD o.owner
    let oName := g.name o
    (g.record (GameEvent.abilityActivated g.turnNumber o.id (g.snapshot o) ctrl
      (.nonMana none false false true))).logMsg
      s!"{oName}'s boast ability is activated"
  | none => g

end Game
end Mtg.Engine
