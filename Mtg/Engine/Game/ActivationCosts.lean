import Mtg.Engine.Card.CostManaPrint
import Mtg.Engine.Game.ActivationCosts.Search
import Mtg.Engine.Game.Damage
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

/-- Whether an active static replacement effect replaces life payments by `p`
with exiling that many cards from the top of `p`'s library when `p`'s library
has at least that many cards (CR 614.1a, e.g. Ashiok, Wicked Manipulator). -/
def hasReplacePayLifeWithExileTop (g : Game) (p : PlayerId) : Bool :=
  g.battlefieldAndEmblems.any fun o =>
    let ctrl := (g.controllerOf o).getD o.owner
    if !g.stillInGame ctrl then false
    else
      let env : EvalEnv := { controller := ctrl, sourceId := some o.id }
      (g.staticAbilities o).any fun ab =>
        match ab with
        | .replacement cond? (.replacePayLifeWithExileTop who) =>
          cond?.all (EvalExpr.evalCondition g env) &&
            EvalExpr.matchesPlayerFilter g env who p
        | _ => false

/-- Pay `n` life as a cost (CR 118.3b / 119.4 / 119.8). Payment of life is not damage. -/
def payLifeCost (g : Game) (p : PlayerId) (n : Nat)
    (forObject : Option ObjectId := none)
    (cause : Option EventCause := some (.costPayment .life p forObject)) : Except String Game := do
  if n == 0 then
    return g
  let some pl := g.findPlayer? p | throw "no such player"
  if pl.life < (n : Int) then
    throw s!"{pl.name} cannot pay {n} life"
  if g.playerLifeTotalCantChange p then
    throw s!"{pl.name} cannot pay {n} life (life total can't change)"
  if g.playerCantLoseLife p then
    throw s!"{pl.name} cannot pay {n} life (can't lose life)"
  let effCause :=
    g.resolveOptionalCause cause (fallbackCtrl := some p)
      (defaultCause := .costPayment .life p forObject)
  -- CR 614.1a / WOE rulings 020–021, 113 (Ashiok, Wicked Manipulator): if `p` would pay
  -- `n` life while their library has at least `n` cards, exile the top `n` cards instead.
  if g.hasReplacePayLifeWithExileTop p && pl.library.size ≥ n then
    let g1 := g.withBatch (some effCause) fun g0 => Id.run do
      let mut cur := g0
      for _ in [0:n] do
        match (cur.findPlayer? p).bind (·.library.back?) with
        | some topId =>
          let (cur', _) := cur.move topId .exile none
            (verb := some .exile) (actor := some p) (cause := some effCause)
          cur := cur'
        | none => pure ()
      return cur
    return g1.logMsg s!"{pl.name} exiles the top {n} card(s) of their library instead of paying {n} life"
  let (lossAmt, lossCause) := g.replaceLifeLossAmount p n effCause
  return (g.record (GameEvent.life g.turnNumber p lossAmt false false false
    (cause := lossCause))).logMsg
    s!"{pl.name} pays {n} life ({pl.life - (lossAmt : Int)} life)"

/-- Pay `n` counters of `kind` from `p` as a cost (CR 107.14 / 118.3 / 122.1). -/
def payPlayerCountersCost (g : Game) (p : PlayerId) (kind : CounterKind) (n : Nat)
    (forObject : Option ObjectId := none)
    (cause : Option EventCause := some (.costPayment .removeCounters p forObject)) : Except String Game := do
  let some pl := g.findPlayer? p | throw "no such player"
  if n == 0 then
    return g.logMsg s!"{pl.name} pays 0 {kind.oracleName} counters"
  if pl.counterCount kind < n then
    throw s!"{pl.name} cannot pay {kind.countersPhrase n}"
  let effCause :=
    g.resolveOptionalCause cause (fallbackCtrl := some p)
      (defaultCause := .costPayment .removeCounters p forObject)
  let rem := pl.counterCount kind - n
  return (g.record (GameEvent.playerCounters g.turnNumber p kind (.removed n)
    (byPlayer := some p) (cause := effCause))).logMsg
    s!"{pl.name} pays {kind.countersPhrase n} ({rem} remaining)"

/-- Pay one or more already-validated `ids` for `pick` on `abilityId` / `sourceId`,
chaining `.payCostPickItems` if an earlier move or sacrifice pauses on
`Pending.chooseReplacement` (`pick.count >= 2`), and returning whether every
item in `ids` was paid or queued across a replacement pause. -/
def payCostPickItemsCheckedCore (g : Game) (p : PlayerId) (abilityId sourceId : Option ObjectId)
    (pick : CostPick) (ids : Array ObjectId)
    (counterKinds : Array CounterKind := #[])
    (onAbort : Game → Game := id) : Game × Bool :=
  if g.sbaPaused then
    (g.chainWork
      (.payCostPickItems p abilityId sourceId pick ids counterKinds), true)
  else
    let abortOrNoop (g0 : Game) : Game := onAbort g0
    let itemPayable (g0 : Game) (id : ObjectId) : Bool :=
      match g0.findObject? id with
      | some o => g0.costPickAllows p sourceId pick o
      | none => false
    let counterKindsPayable : Bool :=
      match pick with
      | .custom (.removeCounters _ none _ _ allowedKinds) =>
        counterKinds.isEmpty ||
          (counterKinds.size == ids.size &&
            let pairs := ids.zip counterKinds
            pairs.all fun (id, k) =>
              (allowedKinds.isEmpty || allowedKinds.contains k) &&
                let neededK := pairs.foldl (fun acc (id', k') =>
                  if id' == id && k' == k then acc + 1 else acc) 0
                (g.findObject? id).any (fun o => o.status.counterCount k >= neededK))
      | _ => true
    if g.over || !g.stillInGame p || !ids.all (itemPayable g) || !counterKindsPayable then
      (abortOrNoop g, false)
    else
      let forObj : Option ObjectId := abilityId
      let run (g : Game) : Game × Bool := Id.run do
        let name := (g.playerName p)
        let mut g := g
        for (id, i) in ids.zipIdx do
          if g.over || !g.stillInGame p then
            return (if g.currentBatch.isNone then abortOrNoop g else g, false)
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
            | .custom (.untapObjects ..) =>
              let records :=
                g.isCreature o && (
                  (abilityId.bind g.findObject?).any (fun ab =>
                    ab.abilityEffect.any (fun e => Effect.usesCostPaidObjects e.body)) ||
                  (g.proposedSpell.bind (·.activation)).any (·.cost.bindVar?.isSome))
              let pw := g.power o
              let oName := g.name o
              g := g.untapPermanent o (logUntap := false) (cause := some (.costPayment .untap p forObj))
              if !g.sbaPaused then
                g := g.logMsg s!"{name} untaps {oName} to pay a cost"
              if records then
                if let some aid := abilityId then
                  if (g.findObject? aid).isSome then
                    g := g.setStackEntryLastKnown aid (lastKnownPower := some pw)
            | .custom (.putOnLibrary _ _ _ pos) =>
              let oName := g.name o
              g := (g.move id (.library o.owner) none (cause := some (.costPayment .putOnLibrary p forObj))
                (libraryPosition := pos)).1
              g := g.logMsg s!"{name} puts {oName} on the library to pay a cost"
            | .custom .forage =>
              if o.isOnBattlefield then
                let oName := g.name o
                g := g.sacrificeToGraveyard o s!"{name} sacrifices {oName} to forage"
                  (cause := some (.costPayment .forage p forObj))
              else
                let msg := s!"{name} exiles {g.name o} from their graveyard to forage"
                g := (g.move id .exile none (cause := some (.costPayment .forage p forObj))).1
                if g.sbaPaused then
                  g := g.chainWork (.finishPostStep (.logExiledIfInExile id msg))
                else if (g.followMovedToZone? id (· == .exile)).isSome then
                  g := g.logMsg msg
              if i + 1 == ids.size then
                g := g.record (GameEvent.foraged g.turnNumber p
                  (cause := some (.costPayment .forage p forObj)))
            | .custom (.exile ..) =>
              let msg :=
                if o.zone == .graveyard o.owner then s!"{name} exiles {g.name o} from their graveyard"
                else s!"{name} exiles {g.name o}"
              g := (g.move id .exile none (cause := some (.costPayment .exile p forObj))).1
              if g.sbaPaused then
                g := g.chainWork (.finishPostStep (.logExiledIfInExile id msg))
              else if let some exObj := g.followMovedToZone? id (· == .exile) then
                if let some targetLinkId := forObj.orElse (fun _ => sourceId) then
                  if (g.findObject? targetLinkId).isSome then
                    g := g.change (.object targetLinkId (.pushLeaveTriggerExile exObj.id))
                    g := g.change (.object exObj.id (.exiledBy (some targetLinkId)))
                if let some sid := sourceId then
                  if forObj != some sid && (g.findObject? sid).isSome then
                    g := g.change (.object sid (.pushLeaveTriggerExile exObj.id))
                    g := g.change (.object exObj.id (.exiledBy (some sid)))
                g := g.logMsg msg
            | .custom (.returnToHand ..) =>
              let oName := g.name o
              g := (g.move id (.hand o.owner) none (verb := some .returnToHand) (actor := some p)
                (cause := some (.costPayment .returnToHand p forObj))).1
              g := g.logMsg s!"{name} returns {oName} to its owner's hand"
            | .custom (.unattach ..) =>
              match o.attachedTo with
              | some hostId =>
                let oName := g.name o
                g := (g.record (GameEvent.unattached g.turnNumber (g.snapshot o) hostId
                  (cause := .costPayment .unattach p forObj))).logMsg
                  s!"{name} unattaches {oName} to pay a cost"
              | none =>
                return (if g.currentBatch.isNone then abortOrNoop g else g, false)
            | .custom (.blight amtExpr) =>
              let env : EvalEnv := { controller := p, sourceId }
              let n := (EvalExpr.evalValue g env amtExpr).toNat
              if n > 0 then
                g := g.putCountersDeferredLog id .minusOneMinusOne n (some p) (.playerPutsOn p)
                  (cause := some (.costPayment .blight p forObj))
            | .custom (.putIntoGraveyard ..) =>
              let oName := g.name o
              let owner := o.owner
              g := (g.move id (.graveyard owner) none (cause := some (.costPayment .putIntoGraveyard p forObj))).1
              g := g.logMsg s!"{name} puts {oName} into {g.playerName owner}'s graveyard"
            | .custom (.removeCounters _ kind? _ _ allowedKinds) =>
              let chosenKind? : Option CounterKind :=
                match kind? with
                | some k => if o.status.counterCount k > 0 then some k else none
                | none =>
                  match counterKinds[i]? with
                  | some k =>
                    if (allowedKinds.isEmpty || allowedKinds.contains k) && o.status.counterCount k > 0 then some k else none
                  | none =>
                    (o.status.toCounterBag.find? (fun (k, n) =>
                      (allowedKinds.isEmpty || allowedKinds.contains k) && n > 0)).map Prod.fst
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
              else if pick.collectEvidenceMinMv?.isSome then
                g := g.record (GameEvent.collectedEvidence g.turnNumber p
                  (cause := some (.costPayment .exile p forObj)))
              return (g, true)
        if pick.collectEvidenceMinMv?.isSome then
          g := g.record (GameEvent.collectedEvidence g.turnNumber p
            (cause := some (.costPayment .exile p forObj)))
        return (g, true)
      if g.currentBatch.isSome || ids.size ≤ 1 then run g
      else
        let batchCostKind : CostKind :=
          match pick with
          | .custom (.tapObjects ..) => .tap
          | .custom (.untapObjects ..) => .untap
          | .custom (.putOnLibrary ..) => .putOnLibrary
          | .custom (.putIntoGraveyard ..) => .putIntoGraveyard
          | .custom (.exile ..) => .exile
          | .custom (.returnToHand ..) => .returnToHand
          | .custom (.unattach ..) => .unattach
          | .custom (.blight ..) => .blight
          | .custom (.removeCounters ..) => .removeCounters
          | .custom (.discard ..) => .discard
          | _ => .sacrifice
        let (gAfter, ok) := g.withBatchReturn (some (.costPayment batchCostKind p forObj)) run
        if !ok && gAfter.currentBatch.isNone then (abortOrNoop gAfter, false)
        else (gAfter, ok)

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
  removeCharge : Bool := false
  removePlusOnes? : Option Nat := none
  /-- Log `removes 0 +1/+1 counters` when `removePlusOnes? == some 0` (activation path). -/
  logZeroPlusOnes : Bool := true
  loyaltyDelta? : Option Int := none
  crewPower? : Option Nat := none
  crewIds : Array ObjectId := #[]
  crewSourceLabel : String := ""
  isSaddle : Bool := false
  exertSelf : Bool := false
  putSelfCounter? : Option CounterKind := none
  /-- Unpaid fixed self-counter removals for counter kinds outside the dedicated fields
  (e.g. `.film` on Peter Parker's Camera). -/
  removeOtherCounters : Array (CounterKind × Nat) := #[]
  /-- When `some sinceIdx`, skip steps already paid since `sinceIdx` for `(sourceId, forObject)`. -/
  checkAlreadyPaidSince? : Option Nat := none
deriving Inhabited

def SourceCounterPlan.hasAny (plan : SourceCounterPlan) : Bool :=
  plan.removeStory || plan.removeIndestructible || plan.removeCharge ||
    !plan.removeOtherCounters.isEmpty || plan.removePlusOnes?.isSome ||
    plan.loyaltyDelta?.isSome || plan.crewPower?.isSome || !plan.crewIds.isEmpty ||
    plan.exertSelf || plan.putSelfCounter?.isSome

def SourceCounterPlan.toExtraCostStage (plan : SourceCounterPlan) : ActivationExtraCostStage :=
  if plan.removeIndestructible || plan.removeCharge || !plan.removeOtherCounters.isEmpty ||
      plan.removePlusOnes?.isSome || plan.loyaltyDelta?.isSome then
    .removeCounters
  else if plan.putSelfCounter?.isSome then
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
    removeCharge :=
      a.cost.removesCounterFromSelf .charge &&
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .charge) sinceIdx
    removeOtherCounters :=
      a.cost.otherSelfCounterRemovals.filter fun (k, _) =>
        !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some k) sinceIdx
    removePlusOnes? :=
      let fixedPlusOnes : Nat := a.cost.items.foldl (fun acc item =>
        match item with
        | .removeCounters (.count (.const n)) (some .plusOnePlusOne) .self _ _ => acc + n.toNat
        | _ => acc) 0
      if (a.cost.removeAnyNumberPlusOne || a.cost.removeOneOrMorePlusOne || fixedPlusOnes > 0) &&
          !g.sourceCounterCostPaidFor sourceId forObject .removeCounters (some .plusOnePlusOne) sinceIdx then
        some (if a.cost.removeAnyNumberPlusOne || a.cost.removeOneOrMorePlusOne then removePlusOnes else fixedPlusOnes)
      else none
    logZeroPlusOnes := true
    loyaltyDelta? := a.cost.netLoyaltyDelta chosenX
    isSaddle := match a.tag? with | some (.saddle _) => true | _ => false
    exertSelf := a.cost.exertsSelf && !g.sourceExertedForCost sourceId forObject sinceIdx
    putSelfCounter? :=
      match a.cost.putSelfCounterOnSource? with
      | some k =>
        if !g.sourceCounterCostPaidFor sourceId forObject .putCounters (some k) sinceIdx then some k
        else none
      | none => none
    checkAlreadyPaidSince? := some sinceIdx }

/-- Upfront validation of unpaid battlefield counter/loyalty costs on `src` before
mutating state (shared by `payCostPick` and `payActivationExtraCosts`). -/
def validateSourceBattlefieldCounters (g : Game) (p : PlayerId) (src : GameObject) (forObject : Option ObjectId)
    (a : ActivatedAbility) (chosenX removePlusOnes sinceIdx : Nat) : Except String Unit := do
  if a.cost.removeStoryCounter &&
      !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some .story) sinceIdx &&
      src.status.story == 0 then
    throw s!"{g.name src} has no story counter"
  if a.cost.removeIndestructibleCounter &&
      !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some .indestructible) sinceIdx &&
      src.status.indestructibleCounters == 0 then
    throw s!"{g.name src} has no indestructible counter"
  if a.cost.removesCounterFromSelf .charge &&
      !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some .charge) sinceIdx &&
      src.status.charge == 0 then
    throw s!"{g.name src} has no charge counter"
  for (k, n) in a.cost.otherSelfCounterRemovals do
    if !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some k) sinceIdx &&
        src.status.counterCount k < n then
      throw s!"{g.name src} doesn't have {k.countersPhrase n} to remove"
  let fixedPlusOnes : Nat := a.cost.items.foldl (fun acc item =>
    match item with
    | .removeCounters (.count (.const n)) (some .plusOnePlusOne) .self _ _ => acc + n.toNat
    | _ => acc) 0
  if (a.cost.removeAnyNumberPlusOne || a.cost.removeOneOrMorePlusOne || fixedPlusOnes > 0) &&
      !g.sourceCounterCostPaidFor src.id forObject .removeCounters (some .plusOnePlusOne) sinceIdx then
    let need := if a.cost.removeAnyNumberPlusOne || a.cost.removeOneOrMorePlusOne then removePlusOnes else fixedPlusOnes
    if src.status.plusOnePlusOne < need then
      throw s!"{g.name src} doesn't have {need} +1/+1 counters"
  if let some k := a.cost.netLoyaltyDelta chosenX then
    let loyaltyAlreadyPaid :=
      g.proposedSpell.any (·.loyaltyPaid) ||
        g.sourceCounterCostPaidFor src.id forObject .loyalty (some .loyalty) sinceIdx
    if !loyaltyAlreadyPaid then
      if g.loyaltyActivationLimitReached p src then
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
    g := g.logMsg s!"{g.playerName p} removes a story counter from {srcName}"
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
  if plan.removeCharge && !alreadyPaid .removeCounters .charge then
    if g.over || !g.stillInGame p then return .failed g missingErr
    let some curSrc := liveSource g | return .failed g missingErr
    if curSrc.status.charge == 0 then
      return .failed g s!"{g.name curSrc} doesn't have a charge counter to remove"
    let srcName := g.name curSrc
    g := g.recordRemoveCounters sourceId .charge 1 (byPlayer := some p)
      (cause := some (.costPayment .removeCounters p forObject))
    g := g.logMsg s!"{g.playerName p} removes a charge counter from {srcName}"
    if g.sbaPaused then
      return .paused g { plan with removeStory := false, removeIndestructible := false, removeCharge := false }
  for hIdx : idx in [0 : plan.removeOtherCounters.size] do
    let (k, n) := plan.removeOtherCounters[idx]'hIdx.upper
    if !alreadyPaid .removeCounters k then
      if g.over || !g.stillInGame p then return .failed g missingErr
      let some curSrc := liveSource g | return .failed g missingErr
      if curSrc.status.counterCount k < n then
        return .failed g s!"{g.name curSrc} doesn't have {k.countersPhrase n} to remove"
      let srcName := g.name curSrc
      g := g.recordRemoveCounters sourceId k n (byPlayer := some p)
        (cause := some (.costPayment .removeCounters p forObject))
      g := g.logMsg s!"{g.playerName p} removes {k.countersPhrase n} from {srcName}"
      if g.sbaPaused then
        return .paused g {
          plan with
          removeStory := false
          removeIndestructible := false
          removeCharge := false
          removeOtherCounters := plan.removeOtherCounters.extract (idx + 1) plan.removeOtherCounters.size }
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
      g := g.logMsg s!"{g.playerName p} removes {cnt} +1/+1 counters from {srcName}"
      if g.sbaPaused then
        return .paused g
          { plan with removeStory := false, removeIndestructible := false, removePlusOnes? := none }
  if let some k := plan.loyaltyDelta? then
    let loyaltyAlreadyPaid :=
      g.proposedSpell.any (·.loyaltyPaid) || alreadyPaid .loyalty .loyalty
    if !loyaltyAlreadyPaid then
      if g.over || !g.stillInGame p then return .failed g missingErr
      let some curSrc := liveSource g | return .failed g missingErr
      if g.loyaltyActivationLimitReached p curSrc then
        return .failed g s!"{g.name curSrc}'s loyalty ability was already activated this turn (CR 606.3)"
      if k > 0 && g.cantPutCountersOn curSrc .loyalty k.natAbs then
        return .failed g s!"loyalty counters can't be put on {g.name curSrc} (CR 118.3 / 606.4)"
      if k < 0 && (curSrc.status.loyaltyCounters : Int) < -k then
        return .failed g s!"{g.name curSrc} doesn't have {-k} loyalty counters to remove (CR 606.4)"
      g := g.payLoyaltyDelta p curSrc k (forObject := forObject)
      if g.sbaPaused then
        let remSelfCtr := plan.putSelfCounter?.filter fun k => !alreadyPaid .putCounters k
        return .paused g
          { plan with
            removeStory := false
            removeIndestructible := false
            removePlusOnes? := none
            loyaltyDelta? := none
            putSelfCounter? := remSelfCtr }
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
      g := g.becomeTapped curCrew (cause := some (.costPayment (if plan.isSaddle then .saddle else .crew) p forObject))
      g := g.logMsg s!"{g.playerName p} taps {g.name curCrew} for {label}"
    | none => return .failed g "no such object"
  if plan.exertSelf then
    if g.over || !g.stillInGame p then return .failed g missingErr
    let some curSrc := liveSource g | return .failed g missingErr
    let alreadyExerted :=
      match plan.checkAlreadyPaidSince? with
      | some sinceIdx => g.sourceExertedForCost sourceId forObject sinceIdx
      | none => false
    if !alreadyExerted then
      g := (g.record (GameEvent.exerted g.turnNumber (g.snapshot curSrc) p
        (cause := .costPayment .exert p forObject))).logMsg
        s!"{g.playerName p} exerts {g.name curSrc}"
  if let some ctrKind := plan.putSelfCounter? then
    if !alreadyPaid .putCounters ctrKind then
      if g.over || !g.stillInGame p then return .failed g missingErr
      let some curSrc := liveSource g | return .failed g missingErr
      if g.cantPutCountersOn curSrc ctrKind 1 then
        return .failed g s!"Counters can't be put on {g.name curSrc}"
      g := g.putCountersDeferredLog sourceId ctrKind 1 (some p) (.playerPutsOn p)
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
            putSelfCounter? := none }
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
        (g.sacrificeToGraveyard src s!"{g.playerName p} sacrifices {g.name src}"
          (cause := some (.costPayment .sacrifice p forObject)), true)
    | .exileBf =>
      if !src.isOnBattlefield || !g.controlledBy src p then (g, false)
      else
        let msg := s!"{g.playerName p} exiles {g.name src}"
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
        let msg := s!"{g.playerName p} exiles {g.name src} from their hand"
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
        let msg := s!"{g.playerName p} exiles {g.name src} from their graveyard"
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
        let msg := s!"{g.playerName p} discards {g.name src}"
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
    (exileGraveyardSource : Bool := false)
    (counterKinds : Array CounterKind := #[])
    (untapSource : Bool := false)
    (allowedKinds : Array CounterKind := #[]) : Except String Unit := do
  if ids.size != pick.count then
    throw s!"Choose {pick.count} to {pick.phrase}"
  for id in ids do
    let some o := g.findObject? id | throw "no such object"
    if !g.costPickAllows p sourceId pick o
        (tapSource := tapSource)
        (sacrificeOrExileSource := sacrificeOrExileSource)
        (discardOrExileHandSource := discardOrExileHandSource)
        (exileGraveyardSource := exileGraveyardSource)
        (untapSource := untapSource) then
      throw s!"{g.name o} can't be used to {pick.phrase}"
  for id in ids.toList.eraseDups do
    let needed := (ids.filter (· == id)).size
    let some o := g.findObject? id | throw "no such object"
    if matchingCounterCount o kind? allowedKinds < needed then
      throw s!"{g.name o} doesn't have {needed} counter(s) to remove"
  if kind?.isNone && !counterKinds.isEmpty then
    if counterKinds.size != ids.size then
      throw "Choose a counter kind to remove"
    let pairs := ids.zip counterKinds
    for (id, k) in pairs do
      if !allowedKinds.isEmpty && !allowedKinds.contains k then
        throw s!"Can't remove {k.countersPhrase 1} to {pick.phrase}"
      let neededK := pairs.foldl (fun acc (id', k') =>
        if id' == id && k' == k then acc + 1 else acc) 0
      let some o := g.findObject? id | throw "no such object"
      if o.status.counterCount k < neededK then
        throw s!"{g.name o} doesn't have {k.countersPhrase neededK} to remove"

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
