import Mtg.Engine.Card.Expr

/-!
# Layer-1 Expression Fold & Transform Traversals (`ExprFold`, `ExprTransform`)

Exhaustive structural fold and rewrite combinators over all Layer-1 expression AST
types in `Mtg.Engine.Card.Expr`, plus target-reference queries.
-/

namespace Mtg.Engine

/-! ### Total Layer-1 Expression Fold & Transform -/

/-- Exhaustive accumulator fold over all Layer-1 expression AST nodes (`Expr.lean`).
Every caller supplies only the leaf/node hooks it needs; recursion through every
sub-expression is total (no wildcard fallthroughs on AST types). -/
structure ExprFold (α : Type) where
  shortCircuit : α → Bool := fun _ => false
  onVar : VarId → α → α := fun _ acc => acc
  onObjectRef : ObjectRef → α → α := fun _ acc => acc
  onPlayerExpr : PlayerExpr → α → α := fun _ acc => acc
  onObjectPred : ObjectPred → α → α := fun _ acc => acc
  onObjectExpr : ObjectExpr → α → α := fun _ acc => acc
  onValueExpr : ValueExpr → α → α := fun _ acc => acc
  onManaSpentPred : ManaSpentPred → α → α := fun _ acc => acc
  onEventHistoryPred : EventHistoryPred → α → α := fun _ acc => acc
  onCondition : Condition → α → α := fun _ acc => acc
  skipObjectPred : ObjectPred → Bool := fun _ => false
  skipZoneOwner : ZoneOwnerSpec → Bool := fun _ => false

namespace ExprFold

private def foldArrayAttachGo {α β : Type} (f : ExprFold α) (xs : Array β)
    (step : α → (x : β) → x ∈ xs → α) (i : Nat) (acc : α) : α :=
  if h : i < xs.size then
    if f.shortCircuit acc then acc
    else foldArrayAttachGo f xs step (i + 1) (step acc xs[i] (Array.getElem_mem h))
  else acc
termination_by xs.size - i

@[inline] def foldArrayAttach {α β : Type} (f : ExprFold α) (xs : Array β) (acc : α)
    (step : α → (x : β) → x ∈ xs → α) : α :=
  foldArrayAttachGo f xs step 0 acc

@[inline] def foldArray {α β : Type} (f : ExprFold α) (step : α → β → α) (acc : α)
    (xs : Array β) : α :=
  f.foldArrayAttach xs acc (fun a x _ => step a x)

@[inline] def foldOption {α β : Type} (f : ExprFold α) (step : α → β → α) (acc : α)
    (x? : Option β) : α :=
  match x? with
  | none => acc
  | some x => if f.shortCircuit acc then acc else step acc x

private theorem foldArrayAttachGo_rel {α β : Type} (f : ExprFold α) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (xs : Array β) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, R a (step a x hx)) (i : Nat) (acc : α) :
    R acc (foldArrayAttachGo f xs step i acc) := by
  unfold foldArrayAttachGo
  split
  · split
    · exact hrefl acc
    · exact htrans acc (step acc xs[i] _) _ (hstep acc xs[i] _)
        (foldArrayAttachGo_rel f R hrefl htrans xs step hstep (i + 1) _)
  · exact hrefl acc
termination_by xs.size - i

theorem foldArrayAttach_rel {α β : Type} (f : ExprFold α) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (xs : Array β) (acc : α) (step : α → (x : β) → x ∈ xs → α)
    (hstep : ∀ a x hx, R a (step a x hx)) :
    R acc (f.foldArrayAttach xs acc step) :=
  foldArrayAttachGo_rel f R hrefl htrans xs step hstep 0 acc

theorem foldArray_rel {α β : Type} (f : ExprFold α) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c)
    (step : α → β → α) (hstep : ∀ a x, R a (step a x)) (acc : α) (xs : Array β) :
    R acc (f.foldArray step acc xs) :=
  foldArrayAttach_rel f R hrefl htrans xs acc (fun a x _ => step a x) (fun a x _ => hstep a x)

theorem foldOption_rel {α β : Type} (f : ExprFold α) (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (step : α → β → α) (hstep : ∀ a x, R a (step a x))
    (acc : α) (x? : Option β) :
    R acc (f.foldOption step acc x?) := by
  cases x? with
  | none => exact hrefl acc
  | some x =>
    unfold foldOption
    dsimp only
    split
    · exact hrefl acc
    · exact hstep acc x

def foldSubtypeRef {α : Type} (f : ExprFold α) (acc : α) : SubtypeRef → α
  | .literal _ | .chosenOnSource => acc
  | .fromStep v => f.onVar v acc

def foldColorRef {α : Type} (f : ExprFold α) (acc : α) : ColorRef → α
  | .literal _ | .chosenOnSource | .commanderIdentity => acc
  | .fromStep v => f.onVar v acc

def foldParityRef {α : Type} (f : ExprFold α) (acc : α) : ParityRef → α
  | .odd | .even | .chosenOnSource => acc
  | .fromStep v => f.onVar v acc

def foldObjectRef {α : Type} (f : ExprFold α) (acc : α) (r : ObjectRef) : α :=
  let acc := f.onObjectRef r acc
  if f.shortCircuit acc then acc
  else
    match r with
    | .stepVar v => f.onVar v acc
    | .this | .target _ | .attachedHost | .triggerSubject => acc

def foldCastContextPred {α : Type} (f : ExprFold α) (acc : α) (cp : CastContextPred) : α :=
  let acc := f.foldObjectRef acc cp.objRef
  if f.shortCircuit acc then acc
  else
    match cp with
    | .manaSpentMatches mp _ => f.onManaSpentPred mp acc
    | .wasKicked _ | .giftPromised _ | .impendingPaid _ | .teamworkPaid _
    | .sneakPaid _ | .beamMeUpPaid _ | .evokePaid _ | .castFrom _ _ _ | .castDuringYourMainPhase _
    | .hasXInManaCost _ | .additionalCostPaid _ | .beheld _ _ | .castByYouFromOtherThanHand _ => acc

mutual

def foldPlayerFilter {α : Type} (f : ExprFold α) (acc : α) (pf : PlayerFilter) : α :=
  match pf with
  | ⟨_, pred⟩ => foldPlayerPred f acc pred
termination_by sizeOf pf

def foldPlayerPred {α : Type} (f : ExprFold α) (acc : α) (p : PlayerPred) : α :=
  match p with
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer
  | .isDefendingPlayer | .isSeat _ | .thatPlayer | .mostLifeAmongOpponents => acc
  | .all ps | .anyOf ps => f.foldArrayAttach ps acc (fun a p' _ => foldPlayerPred f a p')
  | .not inner => foldPlayerPred f acc inner
  | .metric _ _ rhs => foldValueExpr f acc rhs
  | .controls flt minC =>
    let acc := foldObjectFilter f acc flt
    if f.shortCircuit acc then acc else foldValueExpr f acc minC
  | .controlsMoreThan who pred =>
    let acc := foldPlayerExpr f acc who
    if f.shortCircuit acc then acc else foldObjectPred f acc pred
  | .matchesExpr who => foldPlayerExpr f acc who
termination_by sizeOf p

def foldPlayerExpr {α : Type} (f : ExprFold α) (acc : α) (pe : PlayerExpr) : α :=
  let acc := f.onPlayerExpr pe acc
  if f.shortCircuit acc then acc
  else
    match pe with
    | .you | .activePlayer | .defendingPlayer | .monarch | .target _ | .triggerPlayer _
    | .enchantedPlayer => acc
    | .stepPlayers v | .stepSecondaryPlayers v => f.onVar v acc
    | .controllerOf obj | .ownerOf obj => foldObjectExpr f acc obj
    | .matching _ pred => foldPlayerPred f acc pred
    | .chosenBy ch _ flt =>
      let acc := foldPlayerExpr f acc ch
      if f.shortCircuit acc then acc else foldPlayerFilter f acc flt
    | .randomPlayer flt => foldPlayerFilter f acc flt
termination_by sizeOf pe

def foldCombatRolePred {α : Type} (f : ExprFold α) (acc : α) (r : CombatRolePred) : α :=
  match r with
  | .attacking | .attackingAlone | .blocking | .blocked | .unblocked => acc
  | .attackingPlayer who => foldPlayerExpr f acc who
  | .blockingObject atk => foldObjectExpr f acc atk
termination_by sizeOf r

def foldObjectOrPlayerExpr {α : Type} (f : ExprFold α) (acc : α) (e : ObjectOrPlayerExpr) : α :=
  match e with
  | .object o => foldObjectExpr f acc o
  | .player p => foldPlayerExpr f acc p
  | .either o p =>
    let acc := foldObjectExpr f acc o
    if f.shortCircuit acc then acc else foldPlayerExpr f acc p
termination_by sizeOf e

def foldRecipientFilter {α : Type} (f : ExprFold α) (acc : α) (rf : RecipientFilter) : α :=
  match rf with
  | .any => acc
  | .player pf => foldPlayerFilter f acc pf
  | .object of => foldObjectFilter f acc of
  | .playerOrObject pf of =>
    let acc := foldPlayerFilter f acc pf
    if f.shortCircuit acc then acc else foldObjectFilter f acc of
termination_by sizeOf rf

def foldZoneOwnerSpec {α : Type} (f : ExprFold α) (acc : α) (zo : ZoneOwnerSpec) : α :=
  if f.skipZoneOwner zo then acc
  else
    match zo with
    | .any => acc
    | .matching pf => foldPlayerFilter f acc pf
    | .ofPlayer pe => foldPlayerExpr f acc pe
termination_by sizeOf zo

def foldZoneSetSpec {α : Type} (f : ExprFold α) (acc : α) (zs : ZoneSetSpec) : α :=
  match zs with
  | ⟨_, owner⟩ => foldZoneOwnerSpec f acc owner
termination_by sizeOf zs

def foldObjectHistoryPred {α : Type} (f : ExprFold α) (acc : α) (h : ObjectHistoryPred) : α :=
  match h with
  | .enteredThisTurn | .enteredFrom _ _ | .attackedThisTurn | .wasDealtDamageThisTurn
  | .wasDealtDamageByThisThisTurn
  | .putIntoGraveyardFromBattlefieldThisTurn | .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn | .drawnThisTurn | .discardedThisTurn => acc
  | .dealtDamageThisTurn _ rec? _ =>
    match rec? with
    | none => acc
    | some r => if f.shortCircuit acc then acc else foldRecipientFilter f acc r
  | .receivedCounterThisTurn _ byPlayer? =>
    match byPlayer? with
    | none => acc
    | some p => if f.shortCircuit acc then acc else foldPlayerFilter f acc p
termination_by sizeOf h

def foldObjectPred {α : Type} (f : ExprFold α) (acc : α) (op : ObjectPred) : α :=
  if f.skipObjectPred op then acc
  else
    let acc := f.onObjectPred op acc
    if f.shortCircuit acc then acc
    else
      match op with
      | .all ps | .any ps => f.foldArrayAttach ps acc (fun a p _ => foldObjectPred f a p)
      | .not p => foldObjectPred f acc p
      | .hasType _ | .hasSupertype _ | .colorCount _ _ | .named _ | .hasKeyword _
      | .isToken _ | .isFaceDown _ | .isCopy _ | .isCommander | .isKind _
      | .tapped _ | .phasedOut _ | .hasDesignation _ | .isModified | .wasCast | .castFrom _
      | .chosenAnchorIs _ => acc
      | .hasSubtype sr => f.foldSubtypeRef acc sr
      | .hasColor cr => f.foldColorRef acc cr
      | .stat _ _ rhs | .counterCount _ _ rhs => foldValueExpr f acc rhs
      | .statParity _ pr => f.foldParityRef acc pr
      | .combatRole r => foldCombatRolePred f acc r
      | .sameAs r | .otherThan r => f.foldObjectRef acc r
      | .controlledBy pf | .ownedBy pf | .attachedToPlayer pf => foldPlayerFilter f acc pf
      | .attachedTo host | .shares _ host => foldObjectExpr f acc host
      | .hasAttachment flt => foldObjectFilter f acc flt
      | .targets tgt => foldObjectOrPlayerExpr f acc tgt
      | .history h => foldObjectHistoryPred f acc h
termination_by sizeOf op

def foldObjectFilter {α : Type} (f : ExprFold α) (acc : α) (flt : ObjectFilter) : α :=
  match flt with
  | ⟨zones, pred⟩ =>
    let acc := foldZoneSetSpec f acc zones
    if f.shortCircuit acc then acc else foldObjectPred f acc pred
termination_by sizeOf flt

def foldObjectExpr {α : Type} (f : ExprFold α) (acc : α) (oe : ObjectExpr) : α :=
  let acc := f.onObjectExpr oe acc
  if f.shortCircuit acc then acc
  else
    match oe with
    | .this | .target _ | .allTargets | .attachedHost | .triggerSubject | .costPaidObjects
    | .convokedByThis => acc
    | .candidate => acc
    | .spellsCastThisTurn who => foldPlayerFilter f acc who
    | .stepObjects v => f.onVar v acc
    | .targetsOf o | .linkedExile o | .linkedObjects o | .extremum _ _ o =>
      foldObjectExpr f acc o
    | .inZones zs pred =>
      let acc := foldZoneSetSpec f acc zs
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .topOfLibrary owner cnt =>
      let acc := foldPlayerExpr f acc owner
      if f.shortCircuit acc then acc else foldValueExpr f acc cnt
    | .filter objs pred =>
      let acc := foldObjectExpr f acc objs
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .union es => f.foldArrayAttach es acc (fun a e _ => foldObjectExpr f a e)
    | .diff a b =>
      let acc := foldObjectExpr f acc a
      if f.shortCircuit acc then acc else foldObjectExpr f acc b
termination_by sizeOf oe

def foldValueExpr {α : Type} (f : ExprFold α) (acc : α) (ve : ValueExpr) : α :=
  let acc := f.onValueExpr ve acc
  if f.shortCircuit acc then acc
  else
    match ve with
    | .const _ | .chosenX | .eventAmount | .targetCount | .chosenNumberOnSource => acc
    | .stepMetric _ v => f.onVar v acc
    | .objectStat _ o | .objectBaseStat _ o | .counterCount _ o | .aggregate _ _ o | .basicLandTypeCount o
    | .cardTypeCount o | .subtypeCount _ o | .colorCountAmong o | .manaSymbols _ o
    | .manaSpent o _ | .castCount _ o | .maxSameNameCount o =>
      foldObjectExpr f acc o
    | .playerMetric _ who => foldPlayerExpr f acc who
    | .maxControlled pf pred =>
      let acc := foldPlayerFilter f acc pf
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .countSacrificedThisTurn who pred _ =>
      let acc := foldPlayerExpr f acc who
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .binary _ a b =>
      let acc := foldValueExpr f acc a
      if f.shortCircuit acc then acc else foldValueExpr f acc b
termination_by sizeOf ve

end

def foldLibraryPosSpec {α : Type} (f : ExprFold α) (acc : α) : LibraryPosSpec → α
  | .top | .bottom | .bottomRandom | .shuffledIn => acc
  | .fromTop v => f.foldValueExpr acc v

def foldEventPattern {α : Type} (f : ExprFold α) (acc : α) : EventPattern → α
  | .permanentEntered p _ | .permanentDied p _ | .permanentLeftBattlefield p
  | .sacrificedPermanent p
  | .permanentReturnedToHand p | .attackedWith p _ | .castSpell p
  | .discardedCard p | .exerted p | .cardExiled p | .cardLeftGraveyard p => f.foldObjectPred acc p
  | .drewCard _ | .milledCard _ | .gainedLife _ | .lostLife _ | .dealtDamage _ _
  | .activatedLoyalty | .beheld _ | .proliferated | .facedDilemma _ => acc

def foldEventHistoryPred {α : Type} (f : ExprFold α) (acc : α) (hp : EventHistoryPred) : α :=
  let acc := f.onEventHistoryPred hp acc
  if f.shortCircuit acc then acc
  else
    match hp with
    | .scriedThisTurn who | .surveilledThisTurn who => f.foldPlayerFilter acc who
    | .eventOccurredThisTurn who pat | .eventOccurredLastTurn who pat =>
      let acc := f.foldPlayerFilter acc who
      if f.shortCircuit acc then acc else f.foldEventPattern acc pat
    | .nthResolutionThisTurn _ | .optionalOnceUnusedThisTurn | .playerAttackedYouLastTurn => acc

def foldCondition {α : Type} (f : ExprFold α) (acc : α) (c : Condition) : α :=
  let acc := f.onCondition c acc
  if f.shortCircuit acc then acc
  else
    match c with
    | .cmp _ a b =>
      let acc := f.foldValueExpr acc a
      if f.shortCircuit acc then acc else f.foldValueExpr acc b
    | .exists o | .allShare o _ => f.foldObjectExpr acc o
    | .forAll o p =>
      let acc := f.foldObjectExpr acc o
      if f.shortCircuit acc then acc else f.foldObjectPred acc p
    | .playerPred w p =>
      let acc := f.foldPlayerExpr acc w
      if f.shortCircuit acc then acc else f.foldPlayerPred acc p
    | .castPred cp => f.foldCastContextPred acc cp
    | .turnHistory hp => f.foldEventHistoryPred acc hp
    | .stepSucceeded v => f.onVar v acc
    | .duringStep _ | .duringPhase _ | .beforeFirstCombatAttackers | .isYourTurn | .isNight => acc
    | .all cs | .any cs => f.foldArrayAttach cs acc (fun a c' _ => foldCondition f a c')
    | .not inner => foldCondition f acc inner
termination_by sizeOf c

def foldDurationExpr {α : Type} (f : ExprFold α) (acc : α) : DurationExpr → α
  | .untilEndOfTurn | .untilEndOfCombat | .untilEndOfStepOrPhase _
  | .untilStepOrPhase _ | .untilYourNextStep _ | .untilControllersNextUntap | .indefinite | .perpetual => acc
  | .untilNextTurnOf w | .untilEndOfNextTurnOf w | .whilePlayerHasCounter w _ =>
    f.foldPlayerExpr acc w
  | .whileControlledBy o w =>
    let acc := f.foldObjectExpr acc o
    if f.shortCircuit acc then acc else f.foldPlayerExpr acc w
  | .untilLeavesBattlefield o | .whileHasCounter o _ | .whileInZone o _ | .whileTapped o
  | .untilAnotherExiledWith o =>
    f.foldObjectExpr acc o

end ExprFold

/-- Exhaustive bottom-up (post-order) structural rewriter over all Layer-1
expression AST nodes (`Expr.lean`). Every sub-expression is traversed totally
before applying the node hook (so substituted trees are never re-traversed). -/
structure ExprTransform where
  onVar : VarId → VarId := id
  onSubtypeRef : SubtypeRef → SubtypeRef := id
  onColorRef : ColorRef → ColorRef := id
  onParityRef : ParityRef → ParityRef := id
  onObjectRef : ObjectRef → ObjectRef := id
  onPlayerFilter : PlayerFilter → PlayerFilter := id
  onPlayerPred : PlayerPred → PlayerPred := id
  onPlayerExpr : PlayerExpr → PlayerExpr := id
  onObjectPred : ObjectPred → ObjectPred := id
  onObjectExpr : ObjectExpr → ObjectExpr := id
  onValueExpr : ValueExpr → ValueExpr := id
  onCondition : Condition → Condition := id

namespace ExprTransform

def mapSubtypeRef (tr : ExprTransform) (sr : SubtypeRef) : SubtypeRef :=
  let sr' :=
    match sr with
    | .literal s => .literal s
    | .chosenOnSource => .chosenOnSource
    | .fromStep v => .fromStep (tr.onVar v)
  tr.onSubtypeRef sr'

def mapColorRef (tr : ExprTransform) (cr : ColorRef) : ColorRef :=
  let cr' :=
    match cr with
    | .literal c => .literal c
    | .chosenOnSource => .chosenOnSource
    | .commanderIdentity => .commanderIdentity
    | .fromStep v => .fromStep (tr.onVar v)
  tr.onColorRef cr'

def mapParityRef (tr : ExprTransform) (pr : ParityRef) : ParityRef :=
  let pr' :=
    match pr with
    | .odd => .odd
    | .even => .even
    | .chosenOnSource => .chosenOnSource
    | .fromStep v => .fromStep (tr.onVar v)
  tr.onParityRef pr'

def mapObjectRef (tr : ExprTransform) (r : ObjectRef) : ObjectRef :=
  let r' :=
    match r with
    | .this => .this
    | .target slot => .target slot
    | .attachedHost => .attachedHost
    | .triggerSubject => .triggerSubject
    | .stepVar v => .stepVar (tr.onVar v)
  tr.onObjectRef r'

def mapCastContextPred (tr : ExprTransform) (cp : CastContextPred) : CastContextPred :=
  cp.mapObjRef tr.mapObjectRef

mutual

def mapPlayerFilter (tr : ExprTransform) (pf : PlayerFilter) : PlayerFilter :=
  match pf with
  | ⟨rel, pred⟩ => tr.onPlayerFilter ⟨rel, mapPlayerPred tr pred⟩
termination_by sizeOf pf

def mapPlayerPred (tr : ExprTransform) (p : PlayerPred) : PlayerPred :=
  let p' :=
    match p with
    | .any => .any
    | .all ps => .all (ps.attach.map fun ⟨p', _⟩ => mapPlayerPred tr p')
    | .anyOf ps => .anyOf (ps.attach.map fun ⟨p', _⟩ => mapPlayerPred tr p')
    | .not inner => .not (mapPlayerPred tr inner)
    | .hasDesignation d => .hasDesignation d
    | .isMonarch => .isMonarch
    | .isActivePlayer => .isActivePlayer
    | .isDefendingPlayer => .isDefendingPlayer
    | .metric m op rhs => .metric m op (mapValueExpr tr rhs)
    | .controls flt minC => .controls (mapObjectFilter tr flt) (mapValueExpr tr minC)
    | .controlsMoreThan who pred => .controlsMoreThan (mapPlayerExpr tr who) (mapObjectPred tr pred)
    | .isSeat idx => .isSeat idx
    | .thatPlayer => .thatPlayer
    | .matchesExpr who => .matchesExpr (mapPlayerExpr tr who)
    | .mostLifeAmongOpponents => .mostLifeAmongOpponents
  tr.onPlayerPred p'
termination_by sizeOf p

def mapPlayerExpr (tr : ExprTransform) (pe : PlayerExpr) : PlayerExpr :=
  let pe' :=
    match pe with
    | .you => .you
    | .activePlayer => .activePlayer
    | .defendingPlayer => .defendingPlayer
    | .monarch => .monarch
    | .target slot => .target slot
    | .controllerOf obj => .controllerOf (mapObjectExpr tr obj)
    | .ownerOf obj => .ownerOf (mapObjectExpr tr obj)
    | .triggerPlayer role => .triggerPlayer role
    | .stepPlayers v => .stepPlayers (tr.onVar v)
    | .stepSecondaryPlayers v => .stepSecondaryPlayers (tr.onVar v)
    | .matching rel pred => .matching rel (mapPlayerPred tr pred)
    | .chosenBy ch cnt flt => .chosenBy (mapPlayerExpr tr ch) cnt (mapPlayerFilter tr flt)
    | .randomPlayer flt => .randomPlayer (mapPlayerFilter tr flt)
    | .enchantedPlayer => .enchantedPlayer
  tr.onPlayerExpr pe'
termination_by sizeOf pe

def mapCombatRolePred (tr : ExprTransform) (r : CombatRolePred) : CombatRolePred :=
  match r with
  | .attacking => .attacking
  | .attackingPlayer who => .attackingPlayer (mapPlayerExpr tr who)
  | .attackingAlone => .attackingAlone
  | .blocking => .blocking
  | .blockingObject atk => .blockingObject (mapObjectExpr tr atk)
  | .blocked => .blocked
  | .unblocked => .unblocked
termination_by sizeOf r

def mapObjectOrPlayerExpr (tr : ExprTransform) (e : ObjectOrPlayerExpr) : ObjectOrPlayerExpr :=
  match e with
  | .object o => .object (mapObjectExpr tr o)
  | .player p => .player (mapPlayerExpr tr p)
  | .either o p => .either (mapObjectExpr tr o) (mapPlayerExpr tr p)
termination_by sizeOf e

def mapRecipientFilter (tr : ExprTransform) (rf : RecipientFilter) : RecipientFilter :=
  match rf with
  | .player pf => .player (mapPlayerFilter tr pf)
  | .object of => .object (mapObjectFilter tr of)
  | .playerOrObject pf of => .playerOrObject (mapPlayerFilter tr pf) (mapObjectFilter tr of)
  | .any => .any
termination_by sizeOf rf

def mapZoneOwnerSpec (tr : ExprTransform) (zo : ZoneOwnerSpec) : ZoneOwnerSpec :=
  match zo with
  | .any => .any
  | .matching pf => .matching (mapPlayerFilter tr pf)
  | .ofPlayer pe => .ofPlayer (mapPlayerExpr tr pe)
termination_by sizeOf zo

def mapZoneSetSpec (tr : ExprTransform) (zs : ZoneSetSpec) : ZoneSetSpec :=
  match zs with
  | ⟨zones, owner⟩ => ⟨zones, mapZoneOwnerSpec tr owner⟩
termination_by sizeOf zs

def mapObjectHistoryPred (tr : ExprTransform) (h : ObjectHistoryPred) : ObjectHistoryPred :=
  match h with
  | .enteredThisTurn => .enteredThisTurn
  | .enteredFrom z yourZ => .enteredFrom z yourZ
  | .attackedThisTurn => .attackedThisTurn
  | .dealtDamageThisTurn co rec? tto =>
    let rec'? := match rec? with | none => none | some r => some (mapRecipientFilter tr r)
    .dealtDamageThisTurn co rec'? tto
  | .wasDealtDamageThisTurn => .wasDealtDamageThisTurn
  | .wasDealtDamageByThisThisTurn => .wasDealtDamageByThisThisTurn
  | .receivedCounterThisTurn k? bp? =>
    let bp'? := match bp? with | none => none | some p => some (mapPlayerFilter tr p)
    .receivedCounterThisTurn k? bp'?
  | .putIntoGraveyardFromBattlefieldThisTurn => .putIntoGraveyardFromBattlefieldThisTurn
  | .putIntoGraveyardFromAnywhereThisTurn => .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn => .putIntoGraveyardFromLibraryThisTurn
  | .drawnThisTurn => .drawnThisTurn
  | .discardedThisTurn => .discardedThisTurn
termination_by sizeOf h

def mapObjectPred (tr : ExprTransform) (op : ObjectPred) : ObjectPred :=
  let op' :=
    match op with
    | .all ps => .all (ps.attach.map fun ⟨p, _⟩ => mapObjectPred tr p)
    | .any ps => .any (ps.attach.map fun ⟨p, _⟩ => mapObjectPred tr p)
    | .not p => .not (mapObjectPred tr p)
    | .hasType t => .hasType t
    | .hasSupertype s => .hasSupertype s
    | .hasSubtype sr => .hasSubtype (tr.mapSubtypeRef sr)
    | .hasColor cr => .hasColor (tr.mapColorRef cr)
    | .colorCount cmp n => .colorCount cmp n
    | .named nr => .named nr
    | .hasKeyword kw => .hasKeyword kw
    | .stat k cmp rhs => .stat k cmp (mapValueExpr tr rhs)
    | .statParity k pr => .statParity k (tr.mapParityRef pr)
    | .isToken v => .isToken v
    | .isFaceDown v => .isFaceDown v
    | .isCopy v => .isCopy v
    | .isCommander => .isCommander
    | .isKind k => .isKind k
    | .tapped v => .tapped v
    | .phasedOut v => .phasedOut v
    | .combatRole r => .combatRole (mapCombatRolePred tr r)
    | .hasDesignation tag => .hasDesignation tag
    | .isModified => .isModified
    | .counterCount k? cmp rhs => .counterCount k? cmp (mapValueExpr tr rhs)
    | .sameAs r => .sameAs (tr.mapObjectRef r)
    | .otherThan r => .otherThan (tr.mapObjectRef r)
    | .controlledBy pf => .controlledBy (mapPlayerFilter tr pf)
    | .ownedBy pf => .ownedBy (mapPlayerFilter tr pf)
    | .attachedTo host => .attachedTo (mapObjectExpr tr host)
    | .attachedToPlayer pf => .attachedToPlayer (mapPlayerFilter tr pf)
    | .hasAttachment flt => .hasAttachment (mapObjectFilter tr flt)
    | .targets tgt => .targets (mapObjectOrPlayerExpr tr tgt)
    | .shares ch o => .shares ch (mapObjectExpr tr o)
    | .wasCast => .wasCast
    | .castFrom z => .castFrom z
    | .history h => .history (mapObjectHistoryPred tr h)
    | .chosenAnchorIs anchor => .chosenAnchorIs anchor
  tr.onObjectPred op'
termination_by sizeOf op

def mapObjectFilter (tr : ExprTransform) (flt : ObjectFilter) : ObjectFilter :=
  match flt with
  | ⟨zones, pred⟩ => ⟨mapZoneSetSpec tr zones, mapObjectPred tr pred⟩
termination_by sizeOf flt

def mapObjectExpr (tr : ExprTransform) (oe : ObjectExpr) : ObjectExpr :=
  let oe' :=
    match oe with
    | .this => .this
    | .target slot => .target slot
    | .allTargets => .allTargets
    | .attachedHost => .attachedHost
    | .triggerSubject => .triggerSubject
    | .targetsOf stackObj => .targetsOf (mapObjectExpr tr stackObj)
    | .stepObjects v => .stepObjects (tr.onVar v)
    | .linkedExile src => .linkedExile (mapObjectExpr tr src)
    | .linkedObjects src => .linkedObjects (mapObjectExpr tr src)
    | .costPaidObjects => .costPaidObjects
    | .convokedByThis => .convokedByThis
    | .candidate => .candidate
    | .spellsCastThisTurn who => .spellsCastThisTurn (mapPlayerFilter tr who)
    | .inZones zs pred => .inZones (mapZoneSetSpec tr zs) (mapObjectPred tr pred)
    | .topOfLibrary owner cnt => .topOfLibrary (mapPlayerExpr tr owner) (mapValueExpr tr cnt)
    | .extremum dir m among => .extremum dir m (mapObjectExpr tr among)
    | .filter objs pred => .filter (mapObjectExpr tr objs) (mapObjectPred tr pred)
    | .union es => .union (es.attach.map fun ⟨e, _⟩ => mapObjectExpr tr e)
    | .diff a b => .diff (mapObjectExpr tr a) (mapObjectExpr tr b)
  tr.onObjectExpr oe'
termination_by sizeOf oe

def mapValueExpr (tr : ExprTransform) (ve : ValueExpr) : ValueExpr :=
  let ve' :=
    match ve with
    | .const n => .const n
    | .chosenX => .chosenX
    | .eventAmount => .eventAmount
    | .targetCount => .targetCount
    | .objectStat k obj => .objectStat k (mapObjectExpr tr obj)
    | .objectBaseStat k obj => .objectBaseStat k (mapObjectExpr tr obj)
    | .counterCount k? obj => .counterCount k? (mapObjectExpr tr obj)
    | .aggregate op m objs => .aggregate op m (mapObjectExpr tr objs)
    | .basicLandTypeCount objs => .basicLandTypeCount (mapObjectExpr tr objs)
    | .cardTypeCount objs => .cardTypeCount (mapObjectExpr tr objs)
    | .subtypeCount cat objs => .subtypeCount cat (mapObjectExpr tr objs)
    | .colorCountAmong objs => .colorCountAmong (mapObjectExpr tr objs)
    | .playerMetric m who => .playerMetric m (mapPlayerExpr tr who)
    | .maxControlled pf pred => .maxControlled (mapPlayerFilter tr pf) (mapObjectPred tr pred)
    | .manaSymbols col? objs => .manaSymbols col? (mapObjectExpr tr objs)
    | .manaSpent obj dc => .manaSpent (mapObjectExpr tr obj) dc
    | .castCount k obj => .castCount k (mapObjectExpr tr obj)
    | .stepMetric m v => .stepMetric m (tr.onVar v)
    | .chosenNumberOnSource => .chosenNumberOnSource
    | .countSacrificedThisTurn who pred excl =>
      .countSacrificedThisTurn (mapPlayerExpr tr who) (mapObjectPred tr pred) excl
    | .maxSameNameCount objs => .maxSameNameCount (mapObjectExpr tr objs)
    | .binary op a b => .binary op (mapValueExpr tr a) (mapValueExpr tr b)
  tr.onValueExpr ve'
termination_by sizeOf ve

end

def mapLibraryPosSpec (tr : ExprTransform) : LibraryPosSpec → LibraryPosSpec
  | .top => .top
  | .bottom => .bottom
  | .bottomRandom => .bottomRandom
  | .fromTop v => .fromTop (tr.mapValueExpr v)
  | .shuffledIn => .shuffledIn

def mapEventPattern (tr : ExprTransform) : EventPattern → EventPattern
  | .permanentEntered p n => .permanentEntered (tr.mapObjectPred p) n
  | .permanentDied p n => .permanentDied (tr.mapObjectPred p) n
  | .permanentLeftBattlefield p => .permanentLeftBattlefield (tr.mapObjectPred p)
  | .sacrificedPermanent p => .sacrificedPermanent (tr.mapObjectPred p)
  | .permanentReturnedToHand p => .permanentReturnedToHand (tr.mapObjectPred p)
  | .attackedWith p n => .attackedWith (tr.mapObjectPred p) n
  | .castSpell p => .castSpell (tr.mapObjectPred p)
  | .drewCard n => .drewCard n
  | .discardedCard p => .discardedCard (tr.mapObjectPred p)
  | .milledCard n => .milledCard n
  | .gainedLife n => .gainedLife n
  | .lostLife n => .lostLife n
  | .dealtDamage co nco => .dealtDamage co nco
  | .activatedLoyalty => .activatedLoyalty
  | .beheld sub => .beheld sub
  | .proliferated => .proliferated
  | .facedDilemma n => .facedDilemma n
  | .exerted p => .exerted (tr.mapObjectPred p)
  | .cardExiled p => .cardExiled (tr.mapObjectPred p)
  | .cardLeftGraveyard p => .cardLeftGraveyard (tr.mapObjectPred p)

def mapEventHistoryPred (tr : ExprTransform) : EventHistoryPred → EventHistoryPred
  | .scriedThisTurn who => .scriedThisTurn (tr.mapPlayerFilter who)
  | .surveilledThisTurn who => .surveilledThisTurn (tr.mapPlayerFilter who)
  | .eventOccurredThisTurn who pat =>
    .eventOccurredThisTurn (tr.mapPlayerFilter who) (tr.mapEventPattern pat)
  | .eventOccurredLastTurn who pat =>
    .eventOccurredLastTurn (tr.mapPlayerFilter who) (tr.mapEventPattern pat)
  | .playerAttackedYouLastTurn => .playerAttackedYouLastTurn
  | .nthResolutionThisTurn n => .nthResolutionThisTurn n
  | .optionalOnceUnusedThisTurn => .optionalOnceUnusedThisTurn

def mapCondition (tr : ExprTransform) (c : Condition) : Condition :=
  let c' :=
    match c with
    | .cmp op a b => .cmp op (tr.mapValueExpr a) (tr.mapValueExpr b)
    | .exists o => .exists (tr.mapObjectExpr o)
    | .forAll o p => .forAll (tr.mapObjectExpr o) (tr.mapObjectPred p)
    | .allShare o ch => .allShare (tr.mapObjectExpr o) ch
    | .playerPred w p => .playerPred (tr.mapPlayerExpr w) (tr.mapPlayerPred p)
    | .castPred cp => .castPred (tr.mapCastContextPred cp)
    | .turnHistory hp => .turnHistory (tr.mapEventHistoryPred hp)
    | .stepSucceeded v => .stepSucceeded (tr.onVar v)
    | .duringStep s => .duringStep s
    | .duringPhase p => .duringPhase p
    | .beforeFirstCombatAttackers => .beforeFirstCombatAttackers
    | .isYourTurn => .isYourTurn
    | .isNight => .isNight
    | .all cs => .all (cs.attach.map fun ⟨c', _⟩ => mapCondition tr c')
    | .any cs => .any (cs.attach.map fun ⟨c', _⟩ => mapCondition tr c')
    | .not inner => .not (mapCondition tr inner)
  tr.onCondition c'
termination_by sizeOf c

def mapDurationExpr (tr : ExprTransform) : DurationExpr → DurationExpr
  | .untilEndOfTurn => .untilEndOfTurn
  | .untilEndOfCombat => .untilEndOfCombat
  | .untilEndOfStepOrPhase sp => .untilEndOfStepOrPhase sp
  | .untilStepOrPhase sp => .untilStepOrPhase sp
  | .untilYourNextStep st => .untilYourNextStep st
  | .untilControllersNextUntap => .untilControllersNextUntap
  | .untilNextTurnOf w => .untilNextTurnOf (tr.mapPlayerExpr w)
  | .untilEndOfNextTurnOf w => .untilEndOfNextTurnOf (tr.mapPlayerExpr w)
  | .whileControlledBy o w => .whileControlledBy (tr.mapObjectExpr o) (tr.mapPlayerExpr w)
  | .untilLeavesBattlefield o => .untilLeavesBattlefield (tr.mapObjectExpr o)
  | .whileHasCounter o k => .whileHasCounter (tr.mapObjectExpr o) k
  | .whilePlayerHasCounter w k => .whilePlayerHasCounter (tr.mapPlayerExpr w) k
  | .whileInZone o z => .whileInZone (tr.mapObjectExpr o) z
  | .whileTapped o => .whileTapped (tr.mapObjectExpr o)
  | .untilAnotherExiledWith o => .untilAnotherExiledWith (tr.mapObjectExpr o)
  | .indefinite => .indefinite
  | .perpetual => .perpetual

end ExprTransform

private def mentionsTargetFold : ExprFold Bool := {
  shortCircuit := id
  onObjectRef := fun r acc => acc || match r with | .target _ => true | _ => false
  onPlayerExpr := fun p acc => acc || match p with | .target _ => true | _ => false
  onObjectExpr := fun o acc => acc || match o with | .target _ | .allTargets => true | _ => false
  onValueExpr := fun v acc => acc || v == .targetCount
}

/-- Whether `v` references a chosen target (`ObjectExpr.target` / `PlayerExpr.target`),
so cost computation must evaluate it after CR 601.2c target selection. -/
def ValueExpr.mentionsTarget (v : ValueExpr) : Bool :=
  mentionsTargetFold.foldValueExpr false v

/-- Whether `c` references a chosen target (`ObjectExpr.target` / `PlayerExpr.target`),
so cost computation must evaluate it after CR 601.2c target selection. -/
def Condition.mentionsTarget (c : Condition) : Bool :=
  mentionsTargetFold.foldCondition false c

end Mtg.Engine
