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

@[inline] def foldArray {α β : Type} (f : ExprFold α) (step : α → β → α) (acc : α)
    (xs : Array β) : α :=
  Id.run do
    let mut a := acc
    for x in xs do
      if f.shortCircuit a then return a
      a := step a x
    return a

@[inline] def foldOption {α β : Type} (f : ExprFold α) (step : α → β → α) (acc : α)
    (x? : Option β) : α :=
  match x? with
  | none => acc
  | some x => if f.shortCircuit acc then acc else step acc x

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
    | .hasXInManaCost _ => acc

mutual

partial def foldPlayerFilter {α : Type} (f : ExprFold α) (acc : α) (pf : PlayerFilter) : α :=
  foldPlayerPred f acc pf.pred

partial def foldPlayerPred {α : Type} (f : ExprFold α) (acc : α) : PlayerPred → α
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer
  | .isDefendingPlayer | .isSeat _ | .thatPlayer => acc
  | .all ps | .anyOf ps => f.foldArray (foldPlayerPred f) acc ps
  | .not p => foldPlayerPred f acc p
  | .metric _ _ rhs => foldValueExpr f acc rhs
  | .controls flt minC =>
    let acc := foldObjectFilter f acc flt
    if f.shortCircuit acc then acc else foldValueExpr f acc minC
  | .matchesExpr who => foldPlayerExpr f acc who

partial def foldPlayerExpr {α : Type} (f : ExprFold α) (acc : α) (pe : PlayerExpr) : α :=
  let acc := f.onPlayerExpr pe acc
  if f.shortCircuit acc then acc
  else
    match pe with
    | .you | .activePlayer | .defendingPlayer | .monarch | .target _ | .triggerPlayer _
    | .enchantedPlayer => acc
    | .stepPlayers v => f.onVar v acc
    | .controllerOf obj | .ownerOf obj => foldObjectExpr f acc obj
    | .matching _ pred => foldPlayerPred f acc pred
    | .chosenBy ch _ flt =>
      let acc := foldPlayerExpr f acc ch
      if f.shortCircuit acc then acc else foldPlayerFilter f acc flt
    | .randomPlayer flt => foldPlayerFilter f acc flt

partial def foldCombatRolePred {α : Type} (f : ExprFold α) (acc : α) : CombatRolePred → α
  | .attacking | .attackingAlone | .blocking | .blocked | .unblocked => acc
  | .attackingPlayer who => foldPlayerExpr f acc who
  | .blockingObject atk => foldObjectExpr f acc atk

partial def foldObjectOrPlayerExpr {α : Type} (f : ExprFold α) (acc : α) : ObjectOrPlayerExpr → α
  | .object o => foldObjectExpr f acc o
  | .player p => foldPlayerExpr f acc p
  | .either o p =>
    let acc := foldObjectExpr f acc o
    if f.shortCircuit acc then acc else foldPlayerExpr f acc p

partial def foldRecipientFilter {α : Type} (f : ExprFold α) (acc : α) : RecipientFilter → α
  | .any => acc
  | .player pf => foldPlayerFilter f acc pf
  | .object of => foldObjectFilter f acc of
  | .playerOrObject pf of =>
    let acc := foldPlayerFilter f acc pf
    if f.shortCircuit acc then acc else foldObjectFilter f acc of

partial def foldZoneOwnerSpec {α : Type} (f : ExprFold α) (acc : α) (zo : ZoneOwnerSpec) : α :=
  if f.skipZoneOwner zo then acc
  else
    match zo with
    | .any => acc
    | .matching pf => foldPlayerFilter f acc pf
    | .ofPlayer pe => foldPlayerExpr f acc pe

partial def foldZoneSetSpec {α : Type} (f : ExprFold α) (acc : α) (zs : ZoneSetSpec) : α :=
  foldZoneOwnerSpec f acc zs.owner

partial def foldObjectHistoryPred {α : Type} (f : ExprFold α) (acc : α) : ObjectHistoryPred → α
  | .enteredThisTurn | .enteredFrom _ _ | .attackedThisTurn | .wasDealtDamageThisTurn
  | .putIntoGraveyardFromBattlefieldThisTurn | .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn | .drawnThisTurn => acc
  | .dealtDamageThisTurn _ rec? _ => f.foldOption (foldRecipientFilter f) acc rec?
  | .receivedCounterThisTurn _ byPlayer? => f.foldOption (foldPlayerFilter f) acc byPlayer?

partial def foldObjectPred {α : Type} (f : ExprFold α) (acc : α) (op : ObjectPred) : α :=
  if f.skipObjectPred op then acc
  else
    let acc := f.onObjectPred op acc
    if f.shortCircuit acc then acc
    else
      match op with
      | .all ps | .any ps => f.foldArray (foldObjectPred f) acc ps
      | .not p => foldObjectPred f acc p
      | .hasType _ | .hasSupertype _ | .colorCount _ _ | .named _ | .hasKeyword _
      | .isToken _ | .isFaceDown _ | .isCopy _ | .isCommander | .isKind _
      | .tapped _ | .phasedOut _ | .hasDesignation _ | .wasCast | .castFrom _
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

partial def foldObjectFilter {α : Type} (f : ExprFold α) (acc : α) (flt : ObjectFilter) : α :=
  let acc := foldZoneSetSpec f acc flt.zones
  if f.shortCircuit acc then acc else foldObjectPred f acc flt.pred

partial def foldObjectExpr {α : Type} (f : ExprFold α) (acc : α) (oe : ObjectExpr) : α :=
  let acc := f.onObjectExpr oe acc
  if f.shortCircuit acc then acc
  else
    match oe with
    | .this | .target _ | .allTargets | .attachedHost | .triggerSubject | .costPaidObjects => acc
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
    | .union es => f.foldArray (foldObjectExpr f) acc es
    | .diff a b =>
      let acc := foldObjectExpr f acc a
      if f.shortCircuit acc then acc else foldObjectExpr f acc b

partial def foldValueExpr {α : Type} (f : ExprFold α) (acc : α) (ve : ValueExpr) : α :=
  let acc := f.onValueExpr ve acc
  if f.shortCircuit acc then acc
  else
    match ve with
    | .const _ | .chosenX | .eventAmount | .chosenNumberOnSource => acc
    | .stepMetric _ v => f.onVar v acc
    | .objectStat _ o | .counterCount _ o | .aggregate _ _ o | .basicLandTypeCount o
    | .cardTypeCount o | .subtypeCount _ o | .colorCountAmong o | .manaSymbols _ o
    | .manaSpent o _ | .castCount _ o =>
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

end

def foldLibraryPosSpec {α : Type} (f : ExprFold α) (acc : α) : LibraryPosSpec → α
  | .top | .bottom | .bottomRandom | .shuffledIn => acc
  | .fromTop v => f.foldValueExpr acc v

def foldEventPattern {α : Type} (f : ExprFold α) (acc : α) : EventPattern → α
  | .permanentEntered p _ | .permanentDied p _ | .permanentLeftBattlefield p
  | .permanentReturnedToHand p | .attackedWith p _ | .castSpell p
  | .discardedCard p | .exerted p => f.foldObjectPred acc p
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
    | .nthResolutionThisTurn _ | .optionalOnceUnusedThisTurn => acc

partial def foldCondition {α : Type} (f : ExprFold α) (acc : α) (c : Condition) : α :=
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
    | .duringStep _ | .duringPhase _ | .isYourTurn | .isNight => acc
    | .all cs | .any cs => f.foldArray (foldCondition f) acc cs
    | .not c => foldCondition f acc c

def foldDurationExpr {α : Type} (f : ExprFold α) (acc : α) : DurationExpr → α
  | .untilEndOfTurn | .untilEndOfCombat | .untilEndOfStepOrPhase _
  | .untilStepOrPhase _ | .indefinite | .perpetual => acc
  | .untilNextTurnOf w | .untilEndOfNextTurnOf w | .whilePlayerHasCounter w _ =>
    f.foldPlayerExpr acc w
  | .whileControlledBy o w =>
    let acc := f.foldObjectExpr acc o
    if f.shortCircuit acc then acc else f.foldPlayerExpr acc w
  | .untilLeavesBattlefield o | .whileHasCounter o _ | .whileInZone o _ | .whileTapped o =>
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

partial def mapPlayerFilter (tr : ExprTransform) (pf : PlayerFilter) : PlayerFilter :=
  tr.onPlayerFilter { pf with pred := mapPlayerPred tr pf.pred }

partial def mapPlayerPred (tr : ExprTransform) (p : PlayerPred) : PlayerPred :=
  let p' :=
    match p with
    | .any => .any
    | .all ps => .all (ps.map (mapPlayerPred tr))
    | .anyOf ps => .anyOf (ps.map (mapPlayerPred tr))
    | .not inner => .not (mapPlayerPred tr inner)
    | .hasDesignation d => .hasDesignation d
    | .isMonarch => .isMonarch
    | .isActivePlayer => .isActivePlayer
    | .isDefendingPlayer => .isDefendingPlayer
    | .metric m op rhs => .metric m op (mapValueExpr tr rhs)
    | .controls flt minC => .controls (mapObjectFilter tr flt) (mapValueExpr tr minC)
    | .isSeat idx => .isSeat idx
    | .thatPlayer => .thatPlayer
    | .matchesExpr who => .matchesExpr (mapPlayerExpr tr who)
  tr.onPlayerPred p'

partial def mapPlayerExpr (tr : ExprTransform) (pe : PlayerExpr) : PlayerExpr :=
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
    | .matching rel pred => .matching rel (mapPlayerPred tr pred)
    | .chosenBy ch cnt flt => .chosenBy (mapPlayerExpr tr ch) cnt (mapPlayerFilter tr flt)
    | .randomPlayer flt => .randomPlayer (mapPlayerFilter tr flt)
    | .enchantedPlayer => .enchantedPlayer
  tr.onPlayerExpr pe'

partial def mapCombatRolePred (tr : ExprTransform) : CombatRolePred → CombatRolePred
  | .attacking => .attacking
  | .attackingPlayer who => .attackingPlayer (mapPlayerExpr tr who)
  | .attackingAlone => .attackingAlone
  | .blocking => .blocking
  | .blockingObject atk => .blockingObject (mapObjectExpr tr atk)
  | .blocked => .blocked
  | .unblocked => .unblocked

partial def mapObjectOrPlayerExpr (tr : ExprTransform) : ObjectOrPlayerExpr → ObjectOrPlayerExpr
  | .object o => .object (mapObjectExpr tr o)
  | .player p => .player (mapPlayerExpr tr p)
  | .either o p => .either (mapObjectExpr tr o) (mapPlayerExpr tr p)

partial def mapRecipientFilter (tr : ExprTransform) : RecipientFilter → RecipientFilter
  | .player pf => .player (mapPlayerFilter tr pf)
  | .object of => .object (mapObjectFilter tr of)
  | .playerOrObject pf of => .playerOrObject (mapPlayerFilter tr pf) (mapObjectFilter tr of)
  | .any => .any

partial def mapZoneOwnerSpec (tr : ExprTransform) : ZoneOwnerSpec → ZoneOwnerSpec
  | .any => .any
  | .matching pf => .matching (mapPlayerFilter tr pf)
  | .ofPlayer pe => .ofPlayer (mapPlayerExpr tr pe)

partial def mapZoneSetSpec (tr : ExprTransform) (zs : ZoneSetSpec) : ZoneSetSpec :=
  { zs with owner := mapZoneOwnerSpec tr zs.owner }

partial def mapObjectHistoryPred (tr : ExprTransform) : ObjectHistoryPred → ObjectHistoryPred
  | .enteredThisTurn => .enteredThisTurn
  | .enteredFrom z yourZ => .enteredFrom z yourZ
  | .attackedThisTurn => .attackedThisTurn
  | .dealtDamageThisTurn co rec? tto =>
    .dealtDamageThisTurn co (rec?.map (mapRecipientFilter tr)) tto
  | .wasDealtDamageThisTurn => .wasDealtDamageThisTurn
  | .receivedCounterThisTurn k? bp? =>
    .receivedCounterThisTurn k? (bp?.map (mapPlayerFilter tr))
  | .putIntoGraveyardFromBattlefieldThisTurn => .putIntoGraveyardFromBattlefieldThisTurn
  | .putIntoGraveyardFromAnywhereThisTurn => .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn => .putIntoGraveyardFromLibraryThisTurn
  | .drawnThisTurn => .drawnThisTurn

partial def mapObjectPred (tr : ExprTransform) (op : ObjectPred) : ObjectPred :=
  let op' :=
    match op with
    | .all ps => .all (ps.map (mapObjectPred tr))
    | .any ps => .any (ps.map (mapObjectPred tr))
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

partial def mapObjectFilter (tr : ExprTransform) (flt : ObjectFilter) : ObjectFilter :=
  { zones := mapZoneSetSpec tr flt.zones, pred := mapObjectPred tr flt.pred }

partial def mapObjectExpr (tr : ExprTransform) (oe : ObjectExpr) : ObjectExpr :=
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
    | .inZones zs pred => .inZones (mapZoneSetSpec tr zs) (mapObjectPred tr pred)
    | .topOfLibrary owner cnt => .topOfLibrary (mapPlayerExpr tr owner) (mapValueExpr tr cnt)
    | .extremum dir m among => .extremum dir m (mapObjectExpr tr among)
    | .filter objs pred => .filter (mapObjectExpr tr objs) (mapObjectPred tr pred)
    | .union es => .union (es.map (mapObjectExpr tr))
    | .diff a b => .diff (mapObjectExpr tr a) (mapObjectExpr tr b)
  tr.onObjectExpr oe'

partial def mapValueExpr (tr : ExprTransform) (ve : ValueExpr) : ValueExpr :=
  let ve' :=
    match ve with
    | .const n => .const n
    | .chosenX => .chosenX
    | .eventAmount => .eventAmount
    | .objectStat k obj => .objectStat k (mapObjectExpr tr obj)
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
    | .binary op a b => .binary op (mapValueExpr tr a) (mapValueExpr tr b)
  tr.onValueExpr ve'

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

def mapEventHistoryPred (tr : ExprTransform) : EventHistoryPred → EventHistoryPred
  | .scriedThisTurn who => .scriedThisTurn (tr.mapPlayerFilter who)
  | .surveilledThisTurn who => .surveilledThisTurn (tr.mapPlayerFilter who)
  | .eventOccurredThisTurn who pat =>
    .eventOccurredThisTurn (tr.mapPlayerFilter who) (tr.mapEventPattern pat)
  | .eventOccurredLastTurn who pat =>
    .eventOccurredLastTurn (tr.mapPlayerFilter who) (tr.mapEventPattern pat)
  | .nthResolutionThisTurn n => .nthResolutionThisTurn n
  | .optionalOnceUnusedThisTurn => .optionalOnceUnusedThisTurn

partial def mapCondition (tr : ExprTransform) (c : Condition) : Condition :=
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
    | .isYourTurn => .isYourTurn
    | .isNight => .isNight
    | .all cs => .all (cs.map (mapCondition tr))
    | .any cs => .any (cs.map (mapCondition tr))
    | .not inner => .not (mapCondition tr inner)
  tr.onCondition c'

def mapDurationExpr (tr : ExprTransform) : DurationExpr → DurationExpr
  | .untilEndOfTurn => .untilEndOfTurn
  | .untilEndOfCombat => .untilEndOfCombat
  | .untilEndOfStepOrPhase sp => .untilEndOfStepOrPhase sp
  | .untilStepOrPhase sp => .untilStepOrPhase sp
  | .untilNextTurnOf w => .untilNextTurnOf (tr.mapPlayerExpr w)
  | .untilEndOfNextTurnOf w => .untilEndOfNextTurnOf (tr.mapPlayerExpr w)
  | .whileControlledBy o w => .whileControlledBy (tr.mapObjectExpr o) (tr.mapPlayerExpr w)
  | .untilLeavesBattlefield o => .untilLeavesBattlefield (tr.mapObjectExpr o)
  | .whileHasCounter o k => .whileHasCounter (tr.mapObjectExpr o) k
  | .whilePlayerHasCounter w k => .whilePlayerHasCounter (tr.mapPlayerExpr w) k
  | .whileInZone o z => .whileInZone (tr.mapObjectExpr o) z
  | .whileTapped o => .whileTapped (tr.mapObjectExpr o)
  | .indefinite => .indefinite
  | .perpetual => .perpetual

end ExprTransform

private def mentionsTargetFold : ExprFold Bool := {
  shortCircuit := id
  onObjectRef := fun r acc => acc || match r with | .target _ => true | _ => false
  onPlayerExpr := fun p acc => acc || match p with | .target _ => true | _ => false
  onObjectExpr := fun o acc => acc || match o with | .target _ | .allTargets => true | _ => false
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
