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
  | .fromStep v | .anyFromStep v => f.onVar v acc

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
    | .this | .target _ | .attachedHost | .triggerSubject | .chosenObject | .candidate => acc

def foldCastContextPred {α : Type} (f : ExprFold α) (acc : α) (cp : CastContextPred) : α :=
  let acc := f.foldObjectRef acc cp.objRef
  if f.shortCircuit acc then acc
  else
    match cp with
    | .manaSpentMatches mp _ => f.onManaSpentPred mp acc
    | .wasKicked _ | .wasKickedWith _ _ | .giftPromised _ | .impendingPaid _ | .teamworkPaid _
    | .sneakPaid _ _ | .beamMeUpPaid _ | .evokePaid _ | .escapePaid _ | .wasForetold _
    | .mayhemPaid _ | .webSlingingPaid _ | .warpPaid _ | .blitzPaid _ | .dashPaid _
    | .harmonizePaid _ | .freerunningPaid _ | .surgePaid _ | .prowlPaid _ | .emergePaid _ | .jumpStartPaid _ | .offspringPaid _ | .controlledSubtypeWhenCast _ _ | .cleaveBracketRemoved _ _ | .selfAltCostPaid _ | .flashbackPaid _ | .madnessPaid _ | .wasBargained _
    | .castFrom _ _ _ | .castDuringYourMainPhase _
    | .hasXInManaCost _ | .additionalCostPaid _ | .beheld _ _ | .castByYouFromOtherThanHand _ => acc

def foldPlayerPredLeaf {α : Type} (_f : ExprFold α) (acc : α) (_p : PlayerPred) : α :=
  acc

def foldPlayerExprLeaf {α : Type} (f : ExprFold α) (acc : α) : PlayerExpr → α
  | .stepPlayers v | .stepSecondaryPlayers v => f.onVar v acc
  | _ => acc

def foldObjectHistoryPredLeaf {α : Type} (_f : ExprFold α) (acc : α) (_h : ObjectHistoryPred) : α :=
  acc

def foldObjectPredLeaf {α : Type} (f : ExprFold α) (acc : α) : ObjectPred → α
  | .hasSubtype sr => f.foldSubtypeRef acc sr
  | .hasCardTypeFromStep v | .matchesChosenLandOrNonland v => f.onVar v acc
  | .hasColor cr => f.foldColorRef acc cr
  | .statParity _ pr => f.foldParityRef acc pr
  | .counterParity _ pr => f.foldParityRef acc pr
  | .sameAs r | .otherThan r | .pairedWith r | .adjacentTo r | .hostedAt r => f.foldObjectRef acc r
  | _ => acc

def foldObjectExprLeaf {α : Type} (f : ExprFold α) (acc : α) : ObjectExpr → α
  | .stepObjects v => f.onVar v acc
  | _ => acc

def foldValueExprLeaf {α : Type} (f : ExprFold α) (acc : α) : ValueExpr → α
  | .stepMetric _ v => f.onVar v acc
  | .manaSymbols _ _ (some v) => f.onVar v acc
  | _ => acc

def valueExprSingleObj? : ValueExpr → Option ObjectExpr
  | .objectStat _ o | .objectBaseStat _ o | .counterCount _ o | .aggregate _ _ o
  | .basicLandTypeCount o | .cardTypeCount o | .permanentTypeCount o | .subtypeCount _ o | .noncreatureSubtypeCount o | .colorCountAmong o
  | .manaSymbols _ o _ | .castCount _ o | .spellChosenX o
  | .maxSameNameCount o | .maxSharingCreatureType o | .counterKindCount o
  | .targetCountOf o | .distinctManaValueCount o | .excessDamageDealtThisTurn o | .damageDealtToThisTurn o
  | .distinctExactTwoColorPairs o | .chosenColorsMatchingCount o => some o
  | _ => none

theorem valueExprSingleObj?_sizeOf_lt {ve : ValueExpr} {o : ObjectExpr}
    (h : valueExprSingleObj? ve = some o) : sizeOf o < sizeOf ve := by
  cases ve <;> simp only [valueExprSingleObj?, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h; simp +arith

mutual

def foldPlayerFilter {α : Type} (f : ExprFold α) (acc : α) (pf : PlayerFilter) : α :=
  match pf with
  | ⟨_, pred⟩ => foldPlayerPred f acc pred
termination_by sizeOf pf

def foldPlayerPred {α : Type} (f : ExprFold α) (acc : α) (p : PlayerPred) : α :=
  match p with
  | .all ps | .anyOf ps => f.foldArrayAttach ps acc (fun a p' _ => foldPlayerPred f a p')
  | .not inner => foldPlayerPred f acc inner
  | .metric _ _ rhs => foldValueExpr f acc rhs
  | .controls flt minC =>
    let acc := foldObjectFilter f acc flt
    if f.shortCircuit acc then acc else foldValueExpr f acc minC
  | .controlsMoreThan who pred =>
    let acc := foldPlayerExpr f acc who
    if f.shortCircuit acc then acc else foldObjectPred f acc pred
  | .controlsMost pred => foldObjectPred f acc pred
  | .matchesExpr who | .isOpponentOf who => foldPlayerExpr f acc who
  | .wasDealtDamageThisTurn _ sp? _ =>
    match sp? with
    | none => acc
    | some sp => if f.shortCircuit acc then acc else foldObjectPred f acc sp
  | .wasDealtCombatDamageThisGameBy sp =>
    if f.shortCircuit acc then acc else foldObjectPred f acc sp
  | other => f.foldPlayerPredLeaf acc other
termination_by sizeOf p

def foldPlayerExpr {α : Type} (f : ExprFold α) (acc : α) (pe : PlayerExpr) : α :=
  let acc := f.onPlayerExpr pe acc
  if f.shortCircuit acc then acc
  else
    match pe with
    | .controllerOf obj | .ownerOf obj => foldObjectExpr f acc obj
    | .playerToRight who | .playerToLeft who => foldPlayerExpr f acc who
    | .matching _ pred => foldPlayerPred f acc pred
    | .chosenBy ch _ flt =>
      let acc := foldPlayerExpr f acc ch
      if f.shortCircuit acc then acc else foldPlayerFilter f acc flt
    | .randomPlayer flt => foldPlayerFilter f acc flt
    | other => f.foldPlayerExprLeaf acc other
termination_by sizeOf pe

def foldCombatRolePred {α : Type} (f : ExprFold α) (acc : α) (r : CombatRolePred) : α :=
  match r with
  | .attackingPlayer who | .attackingPlayerOrPlaneswalker who => foldPlayerExpr f acc who
  | .blockingObject atk => foldObjectExpr f acc atk
  | .blockedByObject blk => foldObjectExpr f acc blk
  | _ => acc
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
  | .any | .ownerOfSource => acc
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
  | .dealtDamageThisTurn _ rec? _ =>
    match rec? with
    | none => acc
    | some r => if f.shortCircuit acc then acc else foldRecipientFilter f acc r
  | .receivedCounterThisTurn _ byPlayer? =>
    match byPlayer? with
    | none => acc
    | some p => if f.shortCircuit acc then acc else foldPlayerFilter f acc p
  | .crewedThisTurn v | .saddledThisTurn v | .wasCrewedByThisTurn v => foldObjectExpr f acc v
  | .wasCrewedByMatchingThisTurn pred
  | .wasDealtDamageByMatchingThisTurn pred
  | .blockedOrBlockedByMatchingThisTurn pred => foldObjectPred f acc pred
  | other => f.foldObjectHistoryPredLeaf acc other
termination_by sizeOf h

def foldObjectPred {α : Type} (f : ExprFold α) (acc : α) (op : ObjectPred) : α :=
  if f.skipObjectPred op then acc
  else
    let acc := f.onObjectPred op acc
    if f.shortCircuit acc then acc
    else
      match op with
      | .all ps | .any ps => f.foldArrayAttach ps acc (fun a p _ => foldObjectPred f a p)
      | .not p | .unlessBracketRemoved _ p => foldObjectPred f acc p
      | .stat _ _ rhs _ | .counterCount _ _ rhs => foldValueExpr f acc rhs
      | .combatRole r => foldCombatRolePred f acc r
      | .controlledBy pf | .ownedBy pf | .protectedBy pf | .attachedToPlayer pf => foldPlayerFilter f acc pf
      | .attachedTo host _ | .shares _ host _ => foldObjectExpr f acc host
      | .hasAttachment flt => foldObjectFilter f acc flt
      | .targets tgt => foldObjectOrPlayerExpr f acc tgt
      | .history h => foldObjectHistoryPred f acc h
      | other => f.foldObjectPredLeaf acc other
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
    | .spellsCastThisTurn who _ | .sacrificedThisTurn who => foldPlayerFilter f acc who
    | .targetsOf o | .sourceOf o | .linkedExile o | .linkedObjects o | .craftedWith o | .extremum _ _ o =>
      foldObjectExpr f acc o
    | .inZones zs pred =>
      let acc := foldZoneSetSpec f acc zs
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .topOfLibrary owner cnt | .bottomOfLibrary owner cnt =>
      let acc := foldPlayerExpr f acc owner
      if f.shortCircuit acc then acc else foldValueExpr f acc cnt
    | .filter objs pred =>
      let acc := foldObjectExpr f acc objs
      if f.shortCircuit acc then acc else foldObjectPred f acc pred
    | .union es => f.foldArrayAttach es acc (fun a e _ => foldObjectExpr f a e)
    | .diff a b =>
      let acc := foldObjectExpr f acc a
      if f.shortCircuit acc then acc else foldObjectExpr f acc b
    | other => f.foldObjectExprLeaf acc other
termination_by sizeOf oe

def foldValueExpr {α : Type} (f : ExprFold α) (acc : α) (ve : ValueExpr) : α :=
  let acc := f.onValueExpr ve acc
  if f.shortCircuit acc then acc
  else
    match h : valueExprSingleObj? ve with
    | some o =>
      have : sizeOf o < sizeOf ve := valueExprSingleObj?_sizeOf_lt h
      foldObjectExpr f acc o
    | none =>
      match ve with
      | .playerMetric _ who => foldPlayerExpr f acc who
      | .manaSpent o _ _ fs? _ oc? =>
        let acc := foldObjectExpr f acc o
        let acc := if f.shortCircuit acc then acc else f.foldOption f.foldSubtypeRef acc fs?
        if f.shortCircuit acc then acc else f.foldOption f.foldColorRef acc oc?
      | .maxPlayerMetric _ pf => foldPlayerFilter f acc pf
      | .maxControlled pf pred =>
        let acc := foldPlayerFilter f acc pf
        if f.shortCircuit acc then acc else foldObjectPred f acc pred
      | .ifCastPred p tv ev =>
        let acc := foldCastContextPred f acc p
        if f.shortCircuit acc then acc
        else
          let acc := foldValueExpr f acc tv
          if f.shortCircuit acc then acc else foldValueExpr f acc ev
      | .countSacrificedThisTurn who pred _ =>
        let acc := foldPlayerExpr f acc who
        if f.shortCircuit acc then acc else foldObjectPred f acc pred
      | .countTurnEvents _ pf pred =>
        let acc := foldPlayerFilter f acc pf
        if f.shortCircuit acc then acc else foldObjectPred f acc pred
      | .unlockedDoorCount pf | .distinctUnlockedDoorNames pf =>
        foldPlayerFilter f acc pf
      | .damageDealtToByPlayerThisTurn recObj byP =>
        let acc := foldObjectExpr f acc recObj
        if f.shortCircuit acc then acc else foldPlayerExpr f acc byP
      | .damageDealtBySourcesThisTurn pf sp _ _ =>
        let acc := foldPlayerFilter f acc pf
        if f.shortCircuit acc then acc else foldObjectPred f acc sp
      | .sumPowerDiedThisTurn pred => foldObjectPred f acc pred
      | .countersPutThisTurn pf _ pred =>
        let acc := foldPlayerFilter f acc pf
        if f.shortCircuit acc then acc else foldObjectPred f acc pred
      | .cycledNamedCountThisGame who _ => foldPlayerExpr f acc who
      | .binary _ a b =>
        let acc := foldValueExpr f acc a
        if f.shortCircuit acc then acc else foldValueExpr f acc b
      | other => f.foldValueExprLeaf acc other
termination_by sizeOf ve

end

def foldLibraryPosSpec {α : Type} (f : ExprFold α) (acc : α) : LibraryPosSpec → α
  | .top | .bottom | .bottomRandom | .shuffledIn => acc
  | .fromTop v => f.foldValueExpr acc v

def foldEventPattern {α : Type} (f : ExprFold α) (acc : α) : EventPattern → α
  | .permanentEntered p _ | .permanentDied p _ | .permanentLeftBattlefield p
  | .sacrificedPermanent p
  | .permanentReturnedToHand p _ | .attackedWith p _ _ | .castSpell p _ _ _ | .castOrCopySpell p
  | .playedLand p _
  | .discardedCard p | .exerted p | .cardExiled p | .cardLeftGraveyard p _ | .putCounter p _
  | .turnedFaceUp p | .permanentDealtDamage p | .permanentEnteredOrLeft p => f.foldObjectPred acc p
  | .dealtDamage _ _ _ sp? _ => f.foldOption f.foldObjectPred acc sp?
  | .drewCard _ | .milledCard _ | .gainedLife _ | .lostLife _
  | .activatedLoyalty | .activatedExhaust | .beheld _ | .proliferated | .facedDilemma _ | .bent _
  | .descended _ | .committedCrime | .searchedLibrary | .playedCardFromZone _ => acc

def foldEventHistoryPred {α : Type} (f : ExprFold α) (acc : α) (hp : EventHistoryPred) : α :=
  let acc := f.onEventHistoryPred hp acc
  if f.shortCircuit acc then acc
  else
    match hp with
    | .scriedThisTurn who | .surveilledThisTurn who
    | .wasMonarchAtTurnStart who | .planeswalkedToThisThisTurn who
    | .dealtCombatDamageSinceLastTurn who
    | .counterRemovedFromControlledThisTurn who _ => f.foldPlayerFilter acc who
    | .eventOccurredThisTurn who pat | .eventOccurredLastTurn who pat =>
      let acc := f.foldPlayerFilter acc who
      if f.shortCircuit acc then acc else f.foldEventPattern acc pat
    | .nthResolutionThisTurn _ | .optionalOnceUnusedThisTurn | .playerAttackedYouLastTurn
    | .thisAbilityAddedManaThisTurn | .noSpellsCastLastTurn
    | .anyPlayerCastMinSpellsLastTurn _ | .thisAbilityActivatedAtLeastThisTurn _ => acc

def foldConditionLeaf {α : Type} (f : ExprFold α) (acc : α) : Condition → α
  | .cmp _ a b =>
    let acc := f.foldValueExpr acc a
    if f.shortCircuit acc then acc else f.foldValueExpr acc b
  | .exists o | .allShare o _ | .sameColorSet o | .sameCardTypeSet o | .matchesUncrossedDigit o => f.foldObjectExpr acc o
  | .forAll o p =>
    let acc := f.foldObjectExpr acc o
    if f.shortCircuit acc then acc else f.foldObjectPred acc p
  | .playerPred w p =>
    let acc := f.foldPlayerExpr acc w
    if f.shortCircuit acc then acc else f.foldPlayerPred acc p
  | .castPred cp => f.foldCastContextPred acc cp
  | .turnHistory hp => f.foldEventHistoryPred acc hp
  | .isPrime v => f.foldValueExpr acc v
  | .sharesColorWithTriggerMana o => f.foldObjectExpr acc o
  | .stepSucceeded v => f.onVar v acc
  | _ => acc

def foldCondition {α : Type} (f : ExprFold α) (acc : α) (c : Condition) : α :=
  let acc := f.onCondition c acc
  if f.shortCircuit acc then acc
  else
    match c with
    | .all cs | .any cs => f.foldArrayAttach cs acc (fun a c' _ => foldCondition f a c')
    | .not inner => foldCondition f acc inner
    | other => f.foldConditionLeaf acc other
termination_by sizeOf c

def foldDurationExpr {α : Type} (f : ExprFold α) (acc : α) : DurationExpr → α
  | .untilEndOfTurn | .untilEndOfCombat | .untilEndOfStepOrPhase _
  | .untilStepOrPhase _ | .untilYourNextStep _ | .untilControllersNextUntap
  | .untilControllerPaysToEnd _ | .duringNextCombat | .untilPlaneswalkAwayFromPlane
  | .indefinite | .perpetual => acc
  | .untilNextTurnOf w | .duringNextTurnOf w | .untilEndOfNextTurnOf w | .untilEndOfStepOnNextTurnOf w _ | .untilNextStepOf w _
  | .whilePlayerHasCounter w _ | .whilePlayerIsMonarch w =>
    f.foldPlayerExpr acc w
  | .whileControlledBy o w =>
    let acc := f.foldObjectExpr acc o
    if f.shortCircuit acc then acc else f.foldPlayerExpr acc w
  | .untilLeavesBattlefield o | .whileHasCounter o _ | .whileInZone o _ | .whileTapped o | .whileFaceUp o
  | .untilAnotherExiledWith o =>
    f.foldObjectExpr acc o
  | .whileAttached att host =>
    let acc := f.foldObjectExpr acc att
    if f.shortCircuit acc then acc else f.foldObjectExpr acc host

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
    | .anyFromStep v => .anyFromStep (tr.onVar v)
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
    | .chosenObject => .chosenObject
    | .candidate => .candidate
    | .stepVar v => .stepVar (tr.onVar v)
  tr.onObjectRef r'

def mapCastContextPred (tr : ExprTransform) (cp : CastContextPred) : CastContextPred :=
  cp.mapObjRef tr.mapObjectRef

def mapPlayerExprLeaf (tr : ExprTransform) : PlayerExpr → PlayerExpr
  | .stepPlayers v => .stepPlayers (tr.onVar v)
  | .stepSecondaryPlayers v => .stepSecondaryPlayers (tr.onVar v)
  | other => other

def mapObjectPredLeaf (tr : ExprTransform) : ObjectPred → ObjectPred
  | .hasSubtype sr => .hasSubtype (tr.mapSubtypeRef sr)
  | .hasCardTypeFromStep v => .hasCardTypeFromStep (tr.onVar v)
  | .matchesChosenLandOrNonland v => .matchesChosenLandOrNonland (tr.onVar v)
  | .hasColor cr => .hasColor (tr.mapColorRef cr)
  | .statParity k pr => .statParity k (tr.mapParityRef pr)
  | .counterParity k pr => .counterParity k (tr.mapParityRef pr)
  | .sameAs r => .sameAs (tr.mapObjectRef r)
  | .otherThan r => .otherThan (tr.mapObjectRef r)
  | .pairedWith r => .pairedWith (tr.mapObjectRef r)
  | .adjacentTo r => .adjacentTo (tr.mapObjectRef r)
  | .hostedAt r => .hostedAt (tr.mapObjectRef r)
  | other => other

def mapObjectExprLeaf (tr : ExprTransform) : ObjectExpr → ObjectExpr
  | .stepObjects v => .stepObjects (tr.onVar v)
  | other => other

def mapValueExprLeaf (tr : ExprTransform) : ValueExpr → ValueExpr
  | .stepMetric m v => .stepMetric m (tr.onVar v)
  | other => other

def rebuildValueExprSingleObj (ve : ValueExpr) (o' : ObjectExpr) : ValueExpr :=
  match ve with
  | .objectStat k _ => .objectStat k o'
  | .objectBaseStat k _ => .objectBaseStat k o'
  | .counterCount k? _ => .counterCount k? o'
  | .aggregate op m _ => .aggregate op m o'
  | .basicLandTypeCount _ => .basicLandTypeCount o'
  | .cardTypeCount _ => .cardTypeCount o'
  | .permanentTypeCount _ => .permanentTypeCount o'
  | .subtypeCount cat _ => .subtypeCount cat o'
  | .noncreatureSubtypeCount _ => .noncreatureSubtypeCount o'
  | .colorCountAmong _ => .colorCountAmong o'
  | .manaSymbols col? _ stepCol? => .manaSymbols col? o' stepCol?
  | .castCount k _ => .castCount k o'
  | .spellChosenX _ => .spellChosenX o'
  | .maxSameNameCount _ => .maxSameNameCount o'
  | .maxSharingCreatureType _ => .maxSharingCreatureType o'
  | .counterKindCount _ => .counterKindCount o'
  | .targetCountOf _ => .targetCountOf o'
  | .distinctManaValueCount _ => .distinctManaValueCount o'
  | .excessDamageDealtThisTurn _ => .excessDamageDealtThisTurn o'
  | .damageDealtToThisTurn _ => .damageDealtToThisTurn o'
  | .distinctExactTwoColorPairs _ => .distinctExactTwoColorPairs o'
  | .chosenColorsMatchingCount _ => .chosenColorsMatchingCount o'
  | other => other

theorem rebuildValueExprSingleObj_id {ve : ValueExpr} {o : ObjectExpr}
    (h : ExprFold.valueExprSingleObj? ve = some o) :
    rebuildValueExprSingleObj ve o = ve := by
  cases ve <;> simp only [ExprFold.valueExprSingleObj?, Option.some.injEq, reduceCtorEq] at h
  all_goals subst h; rfl

mutual

def mapPlayerFilter (tr : ExprTransform) (pf : PlayerFilter) : PlayerFilter :=
  match pf with
  | ⟨rel, pred⟩ => tr.onPlayerFilter ⟨rel, mapPlayerPred tr pred⟩
termination_by sizeOf pf

def mapPlayerPred (tr : ExprTransform) (p : PlayerPred) : PlayerPred :=
  let p' :=
    match p with
    | .all ps => .all (ps.attach.map fun ⟨p', _⟩ => mapPlayerPred tr p')
    | .anyOf ps => .anyOf (ps.attach.map fun ⟨p', _⟩ => mapPlayerPred tr p')
    | .not inner => .not (mapPlayerPred tr inner)
    | .metric m op rhs => .metric m op (mapValueExpr tr rhs)
    | .controls flt minC => .controls (mapObjectFilter tr flt) (mapValueExpr tr minC)
    | .controlsMoreThan who pred => .controlsMoreThan (mapPlayerExpr tr who) (mapObjectPred tr pred)
    | .controlsMost pred => .controlsMost (mapObjectPred tr pred)
    | .matchesExpr who => .matchesExpr (mapPlayerExpr tr who)
    | .isOpponentOf who => .isOpponentOf (mapPlayerExpr tr who)
    | .wasDealtDamageThisTurn co sp? minD =>
      let sp'? := match sp? with | none => none | some sp => some (mapObjectPred tr sp)
      .wasDealtDamageThisTurn co sp'? minD
    | .wasDealtCombatDamageThisGameBy sp =>
      .wasDealtCombatDamageThisGameBy (mapObjectPred tr sp)
    | other => other
  tr.onPlayerPred p'
termination_by sizeOf p

def mapPlayerExpr (tr : ExprTransform) (pe : PlayerExpr) : PlayerExpr :=
  let pe' :=
    match pe with
    | .controllerOf obj => .controllerOf (mapObjectExpr tr obj)
    | .ownerOf obj => .ownerOf (mapObjectExpr tr obj)
    | .playerToRight who => .playerToRight (mapPlayerExpr tr who)
    | .playerToLeft who => .playerToLeft (mapPlayerExpr tr who)
    | .matching rel pred => .matching rel (mapPlayerPred tr pred)
    | .chosenBy ch cnt flt => .chosenBy (mapPlayerExpr tr ch) cnt (mapPlayerFilter tr flt)
    | .randomPlayer flt => .randomPlayer (mapPlayerFilter tr flt)
    | other => tr.mapPlayerExprLeaf other
  tr.onPlayerExpr pe'
termination_by sizeOf pe

def mapCombatRolePred (tr : ExprTransform) (r : CombatRolePred) : CombatRolePred :=
  match r with
  | .attackingPlayer who => .attackingPlayer (mapPlayerExpr tr who)
  | .attackingPlayerOrPlaneswalker who => .attackingPlayerOrPlaneswalker (mapPlayerExpr tr who)
  | .blockingObject atk => .blockingObject (mapObjectExpr tr atk)
  | .blockedByObject blk => .blockedByObject (mapObjectExpr tr blk)
  | other => other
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
  | .ownerOfSource => .ownerOfSource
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
  | .dealtDamageThisTurn co rec? tto =>
    let rec'? := match rec? with | none => none | some r => some (mapRecipientFilter tr r)
    .dealtDamageThisTurn co rec'? tto
  | .receivedCounterThisTurn k? bp? =>
    let bp'? := match bp? with | none => none | some p => some (mapPlayerFilter tr p)
    .receivedCounterThisTurn k? bp'?
  | .crewedThisTurn v => .crewedThisTurn (mapObjectExpr tr v)
  | .saddledThisTurn v => .saddledThisTurn (mapObjectExpr tr v)
  | .wasCrewedByThisTurn v => .wasCrewedByThisTurn (mapObjectExpr tr v)
  | .wasCrewedByMatchingThisTurn pred => .wasCrewedByMatchingThisTurn (mapObjectPred tr pred)
  | .wasDealtDamageByMatchingThisTurn pred => .wasDealtDamageByMatchingThisTurn (mapObjectPred tr pred)
  | .blockedOrBlockedByMatchingThisTurn pred => .blockedOrBlockedByMatchingThisTurn (mapObjectPred tr pred)
  | other => other
termination_by sizeOf h

def mapObjectPred (tr : ExprTransform) (op : ObjectPred) : ObjectPred :=
  let op' :=
    match op with
    | .all ps => .all (ps.attach.map fun ⟨p, _⟩ => mapObjectPred tr p)
    | .any ps => .any (ps.attach.map fun ⟨p, _⟩ => mapObjectPred tr p)
    | .not p => .not (mapObjectPred tr p)
    | .unlessBracketRemoved idx p => .unlessBracketRemoved idx (mapObjectPred tr p)
    | .stat k cmp rhs baseOnly => .stat k cmp (mapValueExpr tr rhs) baseOnly
    | .combatRole r => .combatRole (mapCombatRolePred tr r)
    | .counterCount k? cmp rhs => .counterCount k? cmp (mapValueExpr tr rhs)
    | .controlledBy pf => .controlledBy (mapPlayerFilter tr pf)
    | .ownedBy pf => .ownedBy (mapPlayerFilter tr pf)
    | .protectedBy pf => .protectedBy (mapPlayerFilter tr pf)
    | .attachedTo host wasLki => .attachedTo (mapObjectExpr tr host) wasLki
    | .attachedToPlayer pf => .attachedToPlayer (mapPlayerFilter tr pf)
    | .hasAttachment flt => .hasAttachment (mapObjectFilter tr flt)
    | .targets tgt => .targets (mapObjectOrPlayerExpr tr tgt)
    | .shares ch o wa => .shares ch (mapObjectExpr tr o) wa
    | .history h => .history (mapObjectHistoryPred tr h)
    | other => tr.mapObjectPredLeaf other
  tr.onObjectPred op'
termination_by sizeOf op

def mapObjectFilter (tr : ExprTransform) (flt : ObjectFilter) : ObjectFilter :=
  match flt with
  | ⟨zones, pred⟩ => ⟨mapZoneSetSpec tr zones, mapObjectPred tr pred⟩
termination_by sizeOf flt

def mapObjectExpr (tr : ExprTransform) (oe : ObjectExpr) : ObjectExpr :=
  let oe' :=
    match oe with
    | .targetsOf stackObj => .targetsOf (mapObjectExpr tr stackObj)
    | .sourceOf objs => .sourceOf (mapObjectExpr tr objs)
    | .linkedExile src => .linkedExile (mapObjectExpr tr src)
    | .linkedObjects src => .linkedObjects (mapObjectExpr tr src)
    | .craftedWith src => .craftedWith (mapObjectExpr tr src)
    | .spellsCastThisTurn who bts => .spellsCastThisTurn (mapPlayerFilter tr who) bts
    | .sacrificedThisTurn who => .sacrificedThisTurn (mapPlayerFilter tr who)
    | .inZones zs pred => .inZones (mapZoneSetSpec tr zs) (mapObjectPred tr pred)
    | .topOfLibrary owner cnt => .topOfLibrary (mapPlayerExpr tr owner) (mapValueExpr tr cnt)
    | .bottomOfLibrary owner cnt => .bottomOfLibrary (mapPlayerExpr tr owner) (mapValueExpr tr cnt)
    | .extremum dir m among => .extremum dir m (mapObjectExpr tr among)
    | .filter objs pred => .filter (mapObjectExpr tr objs) (mapObjectPred tr pred)
    | .union es => .union (es.attach.map fun ⟨e, _⟩ => mapObjectExpr tr e)
    | .diff a b => .diff (mapObjectExpr tr a) (mapObjectExpr tr b)
    | other => tr.mapObjectExprLeaf other
  tr.onObjectExpr oe'
termination_by sizeOf oe

def mapValueExpr (tr : ExprTransform) (ve : ValueExpr) : ValueExpr :=
  let ve' :=
    match h : ExprFold.valueExprSingleObj? ve with
    | some o =>
      have : sizeOf o < sizeOf ve := ExprFold.valueExprSingleObj?_sizeOf_lt h
      rebuildValueExprSingleObj ve (mapObjectExpr tr o)
    | none =>
      match ve with
      | .playerMetric m who => .playerMetric m (mapPlayerExpr tr who)
      | .manaSpent o dc fa fs? fc oc? =>
        .manaSpent (mapObjectExpr tr o) dc fa (fs?.map tr.mapSubtypeRef) fc (oc?.map tr.mapColorRef)
      | .maxPlayerMetric m pf => .maxPlayerMetric m (mapPlayerFilter tr pf)
      | .maxControlled pf pred => .maxControlled (mapPlayerFilter tr pf) (mapObjectPred tr pred)
      | .ifCastPred p tv ev => .ifCastPred (mapCastContextPred tr p) (mapValueExpr tr tv) (mapValueExpr tr ev)
      | .countSacrificedThisTurn who pred excl =>
        .countSacrificedThisTurn (mapPlayerExpr tr who) (mapObjectPred tr pred) excl
      | .countTurnEvents k pf pred =>
        .countTurnEvents k (mapPlayerFilter tr pf) (mapObjectPred tr pred)
      | .unlockedDoorCount pf => .unlockedDoorCount (mapPlayerFilter tr pf)
      | .distinctUnlockedDoorNames pf => .distinctUnlockedDoorNames (mapPlayerFilter tr pf)
      | .damageDealtToByPlayerThisTurn recObj byP =>
        .damageDealtToByPlayerThisTurn (mapObjectExpr tr recObj) (mapPlayerExpr tr byP)
      | .damageDealtBySourcesThisTurn pf sp co nco =>
        .damageDealtBySourcesThisTurn (mapPlayerFilter tr pf) (mapObjectPred tr sp) co nco
      | .sumPowerDiedThisTurn pred => .sumPowerDiedThisTurn (mapObjectPred tr pred)
      | .countersPutThisTurn pf k? pred =>
        .countersPutThisTurn (mapPlayerFilter tr pf) k? (mapObjectPred tr pred)
      | .cycledNamedCountThisGame who nm => .cycledNamedCountThisGame (mapPlayerExpr tr who) nm
      | .binary op a b => .binary op (mapValueExpr tr a) (mapValueExpr tr b)
      | other => tr.mapValueExprLeaf other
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
  | .permanentReturnedToHand p imh => .permanentReturnedToHand (tr.mapObjectPred p) imh
  | .attackedWith p n tco => .attackedWith (tr.mapObjectPred p) n tco
  | .castSpell p nfz wo fz => .castSpell (tr.mapObjectPred p) nfz wo fz
  | .castOrCopySpell p => .castOrCopySpell (tr.mapObjectPred p)
  | .playedLand p nfz => .playedLand (tr.mapObjectPred p) nfz
  | .drewCard n => .drewCard n
  | .discardedCard p => .discardedCard (tr.mapObjectPred p)
  | .milledCard n => .milledCard n
  | .gainedLife n => .gainedLife n
  | .lostLife n => .lostLife n
  | .dealtDamage co nco minA sp? tpo => .dealtDamage co nco minA (sp?.map tr.mapObjectPred) tpo
  | .activatedLoyalty => .activatedLoyalty
  | .activatedExhaust => .activatedExhaust
  | .beheld sub => .beheld sub
  | .proliferated => .proliferated
  | .facedDilemma n => .facedDilemma n
  | .exerted p => .exerted (tr.mapObjectPred p)
  | .cardExiled p => .cardExiled (tr.mapObjectPred p)
  | .cardLeftGraveyard p n => .cardLeftGraveyard (tr.mapObjectPred p) n
  | .putCounter p k? => .putCounter (tr.mapObjectPred p) k?
  | .bent k => .bent k
  | .turnedFaceUp p => .turnedFaceUp (tr.mapObjectPred p)
  | .descended n => .descended n
  | .committedCrime => .committedCrime
  | .searchedLibrary => .searchedLibrary
  | .permanentDealtDamage p => .permanentDealtDamage (tr.mapObjectPred p)
  | .permanentEnteredOrLeft p => .permanentEnteredOrLeft (tr.mapObjectPred p)
  | .playedCardFromZone z => .playedCardFromZone z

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
  | .thisAbilityAddedManaThisTurn => .thisAbilityAddedManaThisTurn
  | .noSpellsCastLastTurn => .noSpellsCastLastTurn
  | .anyPlayerCastMinSpellsLastTurn n => .anyPlayerCastMinSpellsLastTurn n
  | .thisAbilityActivatedAtLeastThisTurn n => .thisAbilityActivatedAtLeastThisTurn n
  | .wasMonarchAtTurnStart who => .wasMonarchAtTurnStart (tr.mapPlayerFilter who)
  | .planeswalkedToThisThisTurn who => .planeswalkedToThisThisTurn (tr.mapPlayerFilter who)
  | .dealtCombatDamageSinceLastTurn who => .dealtCombatDamageSinceLastTurn (tr.mapPlayerFilter who)
  | .counterRemovedFromControlledThisTurn who k => .counterRemovedFromControlledThisTurn (tr.mapPlayerFilter who) k

def mapConditionLeaf (tr : ExprTransform) : Condition → Condition
  | .cmp op a b => .cmp op (tr.mapValueExpr a) (tr.mapValueExpr b)
  | .exists o => .exists (tr.mapObjectExpr o)
  | .forAll o p => .forAll (tr.mapObjectExpr o) (tr.mapObjectPred p)
  | .allShare o ch => .allShare (tr.mapObjectExpr o) ch
  | .sameColorSet o => .sameColorSet (tr.mapObjectExpr o)
  | .sameCardTypeSet o => .sameCardTypeSet (tr.mapObjectExpr o)
  | .matchesUncrossedDigit o => .matchesUncrossedDigit (tr.mapObjectExpr o)
  | .playerPred w p => .playerPred (tr.mapPlayerExpr w) (tr.mapPlayerPred p)
  | .castPred cp => .castPred (tr.mapCastContextPred cp)
  | .turnHistory hp => .turnHistory (tr.mapEventHistoryPred hp)
  | .isPrime v => .isPrime (tr.mapValueExpr v)
  | .sharesColorWithTriggerMana o => .sharesColorWithTriggerMana (tr.mapObjectExpr o)
  | .stepSucceeded v => .stepSucceeded (tr.onVar v)
  | other => other

def mapCondition (tr : ExprTransform) (c : Condition) : Condition :=
  let c' :=
    match c with
    | .all cs => .all (cs.attach.map fun ⟨c', _⟩ => mapCondition tr c')
    | .any cs => .any (cs.attach.map fun ⟨c', _⟩ => mapCondition tr c')
    | .not inner => .not (mapCondition tr inner)
    | other => tr.mapConditionLeaf other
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
  | .duringNextTurnOf w => .duringNextTurnOf (tr.mapPlayerExpr w)
  | .untilEndOfNextTurnOf w => .untilEndOfNextTurnOf (tr.mapPlayerExpr w)
  | .untilEndOfStepOnNextTurnOf w s => .untilEndOfStepOnNextTurnOf (tr.mapPlayerExpr w) s
  | .untilNextStepOf w s => .untilNextStepOf (tr.mapPlayerExpr w) s
  | .whileControlledBy o w => .whileControlledBy (tr.mapObjectExpr o) (tr.mapPlayerExpr w)
  | .untilLeavesBattlefield o => .untilLeavesBattlefield (tr.mapObjectExpr o)
  | .whileHasCounter o k => .whileHasCounter (tr.mapObjectExpr o) k
  | .whilePlayerHasCounter w k => .whilePlayerHasCounter (tr.mapPlayerExpr w) k
  | .whileInZone o z => .whileInZone (tr.mapObjectExpr o) z
  | .whileTapped o => .whileTapped (tr.mapObjectExpr o)
  | .whileFaceUp o => .whileFaceUp (tr.mapObjectExpr o)
  | .untilAnotherExiledWith o => .untilAnotherExiledWith (tr.mapObjectExpr o)
  | .whilePlayerIsMonarch w => .whilePlayerIsMonarch (tr.mapPlayerExpr w)
  | .whileAttached att host => .whileAttached (tr.mapObjectExpr att) (tr.mapObjectExpr host)
  | .untilControllerPaysToEnd cost => .untilControllerPaysToEnd cost
  | .duringNextCombat => .duringNextCombat
  | .untilPlaneswalkAwayFromPlane => .untilPlaneswalkAwayFromPlane
  | .indefinite => .indefinite
  | .perpetual => .perpetual

end ExprTransform

private def mentionsTargetFold : ExprFold Bool := {
  shortCircuit := id
  onObjectRef := fun r acc => acc || match r with | .target _ => true | _ => false
  onPlayerExpr := fun p acc => acc || match p with | .target _ | .allTargets | .targetOrController _ => true | _ => false
  onObjectExpr := fun o acc => acc || match o with | .target _ | .allTargets => true | _ => false
  onValueExpr := fun v acc => acc || match v with | .targetCount => true | _ => false
}

/-- Whether `v` references a chosen target (`ObjectExpr.target` / `PlayerExpr.target`),
so cost computation must evaluate it after CR 601.2c target selection. -/
def ValueExpr.mentionsTarget (v : ValueExpr) : Bool :=
  mentionsTargetFold.foldValueExpr false v

/-- `ValueExpr.playerMetric m .you` never references a target (e.g., CR 702.125a Undaunted). -/
theorem ValueExpr.mentionsTarget_playerMetric_you (m : PlayerMetric) :
    (ValueExpr.playerMetric m .you).mentionsTarget = false := by
  unfold ValueExpr.mentionsTarget
  rw [ExprFold.foldValueExpr]
  simp only [mentionsTargetFold, ExprFold.valueExprSingleObj?, Bool.false_or, id_eq,
    Bool.false_eq_true, ↓reduceIte]
  rw [ExprFold.foldPlayerExpr]
  · simp [ExprFold.foldPlayerExprLeaf]
  all_goals intro; simp

/-- Whether `c` references a chosen target (`ObjectExpr.target` / `PlayerExpr.target`),
so cost computation must evaluate it after CR 601.2c target selection. -/
def Condition.mentionsTarget (c : Condition) : Bool :=
  mentionsTargetFold.foldCondition false c

/-- Whether `flt` references a chosen target (`ObjectExpr.target` / `PlayerExpr.target`),
so cost computation must evaluate it after CR 601.2c target selection. -/
def ObjectFilter.mentionsTarget (flt : ObjectFilter) : Bool :=
  mentionsTargetFold.foldObjectFilter false flt

/-- CR 702.41a: `ValueExpr.aggregate op metric (.inZones flt.zones flt.pred)` mentions a target
if and only if `flt` itself mentions a target. -/
theorem ValueExpr.mentionsTarget_aggregate_inZones (op : AggOp) (metric : ObjectMetric)
    (flt : ObjectFilter) :
    (ValueExpr.aggregate op metric (.inZones flt.zones flt.pred)).mentionsTarget =
      flt.mentionsTarget := by
  cases flt with
  | mk zs pred =>
    unfold ValueExpr.mentionsTarget ObjectFilter.mentionsTarget
    rw [ExprFold.foldValueExpr]
    simp only [mentionsTargetFold, ExprFold.valueExprSingleObj?, Bool.false_or, id_eq,
      Bool.false_eq_true, ↓reduceIte]
    rw [ExprFold.foldObjectExpr, ExprFold.foldObjectFilter]
    simp only [Bool.false_or, id_eq, Bool.false_eq_true, ↓reduceIte]

private theorem mentionsTarget_foldPlayerFilter_you :
    mentionsTargetFold.foldPlayerFilter false .you = false := by
  change mentionsTargetFold.foldPlayerFilter false ⟨.you, .any⟩ = false
  rw [ExprFold.foldPlayerFilter]
  rw [ExprFold.foldPlayerPred]
  · simp [ExprFold.foldPlayerPredLeaf]
  all_goals intro; simp

private theorem mentionsTarget_foldObjectPred_controlledBy_you :
    mentionsTargetFold.foldObjectPred false (.controlledBy .you) = false := by
  rw [ExprFold.foldObjectPred]
  simp only [mentionsTargetFold, Bool.false_eq_true, ↓reduceIte]
  exact mentionsTarget_foldPlayerFilter_you

private theorem mentionsTarget_foldZoneSetSpec_battlefield :
    mentionsTargetFold.foldZoneSetSpec false .battlefield = false := by
  change mentionsTargetFold.foldZoneSetSpec false ⟨#[.battlefield], .any⟩ = false
  rw [ExprFold.foldZoneSetSpec, ExprFold.foldZoneOwnerSpec]
  simp [mentionsTargetFold]

private theorem mentionsTarget_foldObjectPred_all_false (ps : Array ObjectPred)
    (hps : ∀ p ∈ ps, mentionsTargetFold.foldObjectPred false p = false) :
    mentionsTargetFold.foldObjectPred false (.all ps) = false := by
  rw [ExprFold.foldObjectPred]
  simp only [mentionsTargetFold, Bool.false_eq_true, ↓reduceIte]
  exact ExprFold.foldArrayAttach_rel mentionsTargetFold (fun a b => a = false → b = false)
    (fun _ h => h) (fun _ _ _ h1 h2 h => h2 (h1 h)) ps false
    (fun a p _ => mentionsTargetFold.foldObjectPred a p)
    (fun a p hp ha => by rw [ha]; exact hps p hp) rfl

private theorem mentionsTarget_foldObjectFilter_battlefield_all (ps : Array ObjectPred)
    (hps : ∀ p ∈ ps, mentionsTargetFold.foldObjectPred false p = false) :
    ({ zones := .battlefield, pred := .all ps } : ObjectFilter).mentionsTarget = false := by
  unfold ObjectFilter.mentionsTarget
  rw [ExprFold.foldObjectFilter, mentionsTarget_foldZoneSetSpec_battlefield]
  simp only [mentionsTargetFold, id_eq, Bool.false_eq_true, ↓reduceIte]
  exact mentionsTarget_foldObjectPred_all_false ps hps

/-- CR 702.41a: Standard battlefield type-controlled Affinity filters
(`"affinity for artifacts"`, `"affinity for creatures"`, etc.) never mention a target. -/
theorem ObjectFilter.mentionsTarget_battlefield_hasType_you (ct : CardType) :
    ({ zones := .battlefield, pred := .all #[.hasType ct, .controlledBy .you] } : ObjectFilter).mentionsTarget =
      false := by
  apply mentionsTarget_foldObjectFilter_battlefield_all
  intro p hp
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [ExprFold.foldObjectPred]; simp [mentionsTargetFold, ExprFold.foldObjectPredLeaf]
  · exact mentionsTarget_foldObjectPred_controlledBy_you

/-- CR 702.41a: Standard battlefield subtype-controlled Affinity filters
(`"affinity for Islands"`, `"affinity for Elves"`, `"affinity for Auras"`, etc.) never mention a target. -/
theorem ObjectFilter.mentionsTarget_battlefield_hasSubtype_you (sub : CardSubtype) :
    ({ zones := .battlefield, pred := .all #[.hasSubtype (.literal sub), .controlledBy .you] } : ObjectFilter).mentionsTarget =
      false := by
  apply mentionsTarget_foldObjectFilter_battlefield_all
  intro p hp
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [ExprFold.foldObjectPred]
    simp [mentionsTargetFold, ExprFold.foldObjectPredLeaf, ExprFold.foldSubtypeRef]
  · exact mentionsTarget_foldObjectPred_controlledBy_you

/-- CR 702.41a: Standard battlefield supertype-controlled Affinity filters never mention a target. -/
theorem ObjectFilter.mentionsTarget_battlefield_hasSupertype_you (sup : Supertype) :
    ({ zones := .battlefield, pred := .all #[.hasSupertype sup, .controlledBy .you] } : ObjectFilter).mentionsTarget =
      false := by
  apply mentionsTarget_foldObjectFilter_battlefield_all
  intro p hp
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [ExprFold.foldObjectPred]; simp [mentionsTargetFold, ExprFold.foldObjectPredLeaf]
  · exact mentionsTarget_foldObjectPred_controlledBy_you

/-- CR 702.41a: Standard battlefield color-controlled Affinity filters never mention a target. -/
theorem ObjectFilter.mentionsTarget_battlefield_hasColor_you (c : Color) :
    ({ zones := .battlefield, pred := .all #[.hasColor (.literal c), .controlledBy .you] } : ObjectFilter).mentionsTarget =
      false := by
  apply mentionsTarget_foldObjectFilter_battlefield_all
  intro p hp
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · rw [ExprFold.foldObjectPred]
    simp [mentionsTargetFold, ExprFold.foldObjectPredLeaf, ExprFold.foldColorRef]
  · exact mentionsTarget_foldObjectPred_controlledBy_you

/-- CR 702.41a: Battlefield two-type Affinity filters (e.g., `"affinity for artifact creatures"`)
never mention a target. -/
theorem ObjectFilter.mentionsTarget_battlefield_twoTypes_you (ct1 ct2 : CardType) :
    ({ zones := .battlefield, pred := .all #[.hasType ct1, .hasType ct2, .controlledBy .you] } : ObjectFilter).mentionsTarget =
      false := by
  apply mentionsTarget_foldObjectFilter_battlefield_all
  intro p hp
  simp only [List.mem_toArray, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · rw [ExprFold.foldObjectPred]; simp [mentionsTargetFold, ExprFold.foldObjectPredLeaf]
  · rw [ExprFold.foldObjectPred]; simp [mentionsTargetFold, ExprFold.foldObjectPredLeaf]
  · exact mentionsTarget_foldObjectPred_controlledBy_you

end Mtg.Engine
