import Mtg.Engine.Card.ExprTraverse

/-!
# Layer-1 `ExprFold` Contract Proofs (`Mtg.Engine.Proofs.CardAstExprFold`)

Non-precompiled Tier-B kernel-checked preorder-preservation (extensiveness) and
default-identity laws for `ExprFold` across Layer-1 expression ASTs.
-/

namespace Mtg.Engine

/-! ### `ExprFold` Preorder Preservation (Extensiveness) & Default Identity -/

namespace ExprFold

/-- `f` respects a preorder `R` when every leaf/node callback is `R`-extensive. -/
structure Preserves {α : Type} (f : ExprFold α) (R : α → α → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ a b c, R a b → R b c → R a c
  onVar : ∀ v a, R a (f.onVar v a)
  onObjectRef : ∀ r a, R a (f.onObjectRef r a)
  onPlayerExpr : ∀ pe a, R a (f.onPlayerExpr pe a)
  onObjectPred : ∀ op a, R a (f.onObjectPred op a)
  onObjectExpr : ∀ oe a, R a (f.onObjectExpr oe a)
  onValueExpr : ∀ ve a, R a (f.onValueExpr ve a)
  onManaSpentPred : ∀ mp a, R a (f.onManaSpentPred mp a)
  onEventHistoryPred : ∀ hp a, R a (f.onEventHistoryPred hp a)
  onCondition : ∀ c a, R a (f.onCondition c a)

theorem default_preserves_eq {α : Type} : ({} : ExprFold α).Preserves Eq :=
  { refl := fun _ => rfl
    trans := fun _ _ _ h1 h2 => h1.trans h2
    onVar := fun _ _ => rfl
    onObjectRef := fun _ _ => rfl
    onPlayerExpr := fun _ _ => rfl
    onObjectPred := fun _ _ => rfl
    onObjectExpr := fun _ _ => rfl
    onValueExpr := fun _ _ => rfl
    onManaSpentPred := fun _ _ => rfl
    onEventHistoryPred := fun _ _ => rfl
    onCondition := fun _ _ => rfl }

theorem default_preserves_preorder {α : Type} (R : α → α → Prop)
    (hrefl : ∀ a, R a a) (htrans : ∀ a b c, R a b → R b c → R a c) :
    ({} : ExprFold α).Preserves R :=
  { refl := hrefl
    trans := htrans
    onVar := fun _ a => hrefl a
    onObjectRef := fun _ a => hrefl a
    onPlayerExpr := fun _ a => hrefl a
    onObjectPred := fun _ a => hrefl a
    onObjectExpr := fun _ a => hrefl a
    onValueExpr := fun _ a => hrefl a
    onManaSpentPred := fun _ a => hrefl a
    onEventHistoryPred := fun _ a => hrefl a
    onCondition := fun _ a => hrefl a }

private theorem step_if {α : Type} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c)
    {a b c : α} {cond : Bool} (h1 : R a b) (h2 : R b c) :
    R a (if cond then b else c) := by
  cases cond
  · exact htrans a b c h1 h2
  · exact h1

theorem foldSubtypeRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (sr : SubtypeRef) :
    R acc (f.foldSubtypeRef acc sr) := by
  cases sr with
  | literal _ | chosenOnSource => exact h.refl acc
  | fromStep v | anyFromStep v => exact h.onVar v acc

theorem foldColorRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cr : ColorRef) :
    R acc (f.foldColorRef acc cr) := by
  cases cr with
  | literal _ | chosenOnSource | commanderIdentity => exact h.refl acc
  | fromStep v => exact h.onVar v acc

theorem foldParityRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pr : ParityRef) :
    R acc (f.foldParityRef acc pr) := by
  cases pr with
  | odd | even | chosenOnSource => exact h.refl acc
  | fromStep v => exact h.onVar v acc

theorem foldObjectRef_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : ObjectRef) :
    R acc (f.foldObjectRef acc r) := by
  unfold foldObjectRef
  apply step_if h.trans (h.onObjectRef r acc)
  cases r with
  | stepVar v => exact h.onVar v _
  | this | target _ | attachedHost | triggerSubject | chosenObject | candidate => exact h.refl _

theorem foldCastContextPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (cp : CastContextPred) :
    R acc (f.foldCastContextPred acc cp) := by
  unfold foldCastContextPred
  apply step_if h.trans (foldObjectRef_rel h acc cp.objRef)
  cases cp with
  | manaSpentMatches mp _ => exact h.onManaSpentPred mp _
  | wasKicked _ | wasKickedWith _ _ | wasBargained _ | offspringPaid _ | giftPromised _ | impendingPaid _ | teamworkPaid _
  | sneakPaid _ _ | beamMeUpPaid _ | evokePaid _ | escapePaid _ | mayhemPaid _ | madnessPaid _ | webSlingingPaid _ | warpPaid _ | blitzPaid _ | dashPaid _ | harmonizePaid _ | freerunningPaid _ | surgePaid _ | prowlPaid _ | selfAltCostPaid _ | emergePaid _ | jumpStartPaid _ | wasForetold _ | flashbackPaid _
  | castFrom _ _ _ | castDuringYourMainPhase _
  | hasXInManaCost _ | additionalCostPaid _ | beheld _ _ | castByYouFromOtherThanHand _
  | cleaveBracketRemoved _ _ | controlledSubtypeWhenCast _ _ => exact h.refl _

private theorem foldPlayerExprLeaf_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pe : PlayerExpr) :
    R acc (f.foldPlayerExprLeaf acc pe) := by
  cases pe <;> first | exact h.refl acc | exact h.onVar _ acc

private theorem foldObjectPredLeaf_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : ObjectPred) :
    R acc (f.foldObjectPredLeaf acc op) := by
  cases op with
  | hasSubtype sr => exact foldSubtypeRef_rel h acc sr
  | hasColor cr => exact foldColorRef_rel h acc cr
  | statParity _ pr | counterParity _ pr => exact foldParityRef_rel h acc pr
  | sameAs r | otherThan r | pairedWith r | adjacentTo r | hostedAt r => exact foldObjectRef_rel h acc r
  | hasCardTypeFromStep v | matchesChosenLandOrNonland v => exact h.onVar v acc
  | _ => exact h.refl acc

private theorem foldObjectExprLeaf_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (oe : ObjectExpr) :
    R acc (f.foldObjectExprLeaf acc oe) := by
  cases oe <;> first | exact h.refl acc | exact h.onVar _ acc

private theorem foldValueExprLeaf_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ve : ValueExpr) :
    R acc (f.foldValueExprLeaf acc ve) := by
  cases ve with
  | manaSymbols _ _ fsc => cases fsc <;> first | exact h.refl acc | exact h.onVar _ acc
  | _ => first | exact h.refl acc | exact h.onVar _ acc

mutual

theorem foldPlayerFilter_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pf : PlayerFilter) :
    R acc (f.foldPlayerFilter acc pf) := by
  match pf with
  | ⟨_, pred⟩ =>
    unfold foldPlayerFilter
    exact foldPlayerPred_rel h acc pred
termination_by sizeOf pf

theorem foldPlayerPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (p : PlayerPred) :
    R acc (f.foldPlayerPred acc p) := by
  match p with
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer
  | .isDefendingPlayer | .isSeat _ | .thatPlayer
  | .mostLife | .mostLifeAmongOpponents | .moreLifeThanAnotherOpponent
  | .lifeLeHalfStarting _ | .isChosenPlayer | .isSecretChosenPlayer | .highestSpeedStrict | .hasFullParty | .notAttackedByThisLastCombat
  | .isStartingPlayer | .isWayBehind | .isAfraidOfYou | .beingAttacked | .attackedYouThisTurn | .attackedYouOrPlaneswalkerThisTurn
  | .attackingYouDirectly | .votedForYourChoice | .votedAgainstYourChoice | .strictlyMostLife | .castOrPutNontokenDuringLastTurn | .lastChoseAnchor _ =>
    unfold foldPlayerPred; exact h.refl acc
  | .isOpponentOf who =>
    unfold foldPlayerPred; exact foldPlayerExpr_rel h acc who
  | .wasDealtDamageThisTurn _ sp? _ =>
    unfold foldPlayerPred
    match sp? with
    | none => exact h.refl acc
    | some sp => exact step_if h.trans (h.refl acc) (foldObjectPred_rel h acc sp)
  | .wasDealtCombatDamageThisGameBy sp =>
    unfold foldPlayerPred
    exact step_if h.trans (h.refl acc) (foldObjectPred_rel h acc sp)
  | .all ps =>
    unfold foldPlayerPred
    exact f.foldArrayAttach_rel R h.refl h.trans ps acc _ (fun a p' hp' =>
      have : sizeOf p' < sizeOf (PlayerPred.all ps) := by
        have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.all.sizeOf_spec]; omega
      foldPlayerPred_rel h a p')
  | .anyOf ps =>
    unfold foldPlayerPred
    exact f.foldArrayAttach_rel R h.refl h.trans ps acc _ (fun a p' hp' =>
      have : sizeOf p' < sizeOf (PlayerPred.anyOf ps) := by
        have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.anyOf.sizeOf_spec]; omega
      foldPlayerPred_rel h a p')
  | .not inner =>
    unfold foldPlayerPred; exact foldPlayerPred_rel h acc inner
  | .metric _ _ rhs =>
    unfold foldPlayerPred; exact foldValueExpr_rel h acc rhs
  | .controls flt minC =>
    unfold foldPlayerPred
    exact step_if h.trans (foldObjectFilter_rel h acc flt) (foldValueExpr_rel h _ minC)
  | .matchesExpr who =>
    unfold foldPlayerPred; exact foldPlayerExpr_rel h acc who
  | .controlsMoreThan who pred =>
    unfold foldPlayerPred
    exact step_if h.trans (foldPlayerExpr_rel h acc who) (foldObjectPred_rel h _ pred)
  | .controlsMost pred =>
    unfold foldPlayerPred; exact foldObjectPred_rel h acc pred
termination_by sizeOf p

theorem foldPlayerExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pe : PlayerExpr) :
    R acc (f.foldPlayerExpr acc pe) := by
  unfold foldPlayerExpr
  apply step_if h.trans (h.onPlayerExpr pe acc)
  match pe with
  | .you | .activePlayer | .attackingPlayer | .defendingPlayer | .monarch | .target _ | .allTargets | .targetOrController _ | .triggerPlayer _
  | .enchantedPlayer | .otherChosenPlayer => exact h.refl _
  | .stepPlayers v | .stepSecondaryPlayers v => exact h.onVar v _
  | .controllerOf obj | .ownerOf obj => exact foldObjectExpr_rel h _ obj
  | .playerToRight who | .playerToLeft who => exact foldPlayerExpr_rel h _ who
  | .matching _ pred => exact foldPlayerPred_rel h _ pred
  | .chosenBy ch _ flt =>
    exact step_if h.trans (foldPlayerExpr_rel h _ ch) (foldPlayerFilter_rel h _ flt)
  | .randomPlayer flt => exact foldPlayerFilter_rel h _ flt
termination_by sizeOf pe

theorem foldCombatRolePred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (r : CombatRolePred) :
    R acc (f.foldCombatRolePred acc r) := by
  match r with
  | .attacking | .attackingAlone | .attackingBattle | .blocking | .blockingAlone | .blocked | .unblocked =>
    unfold foldCombatRolePred; exact h.refl acc
  | .attackingPlayer who | .attackingPlayerOrPlaneswalker who =>
    unfold foldCombatRolePred; exact foldPlayerExpr_rel h acc who
  | .blockingObject atk | .blockedByObject atk =>
    unfold foldCombatRolePred; exact foldObjectExpr_rel h acc atk
termination_by sizeOf r

theorem foldObjectOrPlayerExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (e : ObjectOrPlayerExpr) :
    R acc (f.foldObjectOrPlayerExpr acc e) := by
  match e with
  | .object o => unfold foldObjectOrPlayerExpr; exact foldObjectExpr_rel h acc o
  | .player p => unfold foldObjectOrPlayerExpr; exact foldPlayerExpr_rel h acc p
  | .either o p =>
    unfold foldObjectOrPlayerExpr
    exact step_if h.trans (foldObjectExpr_rel h acc o) (foldPlayerExpr_rel h _ p)
termination_by sizeOf e

theorem foldRecipientFilter_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (rf : RecipientFilter) :
    R acc (f.foldRecipientFilter acc rf) := by
  match rf with
  | .any | .ownerOfSource => unfold foldRecipientFilter; exact h.refl acc
  | .player pf => unfold foldRecipientFilter; exact foldPlayerFilter_rel h acc pf
  | .object of => unfold foldRecipientFilter; exact foldObjectFilter_rel h acc of
  | .playerOrObject pf of =>
    unfold foldRecipientFilter
    exact step_if h.trans (foldPlayerFilter_rel h acc pf) (foldObjectFilter_rel h _ of)
termination_by sizeOf rf

theorem foldZoneOwnerSpec_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (zo : ZoneOwnerSpec) :
    R acc (f.foldZoneOwnerSpec acc zo) := by
  unfold foldZoneOwnerSpec
  split
  · exact h.refl acc
  · match zo with
    | .any => exact h.refl acc
    | .matching pf => exact foldPlayerFilter_rel h acc pf
    | .ofPlayer pe => exact foldPlayerExpr_rel h acc pe
termination_by sizeOf zo

theorem foldZoneSetSpec_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (zs : ZoneSetSpec) :
    R acc (f.foldZoneSetSpec acc zs) := by
  match zs with
  | ⟨_, owner⟩ =>
    unfold foldZoneSetSpec
    exact foldZoneOwnerSpec_rel h acc owner
termination_by sizeOf zs

theorem foldObjectHistoryPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (hp : ObjectHistoryPred) :
    R acc (f.foldObjectHistoryPred acc hp) := by
  match hp with
  | .enteredThisTurn | .enteredFrom _ _ | .attackedThisTurn | .wasDealtDamageThisTurn
  | .wasDealtExcessDamageThisTurn | .wasDealtDamageByThisThisTurn
  | .putIntoGraveyardFromBattlefieldThisTurn | .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn | .putIntoGraveyardFromOtherThanBattlefieldThisTurn
  | .drawnThisTurn | .discardedThisTurn | .milledThisTurn | .enlistedThisCombat
  | .firstCounterPutThisTurn _ | .attackedBattleThisTurn | .playedFromHand | .turnedFaceUpThisTurn | .surveilledIntoGraveyardThisTurn
  | .enteredByThisAbility | .activatedThisTurn =>
    unfold foldObjectHistoryPred; exact h.refl acc
  | .dealtDamageThisTurn _ rec? _ =>
    unfold foldObjectHistoryPred
    match rec? with
    | none => exact h.refl acc
    | some r => exact step_if h.trans (h.refl acc) (foldRecipientFilter_rel h acc r)
  | .receivedCounterThisTurn _ byPlayer? =>
    unfold foldObjectHistoryPred
    match byPlayer? with
    | none => exact h.refl acc
    | some p => exact step_if h.trans (h.refl acc) (foldPlayerFilter_rel h acc p)
  | .crewedThisTurn v | .saddledThisTurn v | .wasCrewedByThisTurn v =>
    unfold foldObjectHistoryPred
    exact foldObjectExpr_rel h acc v
  | .wasCrewedByMatchingThisTurn p
  | .wasDealtDamageByMatchingThisTurn p
  | .blockedOrBlockedByMatchingThisTurn p =>
    unfold foldObjectHistoryPred
    exact foldObjectPred_rel h acc p
termination_by sizeOf hp

theorem foldObjectPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (op : ObjectPred) :
    R acc (f.foldObjectPred acc op) := by
  unfold foldObjectPred
  split
  · exact h.refl acc
  · apply step_if h.trans (h.onObjectPred op acc)
    match op with
    | .all ps =>
      exact f.foldArrayAttach_rel R h.refl h.trans ps _ _ (fun a p hp =>
        have : sizeOf p < sizeOf (ObjectPred.all ps) := by
          have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.all.sizeOf_spec]; omega
        foldObjectPred_rel h a p)
    | .any ps =>
      exact f.foldArrayAttach_rel R h.refl h.trans ps _ _ (fun a p hp =>
        have : sizeOf p < sizeOf (ObjectPred.any ps) := by
          have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.any.sizeOf_spec]; omega
        foldObjectPred_rel h a p)
    | .not p | .unlessBracketRemoved _ p => exact foldObjectPred_rel h _ p
    | .hasType _ | .hasSupertype _ | .colorCount _ _ | .cardTypeCount _ _ | .named _ | .hasKeyword _
    | .inZone _ | .isToken _ | .isFaceDown _ | .isCopy _ | .isCommander | .isKind _
    | .tapped _ | .phasedOut _ | .hasDesignation _ | .isModified | .isPaired | .wasCast | .castFrom _
    | .chosenAnchorIs _ | .greatestStatAmongControllers _ _ _
    | .manaCostOneOf _ | .hasSubtypeOnBuddyList | .hasNonbasicLandType
    | .couldBeTargetedByTriggerSpell _ | .hasActivatedAbility | .hasAdventure => exact h.refl _
    | .hasSubtype sr => exact foldSubtypeRef_rel h _ sr
    | .hasCardTypeFromStep v | .matchesChosenLandOrNonland v => exact h.onVar v _
    | .hasColor cr => exact foldColorRef_rel h _ cr
    | .stat _ _ rhs _ | .counterCount _ _ rhs => exact foldValueExpr_rel h _ rhs
    | .statParity _ pr | .counterParity _ pr => exact foldParityRef_rel h _ pr
    | .combatRole r => exact foldCombatRolePred_rel h _ r
    | .sameAs r | .otherThan r | .pairedWith r | .adjacentTo r | .hostedAt r => exact foldObjectRef_rel h _ r
    | .controlledBy pf | .ownedBy pf | .attachedToPlayer pf | .protectedBy pf => exact foldPlayerFilter_rel h _ pf
    | .attachedTo host _ | .shares _ host _ => exact foldObjectExpr_rel h _ host
    | .hasAttachment flt => exact foldObjectFilter_rel h _ flt
    | .targets tgt => exact foldObjectOrPlayerExpr_rel h _ tgt
    | .history hp => exact foldObjectHistoryPred_rel h _ hp
termination_by sizeOf op

theorem foldObjectFilter_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (flt : ObjectFilter) :
    R acc (f.foldObjectFilter acc flt) := by
  match flt with
  | ⟨zones, pred⟩ =>
    unfold foldObjectFilter
    exact step_if h.trans (foldZoneSetSpec_rel h acc zones) (foldObjectPred_rel h _ pred)
termination_by sizeOf flt

theorem foldObjectExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (oe : ObjectExpr) :
    R acc (f.foldObjectExpr acc oe) := by
  unfold foldObjectExpr
  apply step_if h.trans (h.onObjectExpr oe acc)
  match oe with
  | .this | .target _ | .outerTarget _ | .allTargets | .attachedHost | .triggerSubject | .triggerAttachment | .grantor | .tokenCreator _ | .costPaidObjects | .costPaidDiscards | .costPaidExiled
  | .convokedByThis | .candidate | .triggerBand | .manifestDreadGraveyard =>
    exact h.refl _
  | .spellsCastThisTurn pf _ => exact foldPlayerFilter_rel h _ pf
  | .sacrificedThisTurn pf => exact foldPlayerFilter_rel h _ pf
  | .stepObjects v => exact h.onVar v _
  | .targetsOf o | .sourceOf o | .linkedExile o | .linkedObjects o | .craftedWith o | .extremum _ _ o =>
    exact foldObjectExpr_rel h _ o
  | .inZones zs pred =>
    exact step_if h.trans (foldZoneSetSpec_rel h _ zs) (foldObjectPred_rel h _ pred)
  | .topOfLibrary owner cnt | .bottomOfLibrary owner cnt =>
    exact step_if h.trans (foldPlayerExpr_rel h _ owner) (foldValueExpr_rel h _ cnt)
  | .filter objs pred =>
    exact step_if h.trans (foldObjectExpr_rel h _ objs) (foldObjectPred_rel h _ pred)
  | .union es =>
    exact f.foldArrayAttach_rel R h.refl h.trans es _ _ (fun a e he =>
      have : sizeOf e < sizeOf (ObjectExpr.union es) := by
        have := Array.sizeOf_lt_of_mem he; simp only [ObjectExpr.union.sizeOf_spec]; omega
      foldObjectExpr_rel h a e)
  | .diff a b =>
    exact step_if h.trans (foldObjectExpr_rel h _ a) (foldObjectExpr_rel h _ b)
termination_by sizeOf oe

theorem foldValueExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (ve : ValueExpr) :
    R acc (f.foldValueExpr acc ve) := by
  unfold foldValueExpr
  apply step_if h.trans (h.onValueExpr ve acc)
  split
  · rename_i o hso
    have : sizeOf o < sizeOf ve := valueExprSingleObj?_sizeOf_lt hso
    exact foldObjectExpr_rel h _ o
  · split
    · rename_i who _ _; exact foldPlayerExpr_rel h _ who
    · rename_i o _ _ fs? _ oc? _ _
      exact step_if h.trans
        (step_if h.trans (foldObjectExpr_rel h _ o) (f.foldOption_rel R h.refl _ (foldSubtypeRef_rel h) _ fs?))
        (f.foldOption_rel R h.refl _ (foldColorRef_rel h) _ oc?)
    · rename_i pf _ _; exact foldPlayerFilter_rel h _ pf
    · rename_i pf pred _ _; exact step_if h.trans (foldPlayerFilter_rel h _ pf) (foldObjectPred_rel h _ pred)
    · rename_i p tv ev _ _
      exact step_if h.trans (foldCastContextPred_rel h _ p) (step_if h.trans (foldValueExpr_rel h _ tv) (foldValueExpr_rel h _ ev))
    · rename_i who pred _ _ _; exact step_if h.trans (foldPlayerExpr_rel h _ who) (foldObjectPred_rel h _ pred)
    · rename_i _ pf pred _ _; exact step_if h.trans (foldPlayerFilter_rel h _ pf) (foldObjectPred_rel h _ pred)
    · rename_i pf _ _; exact foldPlayerFilter_rel h _ pf
    · rename_i pf _ _; exact foldPlayerFilter_rel h _ pf
    · rename_i recObj byP _ _; exact step_if h.trans (foldObjectExpr_rel h _ recObj) (foldPlayerExpr_rel h _ byP)
    · rename_i pf sp _ _ _ _; exact step_if h.trans (foldPlayerFilter_rel h _ pf) (foldObjectPred_rel h _ sp)
    · rename_i pred _ _; exact foldObjectPred_rel h _ pred
    · rename_i pf _ pred _ _; exact step_if h.trans (foldPlayerFilter_rel h _ pf) (foldObjectPred_rel h _ pred)
    · rename_i who _ _ _; exact foldPlayerExpr_rel h _ who
    · rename_i _ a b _ _; exact step_if h.trans (foldValueExpr_rel h _ a) (foldValueExpr_rel h _ b)
    · exact foldValueExprLeaf_rel h _ _
termination_by sizeOf ve

end

theorem foldLibraryPosSpec_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pos : LibraryPosSpec) :
    R acc (f.foldLibraryPosSpec acc pos) := by
  cases pos with
  | top | bottom | bottomRandom | shuffledIn => exact h.refl acc
  | fromTop v => exact foldValueExpr_rel h acc v

theorem foldEventPattern_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (pat : EventPattern) :
    R acc (f.foldEventPattern acc pat) := by
  cases pat with
  | permanentEntered p _ | permanentDied p _ | permanentLeftBattlefield p
  | permanentReturnedToHand p _ | attackedWith p _ _ | castSpell p _ | castOrCopySpell p
  | playedLand p _ | permanentDealtDamage p | permanentEnteredOrLeft p
  | discardedCard p | exerted p | sacrificedPermanent p | cardExiled p | cardLeftGraveyard p
  | putCounter p _ | turnedFaceUp p =>
    exact foldObjectPred_rel h acc p
  | dealtDamage _ _ _ sp? =>
    exact f.foldOption_rel R h.refl _ (foldObjectPred_rel h) acc sp?
  | drewCard _ | milledCard _ | gainedLife _ | lostLife _
  | activatedLoyalty | activatedExhaust | beheld _ | proliferated | facedDilemma _ | bent _
  | descended _ | committedCrime | searchedLibrary | playedCardFromZone _ => exact h.refl acc

theorem foldEventHistoryPred_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (hp : EventHistoryPred) :
    R acc (f.foldEventHistoryPred acc hp) := by
  unfold foldEventHistoryPred
  apply step_if h.trans (h.onEventHistoryPred hp acc)
  cases hp with
  | scriedThisTurn who | surveilledThisTurn who | wasMonarchAtTurnStart who | planeswalkedToThisThisTurn who
  | dealtCombatDamageSinceLastTurn who | counterRemovedFromControlledThisTurn who _ =>
    exact foldPlayerFilter_rel h _ who
  | eventOccurredThisTurn who pat | eventOccurredLastTurn who pat =>
    exact step_if h.trans (foldPlayerFilter_rel h _ who) (foldEventPattern_rel h _ pat)
  | nthResolutionThisTurn _ | optionalOnceUnusedThisTurn | playerAttackedYouLastTurn | thisAbilityAddedManaThisTurn
  | thisAbilityActivatedAtLeastThisTurn _
  | noSpellsCastLastTurn | anyPlayerCastMinSpellsLastTurn _ => exact h.refl _

private theorem foldConditionLeaf_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : Condition) :
    R acc (f.foldConditionLeaf acc c) := by
  match c with
  | .cmp _ a b => exact step_if h.trans (foldValueExpr_rel h acc a) (foldValueExpr_rel h _ b)
  | .exists o | .allShare o _ | .sameColorSet o | .sameCardTypeSet o | .matchesUncrossedDigit o | .sharesColorWithTriggerMana o => exact foldObjectExpr_rel h acc o
  | .forAll o p => exact step_if h.trans (foldObjectExpr_rel h acc o) (foldObjectPred_rel h _ p)
  | .playerPred w p => exact step_if h.trans (foldPlayerExpr_rel h acc w) (foldPlayerPred_rel h _ p)
  | .castPred cp => exact foldCastContextPred_rel h acc cp
  | .turnHistory hp => exact foldEventHistoryPred_rel h acc hp
  | .isPrime v => exact foldValueExpr_rel h acc v
  | .stepSucceeded v => exact h.onVar v acc
  | .duringStep _ | .beforeStep _ | .afterStep _ | .duringPhase _ | .beforeFirstCombatAttackers
  | .isFirstCombatPhaseOfTurn | .isFirstStepOfTurn _ | .isYourTurn | .isNight | .all _ | .any _ | .not _ => exact h.refl acc

theorem foldCondition_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (c : Condition) :
    R acc (f.foldCondition acc c) := by
  unfold foldCondition
  apply step_if h.trans (h.onCondition c acc)
  split
  · rename_i cs
    exact f.foldArrayAttach_rel R h.refl h.trans cs _ _ (fun a c' hc' =>
      have : sizeOf c' < sizeOf (Condition.all cs) := by
        have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.all.sizeOf_spec]; omega
      foldCondition_rel h a c')
  · rename_i cs
    exact f.foldArrayAttach_rel R h.refl h.trans cs _ _ (fun a c' hc' =>
      have : sizeOf c' < sizeOf (Condition.any cs) := by
        have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.any.sizeOf_spec]; omega
      foldCondition_rel h a c')
  · rename_i inner
    exact foldCondition_rel h _ inner
  · exact foldConditionLeaf_rel h _ _
termination_by sizeOf c

theorem foldDurationExpr_rel {α : Type} {f : ExprFold α} {R : α → α → Prop}
    (h : f.Preserves R) (acc : α) (d : DurationExpr) :
    R acc (f.foldDurationExpr acc d) := by
  cases d with
  | untilEndOfTurn | untilEndOfCombat | duringNextCombat | untilEndOfStepOrPhase _
  | untilStepOrPhase _ | untilYourNextStep _ | untilControllersNextUntap
  | indefinite | perpetual | untilControllerPaysToEnd _
  | untilPlaneswalkAwayFromPlane => exact h.refl acc
  | untilNextTurnOf w | untilEndOfNextTurnOf w | duringNextTurnOf w | untilNextStepOf w _
  | untilEndOfStepOnNextTurnOf w _ | whilePlayerHasCounter w _ | whilePlayerIsMonarch w =>
    exact foldPlayerExpr_rel h acc w
  | whileControlledBy o w =>
    exact step_if h.trans (foldObjectExpr_rel h acc o) (foldPlayerExpr_rel h _ w)
  | untilLeavesBattlefield o | whileHasCounter o _ | whileInZone o _ | whileTapped o | whileFaceUp o
  | untilAnotherExiledWith o =>
    exact foldObjectExpr_rel h acc o
  | whileAttached att host =>
    exact step_if h.trans (foldObjectExpr_rel h acc att) (foldObjectExpr_rel h _ host)

theorem default_foldObjectPred {α : Type} (acc : α) (op : ObjectPred) :
    ({} : ExprFold α).foldObjectPred acc op = acc :=
  (foldObjectPred_rel default_preserves_eq acc op).symm

theorem default_foldObjectExpr {α : Type} (acc : α) (oe : ObjectExpr) :
    ({} : ExprFold α).foldObjectExpr acc oe = acc :=
  (foldObjectExpr_rel default_preserves_eq acc oe).symm

theorem default_foldValueExpr {α : Type} (acc : α) (ve : ValueExpr) :
    ({} : ExprFold α).foldValueExpr acc ve = acc :=
  (foldValueExpr_rel default_preserves_eq acc ve).symm

theorem default_foldCondition {α : Type} (acc : α) (c : Condition) :
    ({} : ExprFold α).foldCondition acc c = acc :=
  (foldCondition_rel default_preserves_eq acc c).symm

end ExprFold

end Mtg.Engine
