import Mtg.Engine.Card.ExprTraverse

/-!
# Layer-1 `ExprTransform` Identity Proofs (`Mtg.Engine.Proofs.CardAstExprTransform`)

Non-precompiled Tier-B kernel-checked default-identity laws for `ExprTransform`
across Layer-1 expression ASTs.
-/

namespace Mtg.Engine

private theorem array_attach_map_id {α : Type} {xs : Array α} {f : { x // x ∈ xs } → α}
    (hf : ∀ x (hx : x ∈ xs), f ⟨x, hx⟩ = x) :
    xs.attach.map f = xs := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_map, Array.getElem_attach]
    exact hf xs[i] (Array.getElem_mem hi2)

/-! ### `ExprTransform` Default Identity Laws -/

namespace ExprTransform

theorem id_mapSubtypeRef (sr : SubtypeRef) : ({} : ExprTransform).mapSubtypeRef sr = sr := by
  cases sr <;> rfl

theorem id_mapColorRef (cr : ColorRef) : ({} : ExprTransform).mapColorRef cr = cr := by
  cases cr <;> rfl

theorem id_mapParityRef (pr : ParityRef) : ({} : ExprTransform).mapParityRef pr = pr := by
  cases pr <;> rfl

theorem id_mapObjectRef (r : ObjectRef) : ({} : ExprTransform).mapObjectRef r = r := by
  cases r <;> rfl

theorem id_mapCastContextPred (cp : CastContextPred) :
    ({} : ExprTransform).mapCastContextPred cp = cp := by
  cases cp <;> simp [mapCastContextPred, CastContextPred.mapObjRef, id_mapObjectRef]

mutual

theorem id_mapPlayerFilter (pf : PlayerFilter) :
    ({} : ExprTransform).mapPlayerFilter pf = pf := by
  match pf with
  | ⟨rel, pred⟩ =>
    unfold mapPlayerFilter
    simpa using congrArg (PlayerFilter.mk rel) (id_mapPlayerPred pred)
termination_by sizeOf pf

theorem id_mapPlayerPred (p : PlayerPred) :
    ({} : ExprTransform).mapPlayerPred p = p := by
  match p with
  | .any | .hasDesignation _ | .isMonarch | .isActivePlayer
  | .isDefendingPlayer | .isSeat _ | .thatPlayer
  | .mostLife | .mostLifeAmongOpponents | .moreLifeThanAnotherOpponent
  | .lifeLeHalfStarting _ | .isChosenPlayer | .isSecretChosenPlayer | .highestSpeedStrict | .hasFullParty | .notAttackedByThisLastCombat
  | .isStartingPlayer | .isWayBehind | .isAfraidOfYou | .beingAttacked | .attackedYouThisTurn | .attackedYouOrPlaneswalkerThisTurn
  | .attackingYouDirectly | .votedForYourChoice | .votedAgainstYourChoice | .strictlyMostLife | .castOrPutNontokenDuringLastTurn | .lastChoseAnchor _ => unfold mapPlayerPred; rfl
  | .isOpponentOf who => unfold mapPlayerPred; dsimp only [id]; rw [id_mapPlayerExpr who]
  | .wasDealtDamageThisTurn _ sp? _ =>
    unfold mapPlayerPred
    match sp? with
    | none => rfl
    | some sp => dsimp only [id]; rw [id_mapObjectPred sp]
  | .wasDealtCombatDamageThisGameBy sp =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapObjectPred sp]
  | .all ps =>
    unfold mapPlayerPred
    dsimp only [id]
    rw [array_attach_map_id]
    intro p' hp'
    have : sizeOf p' < sizeOf (PlayerPred.all ps) := by
      have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.all.sizeOf_spec]; omega
    exact id_mapPlayerPred p'
  | .anyOf ps =>
    unfold mapPlayerPred
    dsimp only [id]
    rw [array_attach_map_id]
    intro p' hp'
    have : sizeOf p' < sizeOf (PlayerPred.anyOf ps) := by
      have := Array.sizeOf_lt_of_mem hp'; simp only [PlayerPred.anyOf.sizeOf_spec]; omega
    exact id_mapPlayerPred p'
  | .not inner =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapPlayerPred inner]
  | .metric _ _ rhs =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapValueExpr rhs]
  | .controls flt minC =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapObjectFilter flt, id_mapValueExpr minC]
  | .matchesExpr who =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapPlayerExpr who]
  | .controlsMoreThan who pred =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapPlayerExpr who, id_mapObjectPred pred]
  | .controlsMost pred =>
    unfold mapPlayerPred; dsimp only [id]; rw [id_mapObjectPred pred]
termination_by sizeOf p

theorem id_mapPlayerExpr (pe : PlayerExpr) :
    ({} : ExprTransform).mapPlayerExpr pe = pe := by
  match pe with
  | .you | .activePlayer | .attackingPlayer | .defendingPlayer | .monarch | .target _ | .allTargets | .targetOrController _ | .triggerPlayer _
  | .stepPlayers _ | .stepSecondaryPlayers _ | .enchantedPlayer | .otherChosenPlayer => unfold mapPlayerExpr; rfl
  | .controllerOf obj => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapObjectExpr obj]
  | .ownerOf obj => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapObjectExpr obj]
  | .playerToRight who => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerExpr who]
  | .playerToLeft who => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerExpr who]
  | .matching _ pred => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerPred pred]
  | .chosenBy ch _ flt =>
    unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerExpr ch, id_mapPlayerFilter flt]
  | .randomPlayer flt => unfold mapPlayerExpr; dsimp only [id]; rw [id_mapPlayerFilter flt]
termination_by sizeOf pe

theorem id_mapCombatRolePred (r : CombatRolePred) :
    ({} : ExprTransform).mapCombatRolePred r = r := by
  match r with
  | .attacking | .attackingAlone | .attackingBattle | .blocking | .blockingAlone | .blocked | .unblocked => unfold mapCombatRolePred; rfl
  | .attackingPlayer who => unfold mapCombatRolePred; rw [id_mapPlayerExpr who]
  | .attackingPlayerOrPlaneswalker who => unfold mapCombatRolePred; rw [id_mapPlayerExpr who]
  | .blockingObject atk => unfold mapCombatRolePred; rw [id_mapObjectExpr atk]
  | .blockedByObject blk => unfold mapCombatRolePred; rw [id_mapObjectExpr blk]
termination_by sizeOf r

theorem id_mapObjectOrPlayerExpr (e : ObjectOrPlayerExpr) :
    ({} : ExprTransform).mapObjectOrPlayerExpr e = e := by
  match e with
  | .object o => unfold mapObjectOrPlayerExpr; rw [id_mapObjectExpr o]
  | .player p => unfold mapObjectOrPlayerExpr; rw [id_mapPlayerExpr p]
  | .either o p => unfold mapObjectOrPlayerExpr; rw [id_mapObjectExpr o, id_mapPlayerExpr p]
termination_by sizeOf e

theorem id_mapRecipientFilter (rf : RecipientFilter) :
    ({} : ExprTransform).mapRecipientFilter rf = rf := by
  match rf with
  | .any | .ownerOfSource => unfold mapRecipientFilter; rfl
  | .player pf => unfold mapRecipientFilter; rw [id_mapPlayerFilter pf]
  | .object of => unfold mapRecipientFilter; rw [id_mapObjectFilter of]
  | .playerOrObject pf of =>
    unfold mapRecipientFilter; rw [id_mapPlayerFilter pf, id_mapObjectFilter of]
termination_by sizeOf rf

theorem id_mapZoneOwnerSpec (zo : ZoneOwnerSpec) :
    ({} : ExprTransform).mapZoneOwnerSpec zo = zo := by
  match zo with
  | .any => unfold mapZoneOwnerSpec; rfl
  | .matching pf => unfold mapZoneOwnerSpec; rw [id_mapPlayerFilter pf]
  | .ofPlayer pe => unfold mapZoneOwnerSpec; rw [id_mapPlayerExpr pe]
termination_by sizeOf zo

theorem id_mapZoneSetSpec (zs : ZoneSetSpec) :
    ({} : ExprTransform).mapZoneSetSpec zs = zs := by
  match zs with
  | ⟨zones, owner⟩ => unfold mapZoneSetSpec; rw [id_mapZoneOwnerSpec owner]
termination_by sizeOf zs

theorem id_mapObjectHistoryPred (h : ObjectHistoryPred) :
    ({} : ExprTransform).mapObjectHistoryPred h = h := by
  match h with
  | .enteredThisTurn | .enteredFrom _ _ | .attackedThisTurn | .wasDealtDamageThisTurn
  | .wasDealtExcessDamageThisTurn | .wasDealtDamageByThisThisTurn
  | .putIntoGraveyardFromBattlefieldThisTurn | .putIntoGraveyardFromAnywhereThisTurn
  | .putIntoGraveyardFromLibraryThisTurn | .putIntoGraveyardFromOtherThanBattlefieldThisTurn
  | .drawnThisTurn | .discardedThisTurn | .milledThisTurn | .enlistedThisCombat
  | .firstCounterPutThisTurn _ | .attackedBattleThisTurn | .playedFromHand | .turnedFaceUpThisTurn | .surveilledIntoGraveyardThisTurn
  | .enteredByThisAbility | .activatedThisTurn => unfold mapObjectHistoryPred; rfl
  | .dealtDamageThisTurn _ rec? _ =>
    unfold mapObjectHistoryPred
    match rec? with
    | none => rfl
    | some r => dsimp only [id]; rw [id_mapRecipientFilter r]
  | .receivedCounterThisTurn _ bp? =>
    unfold mapObjectHistoryPred
    match bp? with
    | none => rfl
    | some p => dsimp only [id]; rw [id_mapPlayerFilter p]
  | .crewedThisTurn v =>
    unfold mapObjectHistoryPred; rw [id_mapObjectExpr v]
  | .saddledThisTurn v =>
    unfold mapObjectHistoryPred; rw [id_mapObjectExpr v]
  | .wasCrewedByThisTurn v =>
    unfold mapObjectHistoryPred; rw [id_mapObjectExpr v]
  | .wasDealtDamageByMatchingThisTurn p =>
    unfold mapObjectHistoryPred; rw [id_mapObjectPred p]
  | .blockedOrBlockedByMatchingThisTurn p =>
    unfold mapObjectHistoryPred; rw [id_mapObjectPred p]
  | .wasCrewedByMatchingThisTurn p =>
    unfold mapObjectHistoryPred; rw [id_mapObjectPred p]
termination_by sizeOf h

theorem id_mapObjectPred (op : ObjectPred) :
    ({} : ExprTransform).mapObjectPred op = op := by
  match op with
  | .all ps =>
    unfold mapObjectPred; dsimp only [id]
    rw [array_attach_map_id]
    intro p hp
    have : sizeOf p < sizeOf (ObjectPred.all ps) := by
      have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.all.sizeOf_spec]; omega
    exact id_mapObjectPred p
  | .any ps =>
    unfold mapObjectPred; dsimp only [id]
    rw [array_attach_map_id]
    intro p hp
    have : sizeOf p < sizeOf (ObjectPred.any ps) := by
      have := Array.sizeOf_lt_of_mem hp; simp only [ObjectPred.any.sizeOf_spec]; omega
    exact id_mapObjectPred p
  | .not p => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectPred p]
  | .hasType _ | .hasSupertype _ | .colorCount _ _ | .cardTypeCount _ _ | .named _ | .hasKeyword _
  | .inZone _ | .isToken _ | .isFaceDown _ | .isCopy _ | .isCommander | .isKind _
  | .tapped _ | .phasedOut _ | .hasDesignation _ | .isModified | .isPaired | .wasCast | .castFrom _
  | .hasNonbasicLandType | .couldBeTargetedByTriggerSpell _
  | .chosenAnchorIs _ | .greatestStatAmongControllers _ _ _
  | .manaCostOneOf _ | .hasSubtypeOnBuddyList | .hasCardTypeFromStep _ | .matchesChosenLandOrNonland _ | .hasActivatedAbility | .hasAdventure => unfold mapObjectPred; rfl
  | .adjacentTo r => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapObjectRef r]
  | .hostedAt r => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapObjectRef r]
  | .unlessBracketRemoved _ p => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectPred p]
  | .hasSubtype sr => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapSubtypeRef sr]
  | .hasColor cr => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapColorRef cr]
  | .stat _ _ rhs _ => unfold mapObjectPred; dsimp only [id]; rw [id_mapValueExpr rhs]
  | .statParity _ pr => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapParityRef pr]
  | .counterParity _ pr => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapParityRef pr]
  | .combatRole r => unfold mapObjectPred; dsimp only [id]; rw [id_mapCombatRolePred r]
  | .counterCount _ _ rhs => unfold mapObjectPred; dsimp only [id]; rw [id_mapValueExpr rhs]
  | .sameAs r => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapObjectRef r]
  | .otherThan r => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapObjectRef r]
  | .pairedWith r => unfold mapObjectPred mapObjectPredLeaf; dsimp only [id]; rw [id_mapObjectRef r]
  | .controlledBy pf => unfold mapObjectPred; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .ownedBy pf => unfold mapObjectPred; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .attachedTo host _ => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectExpr host]
  | .attachedToPlayer pf => unfold mapObjectPred; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .protectedBy pf => unfold mapObjectPred; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .hasAttachment flt => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectFilter flt]
  | .targets tgt => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectOrPlayerExpr tgt]
  | .shares _ o _ => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectExpr o]
  | .history h => unfold mapObjectPred; dsimp only [id]; rw [id_mapObjectHistoryPred h]
termination_by sizeOf op

theorem id_mapObjectFilter (flt : ObjectFilter) :
    ({} : ExprTransform).mapObjectFilter flt = flt := by
  match flt with
  | ⟨zones, pred⟩ => unfold mapObjectFilter; rw [id_mapZoneSetSpec zones, id_mapObjectPred pred]
termination_by sizeOf flt

theorem id_mapObjectExpr (oe : ObjectExpr) :
    ({} : ExprTransform).mapObjectExpr oe = oe := by
  match oe with
  | .this | .target _ | .outerTarget _ | .allTargets | .attachedHost | .triggerSubject | .triggerAttachment | .grantor | .tokenCreator _
  | .stepObjects _ | .costPaidObjects | .costPaidDiscards | .costPaidExiled | .convokedByThis | .candidate | .triggerBand | .manifestDreadGraveyard => unfold mapObjectExpr; rfl
  | .spellsCastThisTurn pf _ => unfold mapObjectExpr; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .sacrificedThisTurn pf => unfold mapObjectExpr; dsimp only [id]; rw [id_mapPlayerFilter pf]
  | .targetsOf o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .sourceOf o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .linkedExile o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .linkedObjects o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .craftedWith o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .inZones zs pred =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapZoneSetSpec zs, id_mapObjectPred pred]
  | .topOfLibrary owner cnt =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapPlayerExpr owner, id_mapValueExpr cnt]
  | .bottomOfLibrary owner cnt =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapPlayerExpr owner, id_mapValueExpr cnt]
  | .extremum _ _ o => unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr o]
  | .filter objs pred =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr objs, id_mapObjectPred pred]
  | .union es =>
    unfold mapObjectExpr; dsimp only [id]
    rw [array_attach_map_id]
    intro e he
    have : sizeOf e < sizeOf (ObjectExpr.union es) := by
      have := Array.sizeOf_lt_of_mem he; simp only [ObjectExpr.union.sizeOf_spec]; omega
    exact id_mapObjectExpr e
  | .diff a b =>
    unfold mapObjectExpr; dsimp only [id]; rw [id_mapObjectExpr a, id_mapObjectExpr b]
termination_by sizeOf oe

private theorem id_mapValueExprLeaf (ve : ValueExpr) :
    ({} : ExprTransform).mapValueExprLeaf ve = ve := by
  cases ve <;> rfl

theorem id_mapValueExpr (ve : ValueExpr) :
    ({} : ExprTransform).mapValueExpr ve = ve := by
  unfold mapValueExpr
  dsimp only [id]
  split
  · rename_i o hso
    have : sizeOf o < sizeOf ve := ExprFold.valueExprSingleObj?_sizeOf_lt hso
    rw [id_mapObjectExpr o, rebuildValueExprSingleObj_id hso]
  · split
    · rename_i who _ _; rw [id_mapPlayerExpr who]
    · rename_i o _ _ fs? _ oc? _ _; rw [id_mapObjectExpr o]; cases fs? <;> cases oc? <;> simp [id_mapSubtypeRef, id_mapColorRef]
    · rename_i pf _ _; rw [id_mapPlayerFilter pf]
    · rename_i pf pred _ _; rw [id_mapPlayerFilter pf, id_mapObjectPred pred]
    · rename_i p tv ev _ _; rw [id_mapCastContextPred p, id_mapValueExpr tv, id_mapValueExpr ev]
    · rename_i who pred _ _ _; rw [id_mapPlayerExpr who, id_mapObjectPred pred]
    · rename_i _ pf pred _ _; rw [id_mapPlayerFilter pf, id_mapObjectPred pred]
    · rename_i pf _ _; rw [id_mapPlayerFilter pf]
    · rename_i pf _ _; rw [id_mapPlayerFilter pf]
    · rename_i recObj byP _ _; rw [id_mapObjectExpr recObj, id_mapPlayerExpr byP]
    · rename_i pf sp _ _ _ _; rw [id_mapPlayerFilter pf, id_mapObjectPred sp]
    · rename_i pred _ _; rw [id_mapObjectPred pred]
    · rename_i pf _ pred _ _; rw [id_mapPlayerFilter pf, id_mapObjectPred pred]
    · rename_i who _ _ _; rw [id_mapPlayerExpr who]
    · rename_i _ a b _ _; rw [id_mapValueExpr a, id_mapValueExpr b]
    · exact id_mapValueExprLeaf _
termination_by sizeOf ve

end

theorem id_mapLibraryPosSpec (pos : LibraryPosSpec) :
    ({} : ExprTransform).mapLibraryPosSpec pos = pos := by
  cases pos with
  | fromTop v => simp [mapLibraryPosSpec, id_mapValueExpr]
  | _ => rfl

theorem id_mapEventPattern (pat : EventPattern) :
    ({} : ExprTransform).mapEventPattern pat = pat := by
  cases pat with
  | dealtDamage _ _ _ sp? => cases sp? <;> simp [mapEventPattern, id_mapObjectPred]
  | _ => simp [mapEventPattern, id_mapObjectPred]

theorem id_mapEventHistoryPred (hp : EventHistoryPred) :
    ({} : ExprTransform).mapEventHistoryPred hp = hp := by
  cases hp <;> simp [mapEventHistoryPred, id_mapPlayerFilter, id_mapEventPattern]

private theorem id_mapConditionLeaf (c : Condition) :
    ({} : ExprTransform).mapConditionLeaf c = c := by
  match c with
  | .cmp _ a b => simp only [mapConditionLeaf, id_mapValueExpr]
  | .exists o => simp only [mapConditionLeaf, id_mapObjectExpr]
  | .forAll o p => simp only [mapConditionLeaf, id_mapObjectExpr, id_mapObjectPred]
  | .allShare o _ => simp only [mapConditionLeaf, id_mapObjectExpr]
  | .playerPred w p => simp only [mapConditionLeaf, id_mapPlayerExpr, id_mapPlayerPred]
  | .castPred cp => simp only [mapConditionLeaf, id_mapCastContextPred]
  | .turnHistory hp => simp only [mapConditionLeaf, id_mapEventHistoryPred]
  | .isPrime _ => simp only [mapConditionLeaf, id_mapValueExpr]
  | .sameColorSet o => simp only [mapConditionLeaf, id_mapObjectExpr]
  | .sameCardTypeSet o => simp only [mapConditionLeaf, id_mapObjectExpr]
  | .matchesUncrossedDigit o => simp only [mapConditionLeaf, id_mapObjectExpr]
  | .sharesColorWithTriggerMana o => simp only [mapConditionLeaf, id_mapObjectExpr]
  | .stepSucceeded _ | .duringStep _ | .beforeStep _ | .afterStep _ | .duringPhase _ | .beforeFirstCombatAttackers
  | .isFirstCombatPhaseOfTurn | .isFirstStepOfTurn _ | .isYourTurn | .isNight | .all _ | .any _ | .not _ => rfl

theorem id_mapCondition (c : Condition) :
    ({} : ExprTransform).mapCondition c = c := by
  unfold mapCondition
  dsimp only [id]
  split
  · rename_i cs
    rw [array_attach_map_id]
    intro c' hc'
    have : sizeOf c' < sizeOf (Condition.all cs) := by
      have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.all.sizeOf_spec]; omega
    exact id_mapCondition c'
  · rename_i cs
    rw [array_attach_map_id]
    intro c' hc'
    have : sizeOf c' < sizeOf (Condition.any cs) := by
      have := Array.sizeOf_lt_of_mem hc'; simp only [Condition.any.sizeOf_spec]; omega
    exact id_mapCondition c'
  · rename_i inner; rw [id_mapCondition inner]
  · exact id_mapConditionLeaf _
termination_by sizeOf c

theorem id_mapDurationExpr (d : DurationExpr) :
    ({} : ExprTransform).mapDurationExpr d = d := by
  cases d <;> simp [mapDurationExpr, id_mapPlayerExpr, id_mapObjectExpr]

end ExprTransform

end Mtg.Engine
