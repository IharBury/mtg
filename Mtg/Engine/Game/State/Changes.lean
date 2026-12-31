import Mtg.Engine.Game.Event.Specs
import Mtg.Engine.Game.Player

/-!
# Fine-Grained Entity Change Appliers (`Game.State.Changes`)

Isolated pure state-change appliers (`Status.applyCounterDelta`,
`GameObject.applyChange`, `Player.applyChange`, `ProposedSpell.applyChange`),
compiling in parallel with `State.Index`, `State.Core`, `Event.Constructors`,
and `Event.Queries`.
-/

namespace Mtg.Engine

namespace Status

/-- Apply one `CounterDelta` of `kind` directly to `s` (CR 122.1). -/
def applyCounterDelta (s : Status) (kind : CounterKind) (delta : CounterDelta) : Status :=
  match delta with
  | .put n =>
    { s with counters := s.counters.add kind n }
  | .removed n =>
    { s with counters := s.counters.sub kind n }

theorem applyCounterDelta_canonical (s : Status) (kind : CounterKind) (delta : CounterDelta) :
    (s.applyCounterDelta kind delta).counters.Canonical := by
  cases delta with
  | put n => exact CounterBag.add_isCanonical s.counters kind n
  | removed n => exact CounterBag.sub_isCanonical s.counters kind n

end Status

namespace GameObject

/-- Apply one `ObjectChange` in isolation (CR 109 / 607). -/
def applyChange (o : GameObject) (c : ObjectChange) : GameObject :=
  match c with
  | .abilityEffect v => { o with abilityEffect := v }
  | .linkedExile v => { o with linkedExile := v }
  | .pushLinkedExile id => { o with linkedExile := o.linkedExile.push id }
  | .returnToZone v => { o with returnToZone := v }
  | .leaveTriggerExile v => { o with leaveTriggerExile := v }
  | .pushLeaveTriggerExile id => { o with leaveTriggerExile := o.leaveTriggerExile.push id }
  | .linkedObjects v => { o with linkedObjects := v }
  | .pushLinkedObject id =>
    if o.linkedObjects.contains id then o
    else { o with linkedObjects := o.linkedObjects.push id }
  | .exiledBy v => { o with exiledBy := v }
  | .chosenX v => { o with chosenX := v }
  | .castTimeMaxPower v => { o with castTimeMaxPower := v }
  | .castTimeControlledSubtypes v => { o with castTimeControlledSubtypes := v }
  | .chosenName v => { o with status := { o.status with chosenName := v } }
  | .chosenCreatureType v => { o with status := { o.status with chosenCreatureType := v } }
  | .chosenPlaneswalkerType v => { o with status := { o.status with chosenPlaneswalkerType := v } }
  | .secretChooser v => { o with status := { o.status with secretChooser := v } }
  | .spellCopyEnterMods v => { o with spellCopyEnterMods? := v }
  | .bestowed v => { o with status := { o.status with bestowed := v } }
  | .faceDown v => { o with status := { o.status with faceDown := v } }
  | .clearFaceDownStatus =>
    { o with status := { o.status with faceDown := false, manifested := false, faceDownForest := false, faceDownCyberman := false, faceDownWard := false } }
  | .foretoldTurn v => { o with status := { o.status with foretoldTurn := v } }
  | .foretoldBy v => { o with status := { o.status with foretoldBy := v } }
  | .blocking attackers => { o with status := { o.status with blocking := attackers } }
  | .blocked v => { o with status := { o.status with blocked := v } }
  | .warpedTurn v => { o with status := { o.status with warpedTurn := v } }
  | .plottedTurn v => { o with status := { o.status with plottedTurn := v } }
  | .chosenPlayer v => { o with status := { o.status with chosenPlayer := v } }
  | .secondChosenPlayer v => { o with status := { o.status with secondChosenPlayer := v } }
  | .meldCards v => { o with meldCards := v }
  | .abilityCantBeCopied v => { o with abilityCantBeCopied := v }
  | .splicedEffects v => { o with splicedEffects := v }
  | .disturbedCast v => { o with disturbedCast := v }
  | .hostedAt v => { o with status := { o.status with hostedAt := v } }
  | .chosenDigits v => { o with status := { o.status with chosenDigits := v } }
  | .removedCleaveBrackets v => { o with status := { o.status with removedCleaveBrackets := v } }
  | .bandingGroup v => { o with status := { o.status with bandingGroup := v } }
  | .printed v => { o with printed := v }
  | .unprototypedCard v => { o with unprototypedCard := v }
  | .encodedOn v => { o with encodedOn? := v }
  | .hauntingId v => { o with status := { o.status with hauntingId := v } }
  | .mergedUnder v => { o with mergedUnder := v }
  | .enlistedThisCombat v => { o with status := { o.status with enlistedThisCombat := v } }
  | .addNotedCreatureType sub =>
    if o.status.notedCreatureTypes.contains sub then o
    else { o with status := { o.status with notedCreatureTypes := o.status.notedCreatureTypes.push sub } }
  | .worldSupertypeSince v => { o with status := { o.status with worldSupertypeSince := v } }
  | .faceDownCyberman v => { o with status := { o.status with faceDownCyberman := v } }
  | .phasedOutUntilSourceLeaves src? => { o with status := { o.status with phasedOutUntilSourceLeaves := src? } }
  | .phasedOutUntilPlaneswalk v => { o with status := { o.status with phasedOutUntilPlaneswalk := v } }
  | .phasedOutPermanently v => { o with status := { o.status with phasedOutPermanently := v } }
  | .addChosenName name =>
    let names :=
      if o.status.chosenNames.contains name then o.status.chosenNames
      else o.status.chosenNames.push name
    { o with status := { o.status with chosenName := some name, chosenNames := names } }

theorem applyChange_id (o : GameObject) (c : ObjectChange) :
    (o.applyChange c).id = o.id := by
  cases c with
  | pushLinkedObject id =>
    simp only [applyChange]
    split <;> rfl
  | addNotedCreatureType sub =>
    simp only [applyChange]
    split <;> rfl
  | _ => rfl

theorem applyChange_zone (o : GameObject) (c : ObjectChange) :
    (o.applyChange c).zone = o.zone := by
  cases c with
  | pushLinkedObject id =>
    simp only [applyChange]
    split <;> rfl
  | addNotedCreatureType sub =>
    simp only [applyChange]
    split <;> rfl
  | _ => rfl

end GameObject

namespace Player

/-- Apply one `PlayerChange` in isolation (CR 102 / 103). -/
def applyChange (pl : Player) (c : PlayerChange) : Player :=
  match c with
  | .mulligansTaken v => { pl with mulligansTaken := v }
  | .keptOpeningHand v => { pl with keptOpeningHand := v }
  | .sideboard v => { pl with sideboard := v }
  | .skippedTurns v => { pl with skippedTurns := v }
  | .addParadigmResolvedName name =>
    if pl.paradigmResolvedNames.contains name then pl
    else { pl with paradigmResolvedNames := pl.paradigmResolvedNames.push name }
  | .companionUsed v => { pl with companionUsed := v }
  | .skipAllCombatNextTurn v => { pl with skipAllCombatNextTurn := v }
  | .skipAllCombatThisTurn v => { pl with skipAllCombatThisTurn := v }
  | .addBuddyListType sub =>
    if pl.buddyList.contains sub then pl
    else { pl with buddyList := pl.buddyList.push sub }
  | .hasTheBall v => { pl with hasTheBall := v }
  | .lastChosenAnchor v => { pl with lastChosenAnchor := v }
  | .addCommanderColorIdentity c =>
    { pl with commanderColorIdentity := pl.commanderColorIdentity.insert c }

theorem applyChange_id (pl : Player) (c : PlayerChange) :
    (pl.applyChange c).id = pl.id := by
  cases c with
  | addParadigmResolvedName name =>
    simp only [applyChange]
    split <;> rfl
  | addBuddyListType sub =>
    simp only [applyChange]
    split <;> rfl
  | _ => rfl

end Player

namespace ProposedSpell

@[noinline] private def applyChangeCostCore (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .cost v => { p with cost := v }
  | .reduceCostBy mc => { p with cost := p.cost.reduceByCost mc }
  | .tapped v => { p with tapped := v }
  | .pushTapped id => { p with tapped := p.tapped.push id }
  | .needsSacrificeOther v => { p with needsSacrificeOther := v }
  | .needsDiscardCard v => { p with needsDiscardCard := v }
  | .needsJumpStartDiscard v => { p with needsJumpStartDiscard := v }
  | .chosenAltCast v => { p with chosenAltCast := v }
  | _ => p

@[noinline] private def applyChangeAltCast (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .morphAnnounced v => { p with morphAnnounced := v }
  | .impendingAnnounced v => { p with impendingAnnounced := v }
  | .altCostAnnounced v => { p with altCostAnnounced := v }
  | .altCostSpec v => { p with altCostSpec? := v }
  | .gyCastAnnounced v =>
    { p with gyCastAnnounced := v, gyCastOptions := if v then #[] else p.gyCastOptions }
  | .flashbackCostAnnounced v => { p with flashbackCostAnnounced := v }
  | .flashbackCostSpec v => { p with flashbackCostSpec? := v }
  | .harmonizeCostAnnounced v => { p with harmonizeCostAnnounced := v }
  | .harmonizeCostSpec v => { p with harmonizeCostSpec? := v }
  | .harmonizeTapDone v => { p with harmonizeTapDone := v }
  | .harmonizeTapId v => { p with harmonizeTapId? := v }
  | .flashExtraCost v => { p with flashExtraCost? := v }
  | _ => p

@[noinline] def applyChangeCostAndAlt (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .cost _ | .reduceCostBy _ | .tapped _ | .pushTapped _
  | .needsSacrificeOther _ | .needsDiscardCard _ | .needsJumpStartDiscard _ | .chosenAltCast _ =>
    applyChangeCostCore p c
  | _ => applyChangeAltCast p c

@[noinline] private def applyChangeModesCore (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .additionalSacrificeAnnounced v => { p with additionalSacrificeAnnounced := v }
  | .additionalSacrificeIds ids => { p with additionalSacrificeIds := ids }
  | .optionalBeholdAnnounced v => { p with optionalBeholdAnnounced := v }
  | .escalateAnnounced v => { p with escalateAnnounced := v }
  | .escalateTapIds ids => { p with escalateTapIds := ids }
  | .kicked v => { p with kicked := v }
  | .kickerAnnounced v => { p with kickerAnnounced := v }
  | .kickerNextIdx n => { p with kickerNextIdx := n }
  | .kickedCosts cs => { p with kickedCosts := cs }
  | .timesKicked n => { p with timesKicked := n, kicked := n > 0 }
  | .asPrototyped v => { p with asPrototyped := v }
  | .timesSquad n => { p with timesSquad := n }
  | .squadAnnounced v => { p with squadAnnounced := v }
  | _ => p

@[noinline] private def applyChangeExtraCostsA (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .timesReplicate n => { p with timesReplicate := n }
  | .replicateAnnounced v => { p with replicateAnnounced := v }
  | .timesCasualty n => { p with timesCasualty := n }
  | .casualtyAnnounced v => { p with casualtyAnnounced := v }
  | .casualtyPendingIdx n => { p with casualtyPendingIdx := n }
  | .casualtySacrificeIds ids => { p with casualtySacrificeIds := ids }
  | .bargained v => { p with bargained := v }
  | .bargainAnnounced v => { p with bargainAnnounced := v }
  | .bargainSacrificeId v => { p with bargainSacrificeId := v }
  | .offeringAnnounced v => { p with offeringAnnounced := v }
  | .offeringPaid v => { p with offeringPaid := v }
  | .offeringSacrificeId v => { p with offeringSacrificeId? := v }
  | .offeringManaReduction v => { p with offeringManaReduction? := v }
  | .offeringRequiredForFlash v => { p with offeringRequiredForFlash := v }
  | .timesConspire n => { p with timesConspire := n }
  | .conspireAnnounced v => { p with conspireAnnounced := v }
  | .conspirePendingIdx n => { p with conspirePendingIdx := n }
  | .conspireTapIds ids => { p with conspireTapIds := ids }
  | _ => p

@[noinline] private def applyChangeExtraCostsB (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .needsBlight n => { p with needsBlight := n }
  | .optionalBlightAnnounced v => { p with optionalBlightAnnounced := v }
  | .needsBeholdCount n => { p with needsBeholdCount := n }
  | .needsBeholdExile v => { p with needsBeholdExile := v }
  | .needsBeholdChosen ids => { p with needsBeholdChosen := ids }
  | .needsChooseTypeBehold n => { p with needsChooseTypeBehold := n }
  | .optionalChooseTypeBeholdAnnounced v => { p with optionalChooseTypeBeholdAnnounced := v }
  | .giftTo v => { p with giftTo := v }
  | .giftAnnounced v => { p with giftAnnounced := v }
  | .additionalGeneric v => { p with additionalGeneric := v }
  | .needsBehold v => { p with needsBehold := v }
  | .optionalCollectEvidenceAnnounced v => { p with optionalCollectEvidenceAnnounced := v }
  | .needsCollectEvidence v => { p with needsCollectEvidence := v }
  | .payLife v => { p with payLife := v }
  | _ => p

@[noinline] private def applyChangeExtraCosts (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .timesReplicate _ | .replicateAnnounced _ | .timesCasualty _ | .casualtyAnnounced _
  | .casualtyPendingIdx _ | .casualtySacrificeIds _ | .bargained _ | .bargainAnnounced _ | .bargainSacrificeId _
  | .offeringAnnounced _ | .offeringPaid _ | .offeringSacrificeId _ | .offeringManaReduction _ | .offeringRequiredForFlash _ | .timesConspire _
  | .conspireAnnounced _ | .conspirePendingIdx _ | .conspireTapIds _ =>
    applyChangeExtraCostsA p c
  | _ => applyChangeExtraCostsB p c

@[noinline] def applyChangeModesAndExtra (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .additionalSacrificeAnnounced _ | .additionalSacrificeIds _
  | .optionalBeholdAnnounced _ | .escalateAnnounced _ | .escalateTapIds _
  | .kicked _ | .kickerAnnounced _ | .kickerNextIdx _ | .kickedCosts _ | .timesKicked _ | .asPrototyped _ | .timesSquad _
  | .squadAnnounced _ =>
    applyChangeModesCore p c
  | _ => applyChangeExtraCosts p c

@[noinline] private def applyChangeTeamworkCore (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .teamworkPaid v => { p with teamworkPaid := v }
  | .teamworkAnnounced v => { p with teamworkAnnounced := v }
  | .teamworkCreatures v => { p with teamworkCreatures := v }
  | .teamworkNeed v => { p with teamworkNeed := v }
  | .alternativeCost v => { p with alternativeCost := v }
  | .origPerm v => { p with origPerm := v }
  | .loyaltyPaid v => { p with loyaltyPaid := v }
  | .untapSourcePaid v => { p with untapSourcePaid := v }
  | _ => p

@[noinline] private def applyChangeAssistCore (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .choiceCostPaid v => { p with choiceCostPaid := v }
  | .assistAnnounced v => { p with assistAnnounced := v }
  | .assistPaymentDone v => { p with assistPaymentDone := v }
  | .assistPaidGeneric n => { p with assistPaidGeneric := n }
  | .assistedBy v => { p with assistedBy? := v }
  | .overloadAnnounced v => { p with overloadAnnounced := v }
  | .cleaveAnnounced v => { p with cleaveAnnounced := v }
  | _ => p

@[noinline] private def applyChangeDelveAndMiscA (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .overloaded v => { p with overloaded := v }
  | .cleaved v => { p with cleaved := v }
  | .delveDone v => { p with delveDone := v }
  | .delveExiled n => { p with delveExiled := n }
  | .altCostSourceId v => { p with altCostSourceId? := v }
  | .freeColorlessAnnounced v => { p with freeColorlessAnnounced := v }
  | .webSlingingAnnounced v => { p with webSlingingAnnounced := v }
  | .entwineAnnounced v => { p with entwineAnnounced := v }
  | .entwined v => { p with entwined := v }
  | .entwineNextIdx n => { p with entwineNextIdx := n }
  | .entwineCostSpecs v => { p with entwineCostSpecs := v }
  | .entwinePendingCostSpec v => { p with entwinePendingCostSpec? := v }
  | .entwinePayLife n => { p with entwinePayLife := n }
  | .announcedUnattachId id => { p with announcedUnattachId := id }
  | .bestowAnnounced v => { p with bestowAnnounced := v }
  | .grantDieExileGainLife v => { p with grantDieExileGainLife? := v }
  | _ => p

@[noinline] private def applyChangeDelveAndMiscB (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .discardCardPred v => { p with discardCardPred? := v }
  | .staticGyOnceSourceId v => { p with staticGyOnceSourceId? := v }
  | .staticEnterCounter v => { p with staticEnterCounter? := v }
  | .staticEnterAddSubtype v => { p with staticEnterAddSubtype? := v }
  | .consumedGyRuleEffectId v => { p with consumedGyRuleEffectId? := v }
  | .gyCastChoseNormalStatic v => { p with gyCastChoseNormalStatic := v }
  | .sneakCostAnnounced v => { p with sneakCostAnnounced := v }
  | .sneakCost v => { p with sneakCost? := v }
  | .muldrothaSlot v => { p with muldrothaSlot? := v }
  | .muldrothaSlotAnnounced v => { p with muldrothaSlotAnnounced := v }
  | .muldrothaCandidates v => { p with muldrothaCandidates := v }
  | .augurySlot v => { p with augurySlot? := v }
  | .augurySlotAnnounced v => { p with augurySlotAnnounced := v }
  | .auguryCandidates v => { p with auguryCandidates := v }
  | .waterbendGenericCap n => { p with waterbendGenericCap := n }
  | .waterbendActive v => { p with waterbendActive := v }
  | .waterbendTapIds ids => { p with waterbendTapIds := ids }
  | _ => p

@[noinline] private def applyChangeDelveAndMiscC (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .waterbendDone v => { p with waterbendDone := v }
  | .optionalWaterbendAnnounced v => { p with optionalWaterbendAnnounced := v }
  | .optionalWaterbendPaid v => { p with optionalWaterbendPaid := v }
  | .castAnyTypeMana v => { p with castAnyTypeMana := v }
  | .chosenTargetChooser v => { p with chosenTargetChooser? := v }
  | .warpAnnounced v => { p with warpAnnounced := v }
  | .warpCost v => { p with warpCost? := v }
  | .warpCostOptions opts => { p with warpCostOptions := opts }
  | .blitzAnnounced v => { p with blitzAnnounced := v }
  | .blitzCost v => { p with blitzCost? := v }
  | .blitzCostOptions opts => { p with blitzCostOptions := opts }
  | _ => p

@[noinline] private def applyChangeDelveAndMiscD (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .dashAnnounced v => { p with dashAnnounced := v }
  | .dashCostOptions opts => { p with dashCostOptions := opts }
  | .moreThanMeetsTheEyeAnnounced v => { p with moreThanMeetsTheEyeAnnounced := v }
  | .moreThanMeetsTheEyeCostOptions opts => { p with moreThanMeetsTheEyeCostOptions := opts }
  | .allowConverted v => { p with allowConverted := v }
  | .mustCastConverted v => { p with mustCastConverted := v }
  | .spectacleAnnounced v => { p with spectacleAnnounced := v }
  | .spectacleCostOptions opts => { p with spectacleCostOptions := opts }
  | .freerunningAnnounced v => { p with freerunningAnnounced := v }
  | .freerunningCostOptions opts => { p with freerunningCostOptions := opts }
  | .surgeAnnounced v => { p with surgeAnnounced := v }
  | .surgeCostOptions opts => { p with surgeCostOptions := opts }
  | .prowlAnnounced v => { p with prowlAnnounced := v }
  | .prowlCostOptions opts => { p with prowlCostOptions := opts }
  | .lifeSubCursor n => { p with lifeSubCursor := n }
  | .grantCreatureHasteAndEndStepSacrifice v => { p with grantCreatureHasteAndEndStepSacrifice := v }
  | .permEntersTapped v => { p with permEntersTapped := v }
  | .staticGrantHaste v => { p with staticGrantHaste := v }
  | .chosenCostObjects ids => { p with chosenCostObjects := ids }
  | .chooseObjectCostDone v => { p with chooseObjectCostDone := v }
  | .emergeAnnounced v => { p with emergeAnnounced := v }
  | .emergeCost v => { p with emergeCost? := v }
  | .emergeCostOptions opts => { p with emergeCostOptions := opts }
  | .emergeSacrificeId v => { p with emergeSacrificeId? := v }
  | .disturbCost v => { p with disturbCost? := v }
  | .castingDisturb v => { p with castingDisturb := v }
  | .spliceAnnounced v => { p with spliceAnnounced := v }
  | .splicedCardIds ids => { p with splicedCardIds := ids }
  | .splicedCostSpecs cs => { p with splicedCostSpecs := cs }
  | .escalateDiscardIds ids => { p with escalateDiscardIds := ids }
  | .escalateCostSpecs v => { p with escalateCostSpecs := v }
  | .escalatePendingCostSpec v => { p with escalatePendingCostSpec? := v }
  | .escalatePayLife n => { p with escalatePayLife := n }
  | .madnessCast v => { p with madnessCast := v }
  | .lateChooseX v => { p with lateChooseX := v }
  | .timesOffspring n => { p with timesOffspring := n }
  | .offspringAnnounced v => { p with offspringAnnounced := v }
  | .offspringPendingIdx n => { p with offspringPendingIdx := n }
  | .offspringPaidSpecs specs => { p with offspringPaidSpecs := specs }
  | .additionalChoiceMana mc => { p with additionalChoiceMana := mc }
  | .needsForage v => { p with needsForage := v }
  | .sacrificeOtherPred pred => { p with sacrificeOtherPred? := pred }
  | .additionalChoiceCostSpec cs => { p with additionalChoiceCostSpec? := cs }
  | .buybackAnnounced v => { p with buybackAnnounced := v }
  | .buybackPaid v => { p with buybackPaid := v }
  | .buybackNextIdx n => { p with buybackNextIdx := n }
  | .buybackCostSpecs v => { p with buybackCostSpecs := v }
  | .buybackPendingCostSpec v => { p with buybackPendingCostSpec? := v }
  | .buybackPayLife n => { p with buybackPayLife := n }
  | .mutateAnnounced v => { p with mutateAnnounced := v }
  | .mutateCost v => { p with mutateCost? := v }
  | .mutateCostOptions opts => { p with mutateCostOptions := opts }
  | .staticAltCostOptions opts => { p with staticAltCostOptions := opts }
  | .clearActivationNonManaCosts =>
    { p with
      activation := p.activation.map fun ab => { ab with cost := CostSpec.ofMana ManaCost.zero }
      tapSource := false
      untapSource := false
      sacrificeSource := false
      needsSacrificeOther := false
      sacrificeOtherPred? := none
      additionalChoiceCostSpec? := none
      payLife := 0
      discardSource := false
      removePlusOneX := false
      waterbendActive := false
      waterbendGenericCap := 0
      announcedUnattachId := none }
  | _ => p

@[noinline] private def applyChangeDelveAndMisc (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .overloaded _ | .cleaved _ | .delveDone _ | .delveExiled _ | .altCostSourceId _
  | .freeColorlessAnnounced _ | .webSlingingAnnounced _
  | .entwineAnnounced _ | .entwined _ | .entwineNextIdx _ | .entwineCostSpecs _
  | .entwinePendingCostSpec _ | .entwinePayLife _ | .announcedUnattachId _
  | .bestowAnnounced _ | .grantDieExileGainLife _ =>
    applyChangeDelveAndMiscA p c
  | .discardCardPred _ | .staticGyOnceSourceId _ | .staticEnterCounter _
  | .staticEnterAddSubtype _ | .consumedGyRuleEffectId _ | .gyCastChoseNormalStatic _
  | .sneakCostAnnounced _ | .sneakCost _ | .muldrothaSlot _
  | .muldrothaSlotAnnounced _ | .muldrothaCandidates _
  | .augurySlot _ | .augurySlotAnnounced _ | .auguryCandidates _
  | .waterbendGenericCap _ | .waterbendActive _ | .waterbendTapIds _ =>
    applyChangeDelveAndMiscB p c
  | .waterbendDone _ | .optionalWaterbendAnnounced _ | .optionalWaterbendPaid _
  | .castAnyTypeMana _ | .chosenTargetChooser _
  | .warpAnnounced _ | .warpCost _ | .warpCostOptions _
  | .blitzAnnounced _ | .blitzCost _ | .blitzCostOptions _ =>
    applyChangeDelveAndMiscC p c
  | _ => applyChangeDelveAndMiscD p c

@[noinline] def applyChangeTeamworkAndAssist (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .teamworkPaid _ | .teamworkAnnounced _ | .teamworkCreatures _
  | .teamworkNeed _ | .alternativeCost _ | .origPerm _ | .loyaltyPaid _ | .untapSourcePaid _ =>
    applyChangeTeamworkCore p c
  | .choiceCostPaid _ | .assistAnnounced _ | .assistPaymentDone _
  | .assistPaidGeneric _ | .assistedBy _ | .overloadAnnounced _ | .cleaveAnnounced _ =>
    applyChangeAssistCore p c
  | _ => applyChangeDelveAndMisc p c

/-- Apply one `ProposalChange` in isolation (CR 601.2f–h). -/
def applyChange (p : ProposedSpell) (c : ProposalChange) : ProposedSpell :=
  match c with
  | .cost _ | .reduceCostBy _ | .tapped _ | .pushTapped _
  | .needsSacrificeOther _ | .needsDiscardCard _ | .needsJumpStartDiscard _ | .chosenAltCast _
  | .morphAnnounced _ | .impendingAnnounced _ | .altCostAnnounced _
  | .altCostSpec _ | .gyCastAnnounced _ | .flashbackCostAnnounced _
  | .flashbackCostSpec _ | .harmonizeCostAnnounced _ | .harmonizeCostSpec _
  | .harmonizeTapDone _ | .harmonizeTapId _ | .flashExtraCost _ =>
    applyChangeCostAndAlt p c
  | .additionalSacrificeAnnounced _ | .additionalSacrificeIds _
  | .optionalBeholdAnnounced _ | .escalateAnnounced _ | .escalateTapIds _
  | .kicked _ | .kickerAnnounced _ | .kickerNextIdx _ | .kickedCosts _ | .timesKicked _ | .asPrototyped _ | .timesSquad _
  | .squadAnnounced _ | .timesReplicate _ | .replicateAnnounced _
  | .timesCasualty _ | .casualtyAnnounced _ | .casualtyPendingIdx _ | .casualtySacrificeIds _
  | .bargained _ | .bargainAnnounced _ | .bargainSacrificeId _
  | .offeringAnnounced _ | .offeringPaid _ | .offeringSacrificeId _ | .offeringManaReduction _ | .offeringRequiredForFlash _
  | .timesConspire _ | .conspireAnnounced _ | .conspirePendingIdx _ | .conspireTapIds _
  | .needsBlight _ | .optionalBlightAnnounced _
  | .needsBeholdCount _ | .needsBeholdExile _ | .needsBeholdChosen _
  | .needsChooseTypeBehold _ | .optionalChooseTypeBeholdAnnounced _
  | .giftTo _ | .giftAnnounced _ | .additionalGeneric _ | .needsBehold _
  | .optionalCollectEvidenceAnnounced _ | .needsCollectEvidence _
  | .payLife _ =>
    applyChangeModesAndExtra p c
  | .teamworkPaid _ | .teamworkAnnounced _ | .teamworkCreatures _
  | .teamworkNeed _ | .alternativeCost _ | .origPerm _ | .loyaltyPaid _ | .untapSourcePaid _
  | .choiceCostPaid _ | .assistAnnounced _ | .assistPaymentDone _
  | .assistPaidGeneric _ | .assistedBy _ | .overloadAnnounced _ | .cleaveAnnounced _
  | .overloaded _ | .cleaved _ | .delveDone _ | .delveExiled _ | .altCostSourceId _
  | .freeColorlessAnnounced _ | .webSlingingAnnounced _
  | .entwineAnnounced _ | .entwined _ | .entwineNextIdx _ | .entwineCostSpecs _
  | .entwinePendingCostSpec _ | .entwinePayLife _ | .announcedUnattachId _
  | .bestowAnnounced _ | .grantDieExileGainLife _
  | .discardCardPred _ | .staticGyOnceSourceId _
  | .staticEnterCounter _ | .staticEnterAddSubtype _ | .consumedGyRuleEffectId _ | .gyCastChoseNormalStatic _ | .sneakCostAnnounced _ | .sneakCost _
  | .muldrothaSlot _ | .muldrothaSlotAnnounced _ | .muldrothaCandidates _
  | .augurySlot _ | .augurySlotAnnounced _ | .auguryCandidates _
  | .waterbendGenericCap _ | .waterbendActive _ | .waterbendTapIds _
  | .waterbendDone _ | .optionalWaterbendAnnounced _ | .optionalWaterbendPaid _
  | .castAnyTypeMana _ | .chosenTargetChooser _
  | .warpAnnounced _ | .warpCost _ | .warpCostOptions _
  | .blitzAnnounced _ | .blitzCost _ | .blitzCostOptions _
  | .dashAnnounced _ | .dashCostOptions _ | .spectacleAnnounced _ | .spectacleCostOptions _
  | .moreThanMeetsTheEyeAnnounced _ | .moreThanMeetsTheEyeCostOptions _ | .allowConverted _ | .mustCastConverted _
  | .freerunningAnnounced _ | .freerunningCostOptions _
  | .surgeAnnounced _ | .surgeCostOptions _
  | .prowlAnnounced _ | .prowlCostOptions _ | .lifeSubCursor _
  | .grantCreatureHasteAndEndStepSacrifice _ | .permEntersTapped _ | .staticGrantHaste _
  | .chosenCostObjects _ | .chooseObjectCostDone _
  | .emergeAnnounced _ | .emergeCost _ | .emergeCostOptions _ | .emergeSacrificeId _
  | .disturbCost _ | .castingDisturb _ | .spliceAnnounced _
  | .splicedCardIds _ | .splicedCostSpecs _ | .escalateDiscardIds _
  | .escalateCostSpecs _ | .escalatePendingCostSpec _ | .escalatePayLife _ | .madnessCast _
  | .lateChooseX _ | .timesOffspring _ | .offspringAnnounced _
  | .offspringPendingIdx _ | .offspringPaidSpecs _
  | .additionalChoiceMana _ | .needsForage _
  | .sacrificeOtherPred _ | .additionalChoiceCostSpec _
  | .buybackAnnounced _ | .buybackPaid _ | .buybackNextIdx _
  | .buybackCostSpecs _ | .buybackPendingCostSpec _ | .buybackPayLife _
  | .mutateAnnounced _ | .mutateCost _ | .mutateCostOptions _
  | .staticAltCostOptions _ | .clearActivationNonManaCosts =>
    applyChangeTeamworkAndAssist p c

theorem applyChange_caster (p : ProposedSpell) (c : ProposalChange) :
    (p.applyChange c).caster = p.caster := by
  cases c <;> rfl

theorem applyChange_spellId (p : ProposedSpell) (c : ProposalChange) :
    (p.applyChange c).spellId = p.spellId := by
  cases c <;> rfl

theorem applyChange_original (p : ProposedSpell) (c : ProposalChange) :
    (p.applyChange c).original = p.original := by
  cases c <;> rfl

theorem applyChange_kind (p : ProposedSpell) (c : ProposalChange) :
    (p.applyChange c).kind = p.kind := by
  cases c <;> rfl

end ProposedSpell

end Mtg.Engine
