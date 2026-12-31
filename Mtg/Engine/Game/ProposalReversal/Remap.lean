import Mtg.Engine.Card.AstTransform
import Mtg.Engine.Game.Event.Tasks

/-!
# Pure CR 734.1 Proposal Reversal ID-Remapping Tables (`Game.ProposalReversal.Remap`)

Pure `ObjectId` / `EffectId` remapping tables (`resolveProposalRevId`,
`resolveProposalEffId`, `remapProposal*`) applied to kept events and state
frames during CR 734.1 illegal-proposal reversal, depending only on
`Game.Event.Tasks`.
-/

namespace Mtg.Engine
namespace Game

def resolveProposalRevId (m : Array (ObjectId × ObjectId)) (oid : ObjectId) : ObjectId :=
  match m.findSomeRev? (fun (afterId, origId) =>
      if afterId == oid then some origId else none) with
  | some origId => origId
  | none => oid

def resolveProposalEffId (m : Array (EffectId × EffectId)) (eid : EffectId) : EffectId :=
  match m.findSomeRev? (fun (rawEid, actualEid) =>
      if rawEid == eid then some actualEid else none) with
  | some actualEid => actualEid
  | none => eid

def remapProposalAttackTarget (ro : ObjectId → ObjectId) : AttackTarget → AttackTarget
  | .player p => .player p
  | .planeswalker pw => .planeswalker (ro pw)
  | .battle b => .battle (ro b)

def remapProposalTarget (ro : ObjectId → ObjectId) : Target → Target
  | .player p => .player p
  | .permanent id => .permanent (ro id)
  | .card id => .card (ro id)

def remapProposalStatus (ro : ObjectId → ObjectId) (s : Status) : Status :=
  { s with
    attackingTarget := s.attackingTarget.map (remapProposalAttackTarget ro)
    blocking := s.blocking.map ro
    phasedWith := s.phasedWith.map ro }

def remapProposalPlayPerm (ro : ObjectId → ObjectId) (p : PlayPermission) : PlayPermission :=
  { p with
    prepareSource := p.prepareSource.map ro
    onceSourceId? := p.onceSourceId?.map ro
    dealDamageSourceId? := p.dealDamageSourceId?.map ro
    requireCondition? := p.requireCondition?.map fun (c, sid?) => (c, sid?.map ro) }

private def hasBoundTokenCreatorFold : AstFold Bool := {
  expr := {
    shortCircuit := id
    onObjectExpr := fun
      | .tokenCreator (some _), _ => true
      | _, acc => acc
  }
}

private def hasBoundTokenCreatorSubFace (sf : SubFace) : Bool :=
  let f := hasBoundTokenCreatorFold
  let acc := f.foldArray f.foldKeywordAbility false sf.keywords
  let acc := f.foldOption f.foldSpellAbility acc sf.spellAbility
  let acc := f.foldArray f.foldActivatedAbility acc sf.activatedAbilities
  let acc := f.foldArray f.foldTriggeredAbility acc sf.triggeredAbilities
  f.foldArray f.foldStaticAbility acc sf.staticAbilities

private def hasBoundTokenCreatorAux : Nat → CardDef → Bool
  | 0, _ => false
  | fuel + 1, c =>
    let f := hasBoundTokenCreatorFold
    let acc := f.foldArray f.foldKeywordAbility false c.keywords
    let acc := f.foldOption f.foldSpellAbility acc c.spellAbility
    let acc := f.foldArray f.foldActivatedAbility acc c.activatedAbilities
    let acc := f.foldArray f.foldTriggeredAbility acc c.triggeredAbilities
    let acc := f.foldArray f.foldStaticAbility acc c.staticAbilities
    let acc := if acc then true else c.subFaces.any hasBoundTokenCreatorSubFace
    if acc then true
    else match c.otherFace with
      | some back => hasBoundTokenCreatorAux fuel back
      | none => false

def remapTokenCreatorTransform (ro : ObjectId → ObjectId) : AstTransform := {
  expr := {
    onObjectExpr := fun
      | .tokenCreator (some raw) => .tokenCreator (some (ro ⟨raw⟩).raw)
      | oe => oe
  }
}

def remapProposalSubFace (tr : AstTransform) (sf : SubFace) : SubFace :=
  { sf with
    keywords := sf.keywords.map tr.mapKeywordAbility
    spellAbility := sf.spellAbility.map tr.mapSpellAbility
    activatedAbilities := sf.activatedAbilities.map tr.mapActivatedAbility
    triggeredAbilities := sf.triggeredAbilities.map tr.mapTriggeredAbility
    staticAbilities := sf.staticAbilities.map tr.mapStaticAbility }

def remapProposalCardDefAux (tr : AstTransform) : Nat → CardDef → CardDef
  | 0, c => c
  | fuel + 1, c =>
    { c with
      keywords := c.keywords.map tr.mapKeywordAbility
      spellAbility := c.spellAbility.map tr.mapSpellAbility
      activatedAbilities := c.activatedAbilities.map tr.mapActivatedAbility
      triggeredAbilities := c.triggeredAbilities.map tr.mapTriggeredAbility
      staticAbilities := c.staticAbilities.map tr.mapStaticAbility
      subFaces := c.subFaces.map (remapProposalSubFace tr)
      otherFace := c.otherFace.map (remapProposalCardDefAux tr fuel) }

def remapProposalCardDef (ro : ObjectId → ObjectId) (c : CardDef) : CardDef :=
  if !hasBoundTokenCreatorAux 2 c then c
  else remapProposalCardDefAux (remapTokenCreatorTransform ro) 2 c

def remapProposalAbilitySet (ro : ObjectId → ObjectId) (add : AbilitySet) : AbilitySet :=
  let f := hasBoundTokenCreatorFold
  let hasBound :=
    let acc := f.foldArray f.foldKeywordAbility false add.keywords
    let acc := f.foldArray f.foldActivatedAbility acc add.activatedAbilities
    let acc := f.foldArray f.foldTriggeredAbility acc add.triggeredAbilities
    f.foldArray f.foldStaticAbility acc add.staticAbilities
  let base := { add with
    boundStepEnv := add.boundStepEnv.map fun (vid, out) =>
      (vid, { out with objects := out.objects.map ro }) }
  if !hasBound then base
  else
    let tr := remapTokenCreatorTransform ro
    { base with
      keywords := base.keywords.map tr.mapKeywordAbility
      activatedAbilities := base.activatedAbilities.map tr.mapActivatedAbility
      triggeredAbilities := base.triggeredAbilities.map tr.mapTriggeredAbility
      staticAbilities := base.staticAbilities.map tr.mapStaticAbility }

def remapProposalGameObjNoId (ro : ObjectId → ObjectId) (o : GameObject) : GameObject :=
  { o with
    printed := remapProposalCardDef ro o.printed
    status := remapProposalStatus ro o.status
    sourceId := o.sourceId.map ro
    attachedTo := o.attachedTo.map ro
    attachedEventIdx := o.attachedEventIdx.map (fun (hid, idx) => (ro hid, idx))
    linkedExile := o.linkedExile.map ro
    leaveTriggerExile := o.leaveTriggerExile.map ro
    linkedObjects := o.linkedObjects.map ro
    triggerCauseId := o.triggerCauseId.map ro
    triggerCauseStatus := o.triggerCauseStatus.map (remapProposalStatus ro)
    triggerCauseIds := o.triggerCauseIds.map ro
    exiledBy := o.exiledBy.map ro
    exilePlayPermissions := o.exilePlayPermissions.map (·.map (remapProposalPlayPerm ro)) }

def remapProposalGameObj (ro : ObjectId → ObjectId) (o : GameObject) : GameObject :=
  { remapProposalGameObjNoId ro o with id := ro o.id }

def remapProposalEventObjNoId (ro : ObjectId → ObjectId) (eo : EventObject) : EventObject :=
  { eo with
    printed := eo.printed.map (remapProposalCardDef ro)
    copiable := eo.copiable.map (remapProposalCardDef ro)
    blockingIds := eo.blockingIds.map ro
    attachedTo := eo.attachedTo.map ro
    attackingTarget := eo.attackingTarget.map (remapProposalAttackTarget ro) }

def remapProposalEventObj (ro : ObjectId → ObjectId) (eo : EventObject) : EventObject :=
  { remapProposalEventObjNoId ro eo with id := eo.id.map ro }

def remapProposalRepEffKind (ro : ObjectId → ObjectId) :
    ReplacementEffectKind → ReplacementEffectKind
  | .entersUntappedBehold bid sub => .entersUntappedBehold (ro bid) sub
  | .entersUntappedRevealHand rid => .entersUntappedRevealHand (ro rid)
  | .entersTappedAndAttacking tgt? => .entersTappedAndAttacking (tgt?.map (remapProposalAttackTarget ro))
  | .entersAsCopyCreatureUntilEot tid => .entersAsCopyCreatureUntilEot (ro tid)
  | .mimeoplasmExileCopy c1 c2 => .mimeoplasmExileCopy (ro c1) (ro c2)
  | .asEntersAttachAura hid => .asEntersAttachAura (ro hid)
  | .dredgeDraw cid n => .dredgeDraw (ro cid) n
  | .devourSacrifice instIdx sacId => .devourSacrifice instIdx (ro sacId)
  | .amplifyReveal instIdx cardId => .amplifyReveal instIdx (ro cardId)
  | .entersRemovingAllCounters chosen => .entersRemovingAllCounters (chosen.map ro)
  | .entersExilingCardsForCounters chosen => .entersExilingCardsForCounters (chosen.map ro)
  | .entersDiscardingForKeywordCounters chosen => .entersDiscardingForKeywordCounters (chosen.map ro)
  | .asEntersBounceForCounters bid => .asEntersBounceForCounters (ro bid)
  | .replaceTokensWithChosenCreatureCopy tid => .replaceTokensWithChosenCreatureCopy (ro tid)
  | k => k

def remapProposalRepId (ro : ObjectId → ObjectId) (r : ReplacementId) : ReplacementId :=
  { r with
    kind := remapProposalRepEffKind ro r.kind
    object := r.object.map ro
    grantor := r.grantor.map ro }

def remapProposalRepKind (ro : ObjectId → ObjectId) : ReplacementKind → ReplacementKind
  | .entersTappedSelf oid => .entersTappedSelf (ro oid)
  | .entersUntappedPayLife oid l => .entersUntappedPayLife (ro oid) l
  | .entersTappedDeclinePayLife oid => .entersTappedDeclinePayLife (ro oid)
  | .entersUntappedBehold oid bid s => .entersUntappedBehold (ro oid) (ro bid) s
  | .entersTappedDeclineBehold oid => .entersTappedDeclineBehold (ro oid)
  | .entersUntappedRevealHand oid rid => .entersUntappedRevealHand (ro oid) (ro rid)
  | .entersTappedDeclineRevealHand oid => .entersTappedDeclineRevealHand (ro oid)
  | .mayEnterTappedGetCounters oid k n => .mayEnterTappedGetCounters (ro oid) k n
  | .declineMayEnterTappedGetCounters oid => .declineMayEnterTappedGetCounters (ro oid)
  | .asEntersChooseColor oid c => .asEntersChooseColor (ro oid) c
  | .asEntersChooseTwoColors oid c1 c2 => .asEntersChooseTwoColors (ro oid) c1 c2
  | .asEntersBuddyList oid sub => .asEntersBuddyList (ro oid) sub
  | .asEntersChooseCreatureType oid s => .asEntersChooseCreatureType (ro oid) s
  | .asEntersChoosePlaneswalkerType oid s => .asEntersChoosePlaneswalkerType (ro oid) s
  | .asEntersChooseOdd oid o => .asEntersChooseOdd (ro oid) o
  | .asEntersChooseCardName oid n => .asEntersChooseCardName (ro oid) n
  | .asEntersChooseCardType oid t => .asEntersChooseCardType (ro oid) t
  | .asEntersChooseBasicLandType oid s => .asEntersChooseBasicLandType (ro oid) s
  | .asEntersChooseAnchor oid a => .asEntersChooseAnchor (ro oid) a
  | .asEntersChooseNumber oid n => .asEntersChooseNumber (ro oid) n
  | .asEntersPayLife oid n => .asEntersPayLife (ro oid) n
  | .entersUntapped oid => .entersUntapped (oid.map ro)
  | .entersTappedAndAttacking oid tgt? =>
    .entersTappedAndAttacking (oid.map ro) (tgt?.map (remapProposalAttackTarget ro))
  | .saveFromDestroyRemoveCounters oid k => .saveFromDestroyRemoveCounters (ro oid) k
  | .entersWithCountersSelf oid k a => .entersWithCountersSelf (ro oid) k a
  | .entersWithChosenCounter oid instIdx k a isEsc => .entersWithChosenCounter (ro oid) instIdx k a isEsc
  | .entersUnderControl oid c => .entersUnderControl (oid.map ro) c
  | .entersAsCopy oid t => .entersAsCopy (oid.map ro) (remapProposalCardDef ro t)
  | .entersAsCopyCreatureUntilEot oid tid => .entersAsCopyCreatureUntilEot (ro oid) (ro tid)
  | .declineEntersAsCopy oid => .declineEntersAsCopy (ro oid)
  | .entersBackFaceUp oid => .entersBackFaceUp (oid.map ro)
  | .asEntersAttachAura oid hid => .asEntersAttachAura (ro oid) (ro hid)
  | .entersWithExtraCounters oid k a => .entersWithExtraCounters (oid.map ro) k a
  | .modifyCountersPut oid k a m sc? bp? eo ip => .modifyCountersPut (oid.map ro) k a m sc? bp? eo ip
  | .exileInsteadOfStackLeave oid => .exileInsteadOfStackLeave (oid.map ro)
  | .reboundExile oid p => .reboundExile (ro oid) p
  | .buybackReturnToHand oid => .buybackReturnToHand (ro oid)
  | .adventureExile oid p => .adventureExile (ro oid) p
  | .omenShuffle oid => .omenShuffle (ro oid)
  | .exileInsteadOfGraveyard oid w wc? ownerOnly includeTokens =>
    .exileInsteadOfGraveyard (oid.map ro) w wc? ownerOnly includeTokens
  | .exileSpellOnResolve oid wc? bp lts? cc gs => .exileSpellOnResolve (ro oid) wc? bp (lts?.map ro) cc gs
  | .mimeoplasmExileCopy oid cid pid ccard cnt =>
    .mimeoplasmExileCopy (ro oid) (ro cid) (ro pid) (remapProposalCardDef ro ccard) cnt
  | .shieldCounterDestroy oid => .shieldCounterDestroy (ro oid)
  | .addNoncombatDamage src b => .addNoncombatDamage (src.map ro) b
  | .multiplyDamage src f => .multiplyDamage (src.map ro) f
  | .stunCounterUntap oid => .stunCounterUntap (ro oid)
  | .untapStepRemoveCounterInstead oid srcTs occ k => .untapStepRemoveCounterInstead (ro oid) srcTs occ k
  | .dredgeDraw p cid n => .dredgeDraw p (ro cid) n
  | .redirectDamageToPermanent fr oid p fo? rem? => .redirectDamageToPermanent fr (ro oid) p (fo?.map ro) rem?
  | .redirectDamageFromSource sid toP cb nt => .redirectDamageFromSource (ro sid) toP cb nt
  | .replaceDamageWithCounters oid k => .replaceDamageWithCounters (ro oid) k
  | .exileIfLeavesBattlefield oid => .exileIfLeavesBattlefield (ro oid)
  | .regenerateDestroy oid => .regenerateDestroy (ro oid)
  | .umbraArmorDestroy oid aid => .umbraArmorDestroy (ro oid) (ro aid)
  | .devourSacrifice oid instIdx sacId => .devourSacrifice (ro oid) instIdx (ro sacId)
  | .devourDone oid instIdx devourN => .devourDone (ro oid) instIdx devourN
  | .riotPlusOneCounter oid instIdx => .riotPlusOneCounter (ro oid) instIdx
  | .riotHaste oid instIdx => .riotHaste (ro oid) instIdx
  | .unleashPlusOneCounter oid instIdx => .unleashPlusOneCounter (ro oid) instIdx
  | .unleashDecline oid instIdx => .unleashDecline (ro oid) instIdx
  | .amplifyReveal oid instIdx cardId => .amplifyReveal (ro oid) instIdx (ro cardId)
  | .amplifyDone oid instIdx amplifyN => .amplifyDone (ro oid) instIdx amplifyN
  | .entersRemovingAllCounters oid sc k m chosen =>
    .entersRemovingAllCounters (ro oid) sc k m (chosen.map ro)
  | .entersExilingCardsForCounters oid k pc l chosen =>
    .entersExilingCardsForCounters (ro oid) k pc l (chosen.map ro)
  | .entersDiscardingForKeywordCounters oid kws chosen =>
    .entersDiscardingForKeywordCounters (ro oid) kws (chosen.map ro)
  | .madnessDiscard oid => .madnessDiscard (ro oid)
  | .discardSelfToBattlefield oid wc? => .discardSelfToBattlefield (ro oid) wc?
  | .asEntersChooseProtector oid p => .asEntersChooseProtector (ro oid) p
  | .asEntersChoosePlayer oid p => .asEntersChoosePlayer (ro oid) p
  | .entersWithAddedSubtypes oid subs ctrs? addTypes basePT? =>
    .entersWithAddedSubtypes (ro oid) subs ctrs? addTypes basePT?
  | .shuffleInsteadOfEnteringFromExile oid =>
    .shuffleInsteadOfEnteringFromExile (ro oid)
  | .asEntersBounceForCounters oid bid k n => .asEntersBounceForCounters (ro oid) (ro bid) k n
  | .declineAsEntersBounceForCounters oid => .declineAsEntersBounceForCounters (ro oid)
  | .replaceDrawInstr p sid ctrl repl => .replaceDrawInstr p (ro sid) ctrl repl
  | .replaceTokensWithChosenCreatureCopy p tid => .replaceTokensWithChosenCreatureCopy p (ro tid)
  | k => k

def remapProposalPrevKind (ro : ObjectId → ObjectId) : PreventionKind → PreventionKind
  | .preventAllDamageToPermanent tid combatOnly => .preventAllDamageToPermanent (ro tid) combatOnly
  | .preventAllDamageFromSource sid combatOnly => .preventAllDamageFromSource (ro sid) combatOnly
  | .protectionPreventDamage pid sid => .protectionPreventDamage (ro pid) (ro sid)
  | .shieldCounterPreventDamage oid => .shieldCounterPreventDamage (ro oid)
  | .preventNextDamageToPermanent tid n => .preventNextDamageToPermanent (ro tid) n
  | .preventAllButDamageToPermanent tid k => .preventAllButDamageToPermanent (ro tid) k
  | .preventDamagePutCounters tid k => .preventDamagePutCounters (ro tid) k
  | .preventDamageRemoveCounter tid k pd gk uc => .preventDamageRemoveCounter (ro tid) k pd gk uc
  | .preventStaticDamageToPermanent tid n => .preventStaticDamageToPermanent (ro tid) n
  | .preventHalfDamage sid rec ru => .preventHalfDamage (ro sid) rec ru
  | .preventCombatDamageToCreatureShuffle sid tid => .preventCombatDamageToCreatureShuffle (ro sid) (ro tid)
  | k => k

def remapProposalDuration (ro : ObjectId → ObjectId) : EffectDuration → EffectDuration
  | .whileSourceOnBattlefield s => .whileSourceOnBattlefield (ro s)
  | .whileTapped s => .whileTapped (ro s)
  | .whileAttached a h => .whileAttached (ro a) (ro h)
  | .untilSourceLeaves s => .untilSourceLeaves (ro s)
  | .whileSourceHasCounter s k => .whileSourceHasCounter (ro s) k
  | .whileControlledBy s p => .whileControlledBy (ro s) p
  | .whileInZone o z => .whileInZone (ro o) z
  | .untilLeaveHandOrNonUpkeep o => .untilLeaveHandOrNonUpkeep (ro o)
  | .whileEncoded ex cr => .whileEncoded (ro ex) (ro cr)
  | .whileFaceUp s => .whileFaceUp (ro s)
  | .untilControllersNextUntap o => .untilControllersNextUntap (ro o)
  | .untilAnotherExiledWith s => .untilAnotherExiledWith (ro s)
  | d => d

def remapProposalScope (ro : ObjectId → ObjectId) : ObjectScope → ObjectScope
  | .objects ids => .objects (ids.map ro)
  | s => s

def remapProposalGameRule (ro : ObjectId → ObjectId) : GameRule → GameRule
  | .cantUntap o s => .cantUntap (ro o) (ro s)
  | .cantBeBlockedByPlayer o p => .cantBeBlockedByPlayer (ro o) p
  | .cantBeBlockedExceptByHaste o => .cantBeBlockedExceptByHaste (ro o)
  | .cantBlock o => .cantBlock (ro o)
  | .goaded o g => .goaded (ro o) g
  | .cantAttackPlayer o p pw incl pwPred? => .cantAttackPlayer (ro o) p pw incl pwPred?
  | .cantBlockMatching b ctrl ap => .cantBlockMatching (ro b) ctrl ap
  | .uncounterable o => .uncounterable (ro o)
  | .commandEmblem o => .commandEmblem (ro o)
  | .extraTrigger o n => .extraTrigger (ro o) n
  | .cantBeRegenerated o => .cantBeRegenerated (ro o)
  | .returnOnOpponentMonarch o p => .returnOnOpponentMonarch (ro o) p
  | .mustAttackPlayer o p => .mustAttackPlayer (ro o) p
  | .mustBeBlockedByAll o => .mustBeBlockedByAll (ro o)
  | .mustBlockIfAble o => .mustBlockIfAble (ro o)
  | .mustBlockObject b a => .mustBlockObject (ro b) (ro a)
  | .cantActivateAbilitiesOf o um => .cantActivateAbilitiesOf (ro o) um
  | .damageCantBePrevented co sid? sp? => .damageCantBePrevented co (sid?.map ro) sp?
  | .assignsNoCombatDamage o => .assignsNoCombatDamage (ro o)
  | .cantTransform o => .cantTransform (ro o)
  | .cantAttack o => .cantAttack (ro o)
  | .detained o => .detained (ro o)
  | .mergedPermanent o => .mergedPermanent (ro o)
  | .cantPhaseIn o => .cantPhaseIn (ro o)
  | .cantBecomeTappedExceptAttacking o => .cantBecomeTappedExceptAttacking (ro o)
  | .cantBeBlockedUnlessAttackingOwner o => .cantBeBlockedUnlessAttackingOwner (ro o)
  | .mustBeBlockedByMatching o ctrl pred => .mustBeBlockedByMatching (ro o) ctrl pred
  | .cardRevealedInHand o => .cardRevealedInHand (ro o)
  | r => r

def remapProposalPlayPermSpec (ro : ObjectId → ObjectId) :
    PlayPermissionSpec → PlayPermissionSpec
  | .playFromExile o perm => .playFromExile (ro o) (remapProposalPlayPerm ro perm)
  | .flashback o c? => .flashback (ro o) c?
  | .harmonize o => .harmonize (ro o)
  | .colorlessGrant o c => .colorlessGrant (ro o) (ro c)

def remapProposalEffSpec (ro : ObjectId → ObjectId) :
    ContinuousEffectSpec → ContinuousEffectSpec
  | .layered sc (.copy card) d =>
    .layered (remapProposalScope ro sc) (.copy (remapProposalCardDef ro card)) (remapProposalDuration ro d)
  | .layered sc (.abilities add rem) d =>
    .layered (remapProposalScope ro sc) (.abilities (remapProposalAbilitySet ro add) rem) (remapProposalDuration ro d)
  | .layered sc e d => .layered (remapProposalScope ro sc) e (remapProposalDuration ro d)
  | .playerRule p (.protectionFrom q srcId? ctrl?) d =>
    .playerRule p (.protectionFrom q (srcId?.map ro) ctrl?) (remapProposalDuration ro d)
  | .playerRule p (.hexproof from? srcId? ctrl?) d =>
    .playerRule p (.hexproof from? (srcId?.map ro) ctrl?) (remapProposalDuration ro d)
  | .playerRule p r d => .playerRule p r (remapProposalDuration ro d)
  | .gameRule r d => .gameRule (remapProposalGameRule ro r) (remapProposalDuration ro d)
  | .replacement r d =>
    .replacement
      { r with
        id := remapProposalRepId ro r.id
        source := r.source.map ro
        kind := remapProposalRepKind ro r.kind }
      (remapProposalDuration ro d)
  | .prevention r d =>
    .prevention
      { r with
        id := remapProposalRepId ro r.id
        source := r.source.map ro
        kind := remapProposalPrevKind ro r.kind }
      (remapProposalDuration ro d)
  | .permission p r d => .permission p (remapProposalPlayPermSpec ro r) (remapProposalDuration ro d)

def remapProposalCause (ro : ObjectId → ObjectId) (re : EffectId → EffectId) :
    EventCause → EventCause
  | .costPayment k p fo => .costPayment k p (fo.map ro)
  | .oneShotEffect eid src ctrl => .oneShotEffect (eid.map re) (src.map ro) ctrl
  | .replaced rep orig => .replaced (remapProposalRepId ro rep) (remapProposalCause ro re orig)
  | c => c

def remapProposalStepOutcome (ro : ObjectId → ObjectId) (o : StepOutcome) : StepOutcome :=
  { o with objects := o.objects.map ro }

def remapProposalResolutionCastSpec (ro : ObjectId → ObjectId)
    (spec : ResolutionCastSpec) : ResolutionCastSpec :=
  { spec with
    eligible := spec.eligible.map ro
    allowedFaces := spec.allowedFaces.map (·.map fun (oid, fk) => (ro oid, fk))
    castSpellIds := spec.castSpellIds.map ro
    cleanup :=
      match spec.cleanup with
      | .bottomExiledRandom o others => .bottomExiledRandom o (others.map ro)
      | .bottomLookedRandom ids => .bottomLookedRandom (ids.map ro)
      | c => c }

def remapProposalDelayedKind (ro : ObjectId → ObjectId) :
    DelayedTriggerKind → DelayedTriggerKind
  | .endStepReturn oid t u p ecs ifUnder? enterXform ecsIf =>
    .endStepReturn (ro oid) t u p ecs (ifUnder?.map fun (sid, k, n) => (ro sid, k, n)) enterXform ecsIf
  | .endStepReturnUnlessPays oid cs t u => .endStepReturnUnlessPays (ro oid) cs t u
  | .endStepExile oid => .endStepExile (ro oid)
  | .endStepDestroy oid => .endStepDestroy (ro oid)
  | .endStepSacrifice oid => .endStepSacrifice (ro oid)
  | .cleanupSacrifice oid => .cleanupSacrifice (ro oid)
  | .endStepSacrificeUnless oid cond => .endStepSacrificeUnless (ro oid) cond
  | .endStepExileUnless oid cond srcId? => .endStepExileUnless (ro oid) cond (srcId?.map ro)
  | .endOfCombatExile oid => .endOfCombatExile (ro oid)
  | .endOfCombatSacrifice oid => .endOfCombatSacrifice (ro oid)
  | .endStepGraveReturn oid c => .endStepGraveReturn (ro oid) c
  | .atOwnersNextDeclareAttackers oid t a u => .atOwnersNextDeclareAttackers (ro oid) t a u
  | .miracleCast oid cs => .miracleCast (ro oid) cs
  | .madnessCast oid cs => .madnessCast (ro oid) cs
  | .siegeDefeated oid => .siegeDefeated (ro oid)
  | .copyNextInstantSorceryThisTurn (some (sid, fp)) =>
    .copyNextInstantSorceryThisTurn (some (sid.map ro, fp))
  | .generic pat grp intIf? eff oneShot expiry capTgts capSlots =>
    .generic pat grp intIf? eff oneShot expiry
      (capTgts.map (remapProposalTarget ro))
      (capSlots.map (·.map (remapProposalTarget ro)))
  | k => k

def remapProposalStackEntry (ro : ObjectId → ObjectId) (re : EffectId → EffectId)
    (se : StackEntry) : StackEntry :=
  { se with
    objectId := ro se.objectId
    targets := se.targets.map (remapProposalTarget ro)
    delayedTrigger := se.delayedTrigger.map (fun (k, c) =>
      (remapProposalDelayedKind ro k, remapProposalCause ro re c))
    delayedStepEnv := se.delayedStepEnv.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)) }

def remapProposalObjectChange (ro : ObjectId → ObjectId) : ObjectChange → ObjectChange
  | .linkedExile v => .linkedExile (v.map ro)
  | .pushLinkedExile id => .pushLinkedExile (ro id)
  | .leaveTriggerExile v => .leaveTriggerExile (v.map ro)
  | .pushLeaveTriggerExile id => .pushLeaveTriggerExile (ro id)
  | .linkedObjects v => .linkedObjects (v.map ro)
  | .pushLinkedObject id => .pushLinkedObject (ro id)
  | .exiledBy v => .exiledBy (v.map ro)
  | .blocking atks => .blocking (atks.map ro)
  | oc => oc

def remapProposalContinuationChange (ro : ObjectId → ObjectId) (re : EffectId → EffectId) :
    ContinuationChange → ContinuationChange
  | .recentTokenIds v => .recentTokenIds (v.map ro)
  | .pendingFreeCopies v spec? =>
    .pendingFreeCopies
      (v.map (fun (p, ids, a, b) => (p, ids.map ro, a, b)))
      (spec?.map (remapProposalResolutionCastSpec ro))
  | .pendingMayCastFromExile v spec? =>
    .pendingMayCastFromExile
      (v.map (fun (p, ids, n) => (p, ids.map ro, n)))
      (spec?.map (remapProposalResolutionCastSpec ro))
  | .postCastCleanup v => .postCastCleanup (v.map fun
      | .cascadeBottom c id os => .cascadeBottom c (ro id) (os.map ro)
      | .grimaBottom vic id os => .grimaBottom vic (ro id) (os.map ro)
      | .copyCeaseToExist cid => .copyCeaseToExist (ro cid)
      | .lookedBottom c id os => .lookedBottom c (ro id) (os.map ro))
  | .conniveSource v => .conniveSource (v.map ro)
  | .stagedAttackTokenBatches v => .stagedAttackTokenBatches (v.map (fun b =>
      { b with
        attackingTarget := b.attackingTarget.map (remapProposalAttackTarget ro)
        attachToHost := b.attachToHost.map ro
        cause := b.cause.map (remapProposalCause ro re) }))
  | .stashedCause v => .stashedCause (v.map (remapProposalCause ro re))
  | .resolvingSpell v => .resolvingSpell (v.map ro)
  | .resolvingAbility v => .resolvingAbility (v.map ro)
  | .afterRandom v => .afterRandom (match v with
      | .putOnTop p ids => .putOnTop p (ids.map ro)
      | .chooseRandomTriggerMode q tid idx? elig => .chooseRandomTriggerMode q (ro tid) idx? elig
      | .chooseRandomTriggerTarget q tid oid? => .chooseRandomTriggerTarget q (ro tid) (oid?.map ro)
      | ar => ar)
  | .resolutionFinish v => .resolutionFinish (v.map fun
      | .ability oid snap ctrl sid sc =>
        .ability (ro oid) (remapProposalEventObj ro snap) ctrl (sid.map ro) sc
      | .spell se snap fg =>
        .spell (remapProposalStackEntry ro re se) (remapProposalEventObj ro snap) fg)
  | .pendingResolvedEvent v => .pendingResolvedEvent (v.map (fun (eo, p, c) =>
      (remapProposalEventObj ro eo, p, remapProposalCause ro re c)))
  | .stepEnv v => .stepEnv (v.map (fun (vid, o) => (vid, remapProposalStepOutcome ro o)))
  | .bindStepOutcome vid o => .bindStepOutcome vid (remapProposalStepOutcome ro o)
  | cc => cc

end Game
end Mtg.Engine
