import Mtg.Engine.Game.CastSpell
import Mtg.Engine.Game.PriorityActions
import Mtg.Engine.Game.ResolutionChoices
import Mtg.Engine.Game.ResolutionChoices.Defaults

/-!
# Applying player actions

`Game.apply` dispatching an `Action`, hand and actor queries, and
resolution helpers that return owned creatures or destroy the rest.
-/

namespace Mtg.Engine
namespace Game

def applyActionFor (g : Game) (p : PlayerId) : Action → Except String Game
  | .pass => g.pass p
  | .playLand id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution spec) =>
      if spec.landsAllowed then g.answerResolutionChoice p (.objects #[id])
      else g.playLand p id
    | _ => g.playLand p id
  | .playBackFaceLand id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution spec) =>
      if spec.landsAllowed then g.playBackFaceLandDuringResolution p id
      else g.playBackFaceLand p id
    | _ => g.playBackFaceLand p id
  | .tapForMana id m => g.tapForMana p id m
  | .activateManaAbility id idx mana costIds => g.activateManaAbility p id idx mana costIds
  | .payLifeForColorless amount => g.payLifeForColorlessMana p amount
  | .cast id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution ..) => g.answerResolutionChoice p (.objects #[id])
    | .resolutionChoice _ (.chooseObjects spec) =>
      if spec.acceptCastAlias then g.answerResolutionChoice p (.objects #[id])
      else g.castSpell p id
    | _ => g.castSpell p id
  | .castAdventure id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution ..) => g.castAdventureDuringResolution p id
    | _ => g.castSpell p id true
  | .castOmen id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution ..) => g.castOmenDuringResolution p id
    | _ => g.castSpell p id (asOmen := true)
  | .castBackFace id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution ..) => g.castBackFaceDuringResolution p id
    | _ => g.castSpell p id (asBackFace := true)
  | .castPrototyped id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution ..) => g.castPrototypedDuringResolution p id
    | _ => g.castSpell p id (asPrototyped := true)
  | .castSplitRight id =>
    match g.pending with
    | .resolutionChoice _ (.castDuringResolution ..) => g.castSplitRightDuringResolution p id
    | _ => g.castSpell p id (asSplitRight := true)
  | .castFused id => g.castSpell p id (asFused := true)
  | .castWithSneak id attackerId => g.castSpell p id (sneakAttacker := some attackerId)
  | .castWithBeamMeUp id creatureId => g.castSpell p id (beamMeUpCreature := some creatureId)
  | .chooseMode idx =>
    match g.pending with
    | .resolutionChoice .. => g.answerResolutionChoice p (.mode idx)
    | .chooseReplacement _ choices =>
      if choices.any (fun c => match c.kind with | .asEntersChooseOdd _ => true | _ => false) then
        if idx > 1 then throw "Choose even (0) or odd (1)"
        else
          let wantOdd := idx == 1
          match choices.find? (fun c => c.kind == .asEntersChooseOdd wantOdd) with
          | some id => g.chooseReplacement p id
          | none => throw "No such choice"
      else
        match choices[idx]? with
        | some id => g.chooseReplacement p id
        | none => throw "No such choice"
    | .chooseAdditionalCost _ => g.announceAdditionalCostBranch p idx
    | _ => g.announceMode p idx
  | .chooseX n =>
    match g.pending with
    | .resolutionChoice _ (.chooseOption (.assistPay _))
    | .resolutionChoice _ (.chooseOption (.secretBid ..))
    | .resolutionChoice _ (.chooseOption (.payManaX ..)) =>
      g.answerResolutionChoice p (.mode n)
    | .chooseReplacement _ choices =>
      match choices.find? (fun c => c.kind == .asEntersPayLifePrompt) with
      | some promptId =>
        g.chooseReplacement p { promptId with kind := .asEntersPayLife n }
      | none => g.announceX p n
    | _ => g.announceX p n
  | .target t => g.announceTarget p t
  | .targets ts =>
    match g.pending with
    | .chooseProliferate .. => g.finishProliferate p ts
    | _ => g.announceTargets p ts
  | .divideDamage as => g.announceDividedDamage p as
  | .activate id idx => g.activateAbility p id idx
  | .pay => g.pay p
  | .sacrifice id => do
    match g.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      if spec.acceptSacrificeAlias then
        g.answerResolutionChoice p (.objects #[id])
      else throw "Not time to sacrifice a permanent"
    | .resolutionChoice _ (.payProposalCost _ .sacrificeArtifactOrCreature)
    | .resolutionChoice _ (.payProposalCost _ (.costPicks ..)) =>
      g.answerResolutionChoice p (.objects #[id])
    | .payWard .. =>
      let g ← g.sacrificeForActivation p id
      if (match g.pending with | .payWard .. => true | _ => false) then
        return g
      else
        let g := g.drainPendingContinuations
        return if g.over then g.completeActiveResolutions
          else if g.pending == .none && g.afterRandom == .none then g.popEmptyContinuationFrames
          else g
    | _ => throw "Not time to sacrifice a permanent"
  | .chooseAdditionalCost payGeneric => g.announceAdditionalCost p payGeneric
  | .declareAttackers ids defender each pws exert =>
    g.declareAttackers p ids defender each pws (exertAttackers := exert)
  | .declareBlockers as => g.declareBlockers p as
  | .assignCombatDamage asgns => g.announceCombatDamage p asgns
  | .keep => g.keepOpeningHand p
  | .keepLegend id => g.keepLegend p id
  | .stackTriggers ids => g.stackTriggers p ids
  | .takeMulligan => g.takeMulligan p
  | .putOnBottom ids => g.putCardsOnBottom p ids
  | .scry top bottom => g.finishScry p top bottom
  | .surveil top graveyard => g.finishSurveil p top graveyard
  | .fateseal top bottom => g.finishFateseal p top bottom
  | .timeTravel addIds removeIds => g.finishTimeTravel p addIds removeIds
  | .discard id =>
    match g.pending with
    | .resolutionChoice _ (.chooseObjects spec) =>
      if spec.acceptDiscardAlias then
        g.answerResolutionChoice p (.discard id)
      else throw "Not time to discard a card (CR 701.9)"
    | .resolutionChoice _ (.payProposalCost _ (.discardCard _))
    | .resolutionChoice _ (.payProposalCost _ (.costPicks ..)) =>
      g.answerResolutionChoice p (.discard id)
    | _ => g.discardForDraw p id
  | .decline =>
    match g.pending with
    | .resolutionChoice .. => g.answerResolutionChoice p .decline
    | .chooseRepeatableCost _ _ => g.announceRepeatableCost p 0
    | .chooseReplacement _ choices =>
      match choices.find? (fun c =>
          match c.kind with
          | .entersTappedDeclinePayLife | .entersTappedDeclineBehold
          | .entersTappedDeclineRevealHand | .declineEntersAsCopy
          | .declineMayEnterTappedGetCounters
          | .declineReplaceTokens | .devourDone _ | .unleashDecline _ | .amplifyDone _
          | .declineAsEntersBounceForCounters => true
          | .entersRemovingAllCounters ids => ids.isEmpty
          | .entersExilingCardsForCounters ids => ids.isEmpty
          | .entersDiscardingForKeywordCounters ids => ids.isEmpty
          | _ => false) with
      | some id => g.chooseReplacement p id
      | none => g.decline p
    | _ => g.decline p
  | .accept =>
    match g.pending with
    | .resolutionChoice .. => g.answerResolutionChoice p .accept
    | .chooseReplacement _ choices =>
      match choices.find? (fun c =>
          match c.kind with
          | .entersUntappedPayLife _ | .entersUntappedBehold _ _
          | .entersUntappedRevealHand _ | .entersAsCopyCreatureUntilEot _
          | .mayEnterTappedGetCounters
          | .mimeoplasmExileCopy _ _ | .unleashPlusOneCounter _ => true
          | .entersAsCopy => c.grantor.isSome
          | .artifactTokensBecome => choices.any (·.kind == .declineReplaceTokens)
          | _ => false) with
      | some id => g.chooseReplacement p id
      | none => throw "Nothing to accept now"
    | _ => throw "Nothing to accept now"
  | .payGeneric =>
    match g.pending with
    | .resolutionChoice _ (.chooseBool ..) => g.answerResolutionChoice p .accept
    | _ => g.payGeneric p
  | .chooseTop =>
    match g.pending with
    | .resolutionChoice .. => g.answerResolutionChoice p .accept
    | _ => throw "Not time to choose library placement"
  | .chooseBottom =>
    match g.pending with
    | .resolutionChoice .. => g.answerResolutionChoice p .decline
    | _ => throw "Not time to choose library placement"
  | .choosePermanents ids =>
    match g.pending with
    | .resolutionChoice .. => g.answerResolutionChoice p (.objects ids)
    | .chooseReplacement _ choices =>
      match ids with
      | #[tid] =>
        match choices.find? (fun c =>
            match c.kind with
            | .entersAsCopy => c.grantor == some tid
            | .entersAsCopyCreatureUntilEot cid => cid == tid
            | .entersTappedAndAttacking (some (.planeswalker pid)) => pid == tid
            | .entersTappedAndAttacking (some (.battle bid)) => bid == tid
            | .entersUntappedBehold bid _ => bid == tid
            | .entersUntappedRevealHand rid => rid == tid
            | .asEntersAttachAura hid => hid == tid
            | .devourSacrifice _ sid => sid == tid
            | .amplifyReveal _ cid => cid == tid
            | .entersRemovingAllCounters #[sid] => sid == tid
            | .entersExilingCardsForCounters #[sid] => sid == tid
            | .entersDiscardingForKeywordCounters #[sid] => sid == tid
            | .asEntersBounceForCounters bid => bid == tid
            | _ => false) with
        | some id => g.chooseReplacement p id
        | none => throw "Not time to choose permanents"
      | #[copyId, powerId] =>
        match choices.find? (fun c =>
            match c.kind with
            | .mimeoplasmExileCopy c1 c2 => c1 == copyId && c2 == powerId
            | _ => false) with
        | some id => g.chooseReplacement p id
        | none => throw "Not time to choose permanents"
      | _ => throw "Not time to choose permanents"
    | .activateManaAbilities _ => g.convoke p ids
    | .payWard _ _ cost _ =>
      if cost.waterbendExpr?.isSome then g.payWardWaterbend p ids
      else if cost.collectEvidenceExpr?.isSome ||
          cost.items.any (fun | .or chs => chs.any (·.collectEvidenceExpr?.isSome) | _ => false) then
        g.payWardCollectEvidence p ids
      else g.payWardWaterbend p ids
    | _ => throw "Not time to choose permanents"
  | .announceAlternativeCast pay => g.announceAlternativeCast p pay
  | .announceKicker kick =>
    match g.pending with
    | .chooseRepeatableCost _ .multikicker => g.announceRepeatableCost p (if kick then 1 else 0)
    | _ => g.announceKicker p kick
  | .announceRepeatableCost times => g.announceRepeatableCost p times
  | .suspend id => g.suspendCard p id
  | .foretell id => g.foretellCard p id
  | .plot id useLib => g.plotCard p id useLib
  | .companionToHand => g.putCompanionIntoHand p
  | .announceGift to => g.announceGift p to
  | .announceTeamwork pay => g.announceTeamwork p pay
  | .concede => return g.concede p
  | .supplyOrder ids => g.supplyOrder ids
  | .supplyIndex i => g.supplyIndex i
  | .chooseName name =>
    match g.pending with
    | .chooseReplacement _ choices =>
      match choices.find? (fun c =>
          c.kind == .asEntersChooseCreatureTypePrompt ||
            c.kind == .asEntersChoosePlaneswalkerTypePrompt ||
            c.kind == .asEntersChooseCardNamePrompt ||
            c.kind == .asEntersChooseAnyCardNamePrompt) with
      | some promptId =>
        match promptId.kind with
        | .asEntersChooseCreatureTypePrompt => do
          let some sub := (CardSubtype.ofOracle? name).filter CardSubtype.isCreatureType
            | throw s!"{name} is not a creature type"
          g.chooseReplacement p { promptId with kind := .asEntersChooseCreatureType sub }
        | .asEntersChoosePlaneswalkerTypePrompt => do
          let some sub := (CardSubtype.ofOracle? name).filter CardSubtype.isPlaneswalkerType
            | throw s!"{name} is not a planeswalker type"
          g.chooseReplacement p { promptId with kind := .asEntersChoosePlaneswalkerType sub }
        | _ =>
          g.chooseReplacement p { promptId with kind := .asEntersChooseCardName name }
      | none => g.answerResolutionChoice p (.name name)
    | _ => g.answerResolutionChoice p (.name name)
  | .chooseReplacement id => g.chooseReplacement p id
  | .unlockDoor id rightDoor => g.unlockDoor p id rightDoor

/-- Seat whose turn, priority, or pending prompt is currently active, before
mapping through `playerControl` (CR 724.5). -/
def rawActor (g : Game) : Option PlayerId :=
  if g.over then none
  else
    let who (p : PlayerId) : Option PlayerId :=
      if !g.stillInGame p then some (g.nextLiving p) else some p
    match g.pending with
    | .declareAttackers => who g.activePlayer
    | .declareBlockers => who (g.blockerChooser?.getD g.currentBlockersPlayer)
    | .activateManaAbilities caster => who caster
    | .chooseMode p
    | .chooseX p
    | .chooseTargets p
    | .declareMulligan p
    | .putOnBottom p _
    | .scry p ..
    | .surveil p ..
    | .fateseal p ..
    | .chooseAdditionalCost p
    | .assignCombatDamage p _
    | .chooseLegend p ..
    | .chooseTriggerToStack p
    | .payWard p ..
    | .chooseAlternativeCast p _
    | .chooseKicker p
    | .chooseRepeatableCost p _
    | .chooseGift p
    | .chooseTeamwork p
    | .chooseProliferate p _
    | .chooseTimeTravel p _
    | .resolutionChoice p _
    | .chooseReplacement p _ => who p
    | .resolveRandom req =>
      match req with
      | .shuffleLibrary p => who p
      | .orderInto _ dest _ cloak? =>
        match dest, cloak? with
        | .library p, _ | .hand p, _ | .graveyard p, _ | .outside p, _ => who p
        | .battlefield, some (p, _) => who p
        | _, _ =>
          if g.players.isEmpty then none else who g.startingPlayer
      | .chooseObject _ | .chooseIndex _ =>
        if g.players.isEmpty then none else who g.startingPlayer
    | .none =>
      if g.playersReceivePriority then some g.priority else none

/-- Who must act next, accounting for player-control effects (CR 724.5)? -/
def actor (g : Game) : Option PlayerId :=
  g.rawActor.map fun whose =>
    match g.controllingPlayerOf? whose with
    | some ctrl => if !g.stillInGame ctrl then whose else ctrl
    | none => whose

/-- Dispatch `action` for `caller`, routing decisions for any controlled player
through `decidesFor` (CR 724.5) while keeping `.concede` on `caller` (CR 724.5b). -/
def applyAction (g : Game) (caller : PlayerId) (action : Action) : Except String Game := do
  match action with
  | .concede => return g.concede caller
  | .supplyOrder ids => return (← g.supplyOrder ids)
  | .supplyIndex i => return (← g.supplyIndex i)
  | _ =>
    if g.over then
      throw "The game is over"
    let p ←
      match g.rawActor with
      | some whose =>
        if g.decidesFor caller whose then pure whose
        else
          match g.controllingPlayerOf? whose with
          | some ctrl =>
            throw s!"{g.playerName ctrl} controls {g.playerName whose} and makes their choices (CR 724.5)"
          | none => pure caller
      | none => pure caller
    applyActionFor g p action


/-- Apply an action, then put any resulting triggered abilities on the stack. -/
def apply (g : Game) (p : PlayerId) (a : Action) : Except String Game := do
  let beforeWaiting := g.waitingTriggers.size
  let g ← g.applyAction p a
  let g :=
    if g.pending == .none && g.afterRandom == .none &&
        !g.tasks.isEmpty && !(g.tasks.back?.any TaskFrame.isProposalScope) && !g.over then
      g.runUntilIdleOrPrompt 0
    else g
  let g :=
    if g.pending == .none && g.afterRandom == .none && g.topInterp?.isNone &&
        g.waitingTriggers.size > beforeWaiting && !g.over then
      g.receivePriority g.priority
    else g
  return g

def handObjects (g : Game) (p : PlayerId) : Array GameObject :=
  (((g.findPlayer? p).map (·.hand)).getD #[]).filterMap (fun id => g.findObject? id)

end Game
end Mtg.Engine
