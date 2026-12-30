import Mtg.Engine.Game.ResolutionChoices.Common
import Mtg.Engine.Game.ResolutionChoices.CastAndProposal
import Mtg.Engine.Game.ResolutionChoices.BoolAndObjects
import Mtg.Engine.Game.ResolutionChoices.Option

/-!
# Interactive resolution choices (`Game.ResolutionChoices`)

Top-level dispatcher `answerResolutionChoice` over the eight declarative
`ResolutionChoice` primitives, re-exporting `ResolutionChoices.{Common,
CastAndProposal, BoolAndObjects, Option, Defaults}`.
-/

namespace Mtg.Engine
namespace Game

/-- Answer a pending `Pending.resolutionChoice` for player `p`. -/
def answerResolutionChoice (g : Game) (p : PlayerId) (answer : ChoiceAnswer) : Except String Game := do
  let .resolutionChoice q choice := g.pending | throw "Nothing to choose now"
  if p != q then
    match choice with
    | .chooseObjects { action := .attachEquipment .., .. } =>
      throw s!"Only {g.playerName q} may attach Equipment"
    | .chooseBool .. =>
      throw s!"Only {g.playerName q} may accept or decline"
    | _ => throw s!"Only {g.playerName q} may choose"
  g.withFreshTaskScopeM fun g => do
  let gPre := g
  let g := g.change (.pending .none)
  let resolvingForObj :=
    g.resolvingAbility <|>
      g.resolvingSpell <|>
      (g.currentResolvingContext?.bind Prod.fst)
  match choice with
  -- 1. chooseBool
  | .chooseBool prompt cost? maxTimes _ kind sourceId guard =>
    answerChooseBool g p resolvingForObj prompt cost? maxTimes kind sourceId guard answer
  -- 2. chooseObjects
  | .chooseObjects spec =>
    answerChooseObjects g p resolvingForObj spec answer
  -- 3. orderObjects
  | .orderObjects ids dest _ onTop copyOrder? =>
    match copyOrder? with
    | some cspec =>
      let pushOrder (ordered : Array ObjectId) : Game :=
        let spell? :=
          (g.findObject? cspec.spellId).orElse fun _ =>
            (g.lastKnownBefore? cspec.spellId).map Game.damageSourceObjectFromLki
        match spell? with
        | some spell =>
          g.pushOrderedCopyTargets spell cspec.copier ordered cspec.nonlegendary cspec.enterMods? cspec.cause
        | none => g
      match answer with
      | .objects ordered =>
        if ordered.size != ids.size || ordered.toList.eraseDups.length != ordered.size ||
            !ordered.all (ids.contains ·) then
          throw "Order every copy target once (last listed resolves first)"
        return (pushOrder ordered).finishResolutionChoice
      | .decline =>
        return (pushOrder ids).finishResolutionChoice
      | _ =>
        throw "Choose the order for the copies (last listed resolves first)"
    | none =>
    let topOwner := match dest with | .library q => q | _ => p
    match answer with
    | .objects ordered =>
      if ordered.size != ids.size || ordered.toList.eraseDups.length != ordered.size ||
          !ordered.all (ids.contains ·) then
        throw (if onTop then "Put every card on top of your library in the order you choose (last listed on top)"
          else "Put every remaining card on the bottom, in the order you choose")
      if onTop then
        return (g.putIdsOnTop topOwner ordered).finishResolutionChoice
      let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
      let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
      return (g.moveIdsInOrder ordered dest (cause := cause)
        (log := s!"{g.playerName p} puts the rest on the bottom of their library in the chosen order")).finishResolutionChoice
    | .decline =>
      if onTop then
        return (g.putIdsOnTop topOwner ids).finishResolutionChoice
      let cause := g.stashedCause.orElse (fun _ => ids[0]?.bind g.lastMoveCauseOf?)
      let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
      return (g.moveIdsInOrder ids dest (cause := cause)
        (log := s!"{g.playerName p} puts the rest on the bottom of their library in the chosen order")).finishResolutionChoice
    | _ =>
      throw (if onTop then "Choose the order for the top of your library"
        else "Choose the order for the bottom of your library")
  -- 4. chooseOption
  | .chooseOption kind =>
    answerChooseOption g p resolvingForObj kind answer
  -- 5. castDuringResolution
  | .castDuringResolution spec =>
    match answer with
    | .decline =>
      match spec.cleanup with
      | .bottomExiledRandom owner others =>
        match spec.eligible[0]? with
        | some cardId =>
          let cause := g.lastMoveCauseOf? cardId
          return (g.requestOrderInto (others.push cardId) (.library owner)
            s!"{g.playerName owner} puts the exiled cards on the bottom of their library in a random order"
            (cause := cause)).finishResolutionChoice
        | none => return g.finishResolutionChoice
      | .bottomLookedRandom allLooked =>
        let g := g.logMsg s!"{g.playerName p} declines to cast a spell"
        let rest := allLooked.filter fun id => (g.findObject? id).any (·.zone == .library p)
        let msg := s!"{g.playerName p} puts the rest on the bottom of their library in a random order"
        let g := if rest.isEmpty then g else g.requestOrderInto rest (.library p) msg
        return g.finishResolutionChoice
      | .ceaseCopy =>
        let g := spec.eligible.foldl (fun g copyId =>
          match g.findObject? copyId with
          | some o =>
            let objName := g.name o
            (g.ceaseToExist o.id (cause := some (.stateBased .copyOutsideStackOrBf))).logMsg
              s!"The copy of {objName} ceases to exist"
          | none => g) g
        return g.finishResolutionChoice
      | .multiExile _ =>
        let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
        let msg :=
          if spec.landsAllowed then s!"{g.playerName p} declines to play a card"
          else s!"{g.playerName p} declines to cast a spell"
        return ((g.change (.pendingMayCastFromExile none))
          |>.logMsg msg).finishResolutionChoice
      | .multiFreeCopies _ _ =>
        let g := g.withBatch none fun g =>
          spec.eligible.foldl (fun g id =>
            if (g.findObject? id).any (·.zone == .exile) then
              g.ceaseToExist id (cause := some (.stateBased .copyOutsideStackOrBf))
            else g) g
        return (g.change (.pendingFreeCopies none)).finishResolutionChoice
      | .investigateOnDecline ctrl cause =>
        let (g1, _) := g.createToken ctrl clueToken (cause := some cause)
        let g1 := (g1.record (GameEvent.investigated g1.turnNumber ctrl (cause := cause)))
          |>.logMsg s!"{g1.playerName ctrl} investigates"
        let g2 := (g1.deliverStepOutcomeToInterp? { createdCount := 1, succeeded := true }).getD g1
        return g2.finishResolutionChoice
      | .none =>
        let g := if spec.ceaseCopiesOnFinish then g.ceaseExiledCopies spec.eligible else g
        let g :=
          match spec.madnessFallbackOwner?, spec.eligible[0]? with
          | some mOwner, some cid =>
            match g.findObject? cid with
            | some o =>
              if o.zone == Zone.exile then
                let nm := g.name o
                let (g', _) := g.move cid (.graveyard mOwner) none (cause := some (.gameRule .spellCast))
                g'.logMsg s!"{nm} is put into {g'.playerName mOwner}'s graveyard (madness declined, CR 702.35a)"
              else g
            | none => g
          | _, _ => g
        let msg :=
          if spec.grantHasteWhileControlled then
            s!"{g.playerName p} declines to cast the suspended card"
          else if spec.madnessFallbackOwner?.isSome then
            s!"{g.playerName p} declines to cast the madness card"
          else if spec.landsAllowed then s!"{g.playerName p} declines to play a card"
          else s!"{g.playerName p} declines to cast a spell"
        return (g.logMsg msg).finishResolutionChoice
    | .accept =>
      if !spec.acceptSingle then
        throw "Choose a spell to cast, or decline"
      let some id := spec.eligible[0]? | throw "There is no card to cast"
      executeResolutionCast gPre g p spec id
    | .objects #[id] =>
      executeResolutionCast gPre g p spec id
    | _ =>
      throw (if spec.acceptSingle then "Accept, choose a spell to cast, or decline"
        else "Choose a spell to cast, or decline")
  -- 6. retargetStackObjects
  | .retargetStackObjects targets slotIdx staged strictErrors mustChange =>
    retargetStackObjectAtSlot g p targets slotIdx staged strictErrors answer (mustChange := mustChange)
  -- 7. payProposalCost
  | .payProposalCost sourceId kind =>
    answerPayProposalCost gPre g p sourceId kind answer
  -- 8. chooseEnteringAttackTarget
  | .chooseEnteringAttackTarget remaining chosen cause =>
    match answer with
    | .decline =>
      let some item := remaining[0]?
        | return (g.commitEnteringAttackItems chosen cause).finishResolutionChoice
      if !item.options.isEmpty then
        throw "Choose a player, planeswalker, or battle to attack (CR 508.4)"
      let (restAfter, chosen') :=
        advanceFixedEnteringAttackItems (remaining.extract 1 remaining.size) (chosen.push (item, none))
      match restAfter[0]? with
      | some nextItem =>
        let nextCtrl := nextItem.controller
        let nextNm := g.enteringAttackItemName nextItem
        return (g.change (.pending (.resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause)))).logMsg
          s!"{g.playerName nextCtrl} chooses what {nextNm} enters attacking"
      | none =>
        return (g.commitEnteringAttackItems chosen' cause).finishResolutionChoice
    | ans =>
      let some item := remaining[0]?
        | return (g.commitEnteringAttackItems chosen cause).finishResolutionChoice
      let options := item.options
      let chosen? : Option AttackTarget :=
        match ans with
        | .mode idx => options[idx]?
        | .objects #[oid] =>
          options.find? fun
            | .planeswalker pid | .battle pid => pid == oid
            | .player _ => false
        | _ => none
      let some tgt := chosen?
        | throw "Choose a player, planeswalker, or battle to attack (CR 508.4)"
      let who :=
        match tgt with
        | .player pid => (g.playerName pid)
        | .planeswalker oid | .battle oid =>
          ((g.findObject? oid).map g.name).getD "that permanent"
      let nm := g.enteringAttackItemName item
      let g := g.logMsg s!"{g.playerName p} chooses {who} for {nm} to attack"
      let (restAfter, chosen') :=
        advanceFixedEnteringAttackItems (remaining.extract 1 remaining.size) (chosen.push (item, some tgt))
      match restAfter[0]? with
      | some nextItem =>
        let nextCtrl := nextItem.controller
        let nextNm := g.enteringAttackItemName nextItem
        return (g.change (.pending (.resolutionChoice nextCtrl (.chooseEnteringAttackTarget restAfter chosen' cause)))).logMsg
          s!"{g.playerName nextCtrl} chooses what {nextNm} enters attacking"
      | none =>
        return (g.commitEnteringAttackItems chosen' cause).finishResolutionChoice

/-- Cast the modal back face of `id` while answering `ResolutionChoice.castDuringResolution`
(CR 712.8 / Jodah, the Unifier ruling). -/
def castBackFaceDuringResolution (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  let .resolutionChoice q (.castDuringResolution spec) := g.pending
    | throw "Nothing to choose now"
  if p != q then
    throw s!"Only {g.playerName q} may choose"
  g.withFreshTaskScopeM fun g => do
    let gPre := g
    let g := g.change (.pending .none)
    executeResolutionCast gPre g p spec id (asBackFace := true)

/-- Cast the Adventure face of `id` while answering `ResolutionChoice.castDuringResolution`
(CR 715.3 / WOE *Beseech the Mirror* ruling). -/
def castAdventureDuringResolution (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  let .resolutionChoice q (.castDuringResolution spec) := g.pending
    | throw "Nothing to choose now"
  if p != q then
    throw s!"Only {g.playerName q} may choose"
  g.withFreshTaskScopeM fun g => do
    let gPre := g
    let g := g.change (.pending .none)
    executeResolutionCast gPre g p spec id (asAdventure := true)

/-- Cast the Omen face of `id` while answering `ResolutionChoice.castDuringResolution`
(CR 721.3 / TDM Omen ruling 3). -/
def castOmenDuringResolution (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  let .resolutionChoice q (.castDuringResolution spec) := g.pending
    | throw "Nothing to choose now"
  if p != q then
    throw s!"Only {g.playerName q} may choose"
  g.withFreshTaskScopeM fun g => do
    let gPre := g
    let g := g.change (.pending .none)
    executeResolutionCast gPre g p spec id (asOmen := true)

/-- Play the modal land back face of `id` while answering `ResolutionChoice.castDuringResolution`
(CR 712.8b / 305.1). -/
def playBackFaceLandDuringResolution (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  let .resolutionChoice q (.castDuringResolution spec) := g.pending
    | throw "Nothing to choose now"
  if p != q then
    throw s!"Only {g.playerName q} may choose"
  g.withFreshTaskScopeM fun g => do
    let gPre := g
    let g := g.change (.pending .none)
    executeResolutionCast gPre g p spec id (asBackFace := true)

/-- Cast `id` prototyped while answering `ResolutionChoice.castDuringResolution`
(CR 702.160a / 719.3a). -/
def castPrototypedDuringResolution (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  let .resolutionChoice q (.castDuringResolution spec) := g.pending
    | throw "Nothing to choose now"
  if p != q then
    throw s!"Only {g.playerName q} may choose"
  g.withFreshTaskScopeM fun g => do
    let gPre := g
    let g := g.change (.pending .none)
    executeResolutionCast gPre g p spec id (asPrototyped := true)

/-- Cast the right half of split card `id` while answering `ResolutionChoice.castDuringResolution`
(CR 709.3). -/
def castSplitRightDuringResolution (g : Game) (p : PlayerId) (id : ObjectId) : Except String Game := do
  let .resolutionChoice q (.castDuringResolution spec) := g.pending
    | throw "Nothing to choose now"
  if p != q then
    throw s!"Only {g.playerName q} may choose"
  g.withFreshTaskScopeM fun g => do
    let gPre := g
    let g := g.change (.pending .none)
    executeResolutionCast gPre g p spec id (asSplitRight := true)

end Game
end Mtg.Engine
