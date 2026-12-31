import Mtg.Engine.Game.Decisions
import Mtg.Engine.Game.ResolutionChoices.Common

/-!
# Boolean & Object-Selection Choice Handlers (`Game.ResolutionChoices.BoolAndObjects`)

`answerChooseBool` and `answerChooseObjects`, compiling in parallel with
`CastAndProposal` and `Option`.
-/

namespace Mtg.Engine
namespace Game

@[noinline] private def answerChooseBoolDecline (g : Game) (p : PlayerId)
    (kind : BoolChoiceKind) (guard : BoolChoiceGuard) : Except String Game := do
  let g := match guard.declineLog? with | some msg => g.logMsg msg | none => g
  match kind with
  | .interp isUnlessPays counterSpellId? =>
    let g :=
      if guard.declineLog?.isNone then
        if isUnlessPays then g.logMsg s!"{g.playerName p} does not pay"
        else g.logMsg s!"{g.playerName p} declines"
      else g
    let hasInterpFrame := g.topInterp?.any fun st =>
      match st.stack.back? with
      | some (.onBoolChoice ..) | some (.afterOptionalCost ..)
      | some (.unlessPays ..) | some (.whirlwindDenialStep ..) | some (.collectPlayersChoice ..)
      | some (.afterSplitPilePick ..) | some (.afterMayTransform ..)
      | some (.afterExileAsManyAsYouChoose ..) | some (.temptingOfferTokensStep ..)
      | some (.afterSoulbondPair ..) | some (.vexingDevilStep ..)
      | some (.killingWaveStep ..) | some (.ext (.revealAndMayTurnFaceUp ..))
      | some (.ext (.mayEnterFaceDown ..)) | some (.ext (.temptingOfferSearchStep ..))
      | some (.ext (.eachPlayerMayDrawStep ..))
      | some (.ext (.eachMayExileHandAndDrawStep ..))
      | some (.ext (.revealHandOrTopStep ..))
      | some (.ext (.optionalSplitDestChoice ..))
      | some (.ext (.inspectAltDestChoice ..))
      | some (.ext (.sinProdderStep ..))
      | some (.ext (.hostileNegotiationsTurnUp ..)) => true
      | _ => false
    let g :=
      if hasInterpFrame then g.deliverBoolChoice false 0
      else
        match counterSpellId? with
        | some sid => g.counterStackSpell sid
        | none => g
    return g.finishResolutionChoice
  | .maySearch _ declineSpec? sKind searchZones =>
    match declineSpec? with
    | some ds =>
      let zoneWord := if searchZones.contains .hand then "hand" else "graveyard"
      if ds.candidates.isEmpty then
        let msg :=
          if zoneWord == "graveyard" then s!"{g.playerName p} finds no {searchNoun sKind}"
          else s!"{g.playerName p} doesn't search their library"
        let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
        return (g.logMsg msg).finishResolutionChoice
      else
        return (g.change (.pending (.resolutionChoice p (.chooseObjects ds)))).logMsg
          s!"{g.playerName p} searches their {zoneWord} for {sKind}"
    | none =>
      let g := (g.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g
      return (g.logMsg s!"{g.playerName p} doesn't search their library").finishResolutionChoice
  | .beginOnBattlefield ids =>
    let wasAwaiting := g.awaitingOpeningBegin
    let g :=
      match ids[0]? with
      | some id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{g.playerName o.owner} leaves {g.name o} in their hand"
        | none => g
      | none => g
    let g := g.continueOpeningBegin (ids.extract 1 ids.size)
    return if wasAwaiting then g else g.finishResolutionChoice
  | .revealOpeningHandUpkeepLook ids _ _ =>
    let wasAwaiting := g.awaitingOpeningBegin
    let g :=
      match ids[0]? with
      | some id =>
        match g.findObject? id with
        | some o => g.logMsg s!"{g.playerName o.owner} declines to reveal {g.name o}"
        | none => g
      | none => g
    let g := g.continueOpeningBegin (ids.extract 1 ids.size)
    return if wasAwaiting then g else g.finishResolutionChoice
  | .exploreGraveyard cardId _ | .optionalGraveyard cardId _ =>
    let cName := (g.findObject? cardId).map g.name |>.getD "the revealed card"
    return (g.logMsg s!"{g.playerName p} leaves {cName} on top of their library").finishResolutionChoice
  | .optionalBottom _ _ =>
    return (g.logMsg s!"{g.playerName p} leaves the card on top of their library").finishResolutionChoice
  | .riddlesChoosePile controller faceUp faceDown =>
    return (g.applyRiddlesPiles controller faceUp faceDown true (alreadyRevealed := true)).finishResolutionChoice
  | .phyrexian _ | .phyrexianHybrid _ _ | .phyrexianColorless =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let nextCost := prop.cost.resolveFirstPhyrexian false
    let g := g.changes #[.pending .none, .proposal (.cost nextCost)]
    return g.advanceProposalWindow .afterPhyrexian
  | .colorLifeSubstitute _ _ cursor =>
    let some _ := g.proposedSpell | return g.change (.pending .none)
    let g := g.changes #[.pending .none, .proposal (.lifeSubCursor (cursor + 1))]
    return g.advanceProposalWindow .afterPhyrexian
  | .demonstrateCopy _ =>
    return (g.logMsg s!"{g.playerName p} declines to copy the spell (demonstrate)").finishResolutionChoice
  | .limDulsVault owner topIds _ _ cause =>
    let g := g.pushTopInterpCont (.limDulsVaultTop owner topIds cause) owner
    let g := g.shuffleThen owner .none
    return g.finishResolutionChoice

@[noinline] private def payAnswerChooseBoolCost (g : Game) (p : PlayerId)
    (resolvingForObj sourceId : Option ObjectId) (cost? : Option CostSpec)
    (guard : BoolChoiceGuard) (times : Nat) : Except String (Game × Bool × Array CostPick) := do
  match cost? with
  | none =>
    let allLive := guard.liveOnBattlefield.all fun id =>
      (g.findObject? id).any (·.isOnBattlefield)
    pure (g, allLive, #[])
  | some cost =>
    match cost.items.toList with
    | [.mana mc] =>
      let total := repeatManaCost mc times
      if !g.canPayCostNow p total (allowLifeSub := true) then
        throw s!"{g.playerName p} cannot pay {total}; add mana first"
      let g ← g.payCost p total (forObject := resolvingForObj <|> sourceId) (allowLifeSub := true)
      let g := g.logMsg s!"{g.playerName p} pays {total}"
      pure (g, true, #[])
    | [.tapSelf] =>
      if times > 1 then throw "Cannot tap the same permanent more than once"
      match (guard.untappedSource? <|> sourceId).bind g.findObject? with
      | some o =>
        if o.isOnBattlefield && !o.status.tapped then
          pure (g.becomeTapped o, true, #[])
        else throw s!"{g.name o} can't be tapped"
      | none => throw "The source is gone"
    | [.untapSelf] =>
      if times > 1 then throw "Cannot untap the same permanent more than once"
      match sourceId.bind g.findObject? with
      | some o =>
        if g.canUntapSelfForCost o then
          let forObj :=
            if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
            else g.resolvingAbility <|> g.resolvingSpell
          pure (g.untapPermanent o (cause := some (.costPayment .untap p forObj)), true, #[])
        else throw s!"{g.name o} can't be untapped"
      | none => throw "The source is gone"
    | [.exertSelf] =>
      match sourceId.bind g.findObject? with
      | some o =>
        if o.isOnBattlefield && g.stillInGame p then
          let forObj :=
            if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
            else g.resolvingAbility <|> g.resolvingSpell
          let mut gCur := g
          for _ in [0:times] do
            match gCur.findObject? o.id with
            | some cur =>
              if cur.isOnBattlefield then
                gCur := (gCur.record (GameEvent.exerted gCur.turnNumber (gCur.snapshot cur) p
                  (cause := .costPayment .exert p forObj))).logMsg
                  s!"{gCur.playerName p} exerts {gCur.name cur}"
            | none => pure ()
          pure (gCur, true, #[])
        else throw s!"{g.name o} isn't on the battlefield and can't be exerted (CR 701.43c)"
      | none => throw "The source is gone"
    | [.removeCounters cnt (some ck) .self _ _] =>
      let n : Nat :=
        (match cnt with
         | .count v => max 1 (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) v).toNat
         | _ => 1) * times
      match ((guard.counterOnSource?.map Prod.fst) <|> sourceId).bind g.findObject? with
      | some o =>
        if o.isOnBattlefield && o.status.counterCount ck ≥ n then
          let oName := g.name o
          let logMsg :=
            if n == 1 then s!"A {ck.oracleName} counter is removed from {oName}"
            else s!"{ck.countersPhrase n} removed from {oName}"
          let g := (g.recordRemoveCounters o.id ck n (byPlayer := some p)).logMsg logMsg
          pure (g, true, #[])
        else pure (g, false, #[])
      | none => pure (g, false, #[])
    | [.payLife amtExpr] =>
      let n := (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
      let forObj :=
        if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
        else g.resolvingAbility <|> g.resolvingSpell
      let g ← g.payLifeCost p n (forObject := forObj)
      pure (g, true, #[])
    | [.payPlayerCounters (.count amtExpr) ck] =>
      let n := (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
      let forObj :=
        if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
        else g.resolvingAbility <|> g.resolvingSpell
      let g ← g.payPlayerCountersCost p ck n (forObject := forObj)
      pure (g, true, #[])
    | .exile _ .stack .self :: _ =>
      let spellId? := g.resolvingSpell <|> sourceId
      let onStack := spellId?.any fun sid =>
        (g.findObject? sid).any (fun o => o.zone == .stack && !o.isCopy)
      let approaches := g.graveyardCardsNamed p "Sphinx's Approach"
      let toExile : Array ObjectId :=
        match spellId? with
        | some sid =>
          if onStack then #[sid] ++ approaches.extract 0 4
          else approaches.extract 0 5
        | none => approaches.extract 0 5
      if toExile.size < 5 then
        pure (g.logMsg "There aren't five cards named Sphinx's Approach to exile", false, #[])
      else
        let g := g.withBatch none fun g => g.exileCardsLoop toExile
        let exileLog := s!"{g.playerName p} exiles five cards named Sphinx's Approach"
        let g := if g.sbaPaused then g.chainWork (.logMessage exileLog) else g.logMsg exileLog
        pure (g, true, #[])
    | _ =>
      let some (direct, basePicks) := splitResolutionNonManaCost cost
        | throw s!"{g.playerName p} cannot pay {cost.toNotation}"
      let totalMana := repeatManaCost cost.mana times
      if cost.mana.includesManaPayment &&
          !g.canPayCostNow p totalMana (allowLifeSub := true) then
        throw s!"{g.playerName p} cannot pay {totalMana}; add mana first"
      if !g.canPayResolutionNonManaCost p cost sourceId guard times then
        throw s!"{g.playerName p} cannot pay {cost.toNotation}"
      let mut g := g
      if cost.mana.includesManaPayment then
        g ← g.payCost p totalMana (forObject := resolvingForObj <|> sourceId) (allowLifeSub := true)
        g := g.logMsg s!"{g.playerName p} pays {totalMana}"
      for item in direct do
        match item with
        | .tapSelf =>
          match (guard.untappedSource? <|> sourceId).bind g.findObject? with
          | some o =>
            if o.isOnBattlefield && !o.status.tapped then
              g := g.becomeTapped o
            else throw s!"{g.name o} can't be tapped"
          | none => throw "The source is gone"
        | .untapSelf =>
          match sourceId.bind g.findObject? with
          | some o =>
            if g.canUntapSelfForCost o then
              let forObj :=
                if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
                else g.resolvingAbility <|> g.resolvingSpell
              g := g.untapPermanent o (cause := some (.costPayment .untap p forObj))
            else throw s!"{g.name o} can't be untapped"
          | none => throw "The source is gone"
        | .exertSelf =>
          match sourceId.bind g.findObject? with
          | some o =>
            if o.isOnBattlefield && g.stillInGame p then
              let forObj :=
                if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
                else g.resolvingAbility <|> g.resolvingSpell
              for _ in [0:times] do
                match g.findObject? o.id with
                | some cur =>
                  if cur.isOnBattlefield then
                    g := (g.record (GameEvent.exerted g.turnNumber (g.snapshot cur) p
                      (cause := .costPayment .exert p forObj))).logMsg
                      s!"{g.playerName p} exerts {g.name cur}"
                | none => pure ()
            else throw s!"{g.name o} isn't on the battlefield and can't be exerted (CR 701.43c)"
          | none => throw "The source is gone"
        | .payLife amtExpr =>
          let n := (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
          let forObj :=
            if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
            else g.resolvingAbility <|> g.resolvingSpell
          g ← g.payLifeCost p n (forObject := forObj)
        | .payPlayerCounters (.count amtExpr) ck =>
          let n := (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
          let forObj :=
            if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
            else g.resolvingAbility <|> g.resolvingSpell
          g ← g.payPlayerCountersCost p ck n (forObject := forObj)
        | .removeCounters cnt (some ck) .self _ _ =>
          let n : Nat :=
            (match cnt with
             | .count v => max 1 (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) v).toNat
             | _ => 1) * times
          match ((guard.counterOnSource?.map Prod.fst) <|> sourceId).bind g.findObject? with
          | some o =>
            if o.isOnBattlefield && o.status.counterCount ck ≥ n then
              let oName := g.name o
              g := (g.recordRemoveCounters o.id ck n (byPlayer := some p)).logMsg
                s!"{ck.countersPhrase n} removed from {oName}"
            else throw s!"{g.name o} doesn't have enough {ck.oracleName} counters"
          | none => throw "The source is gone"
        | .putCounters amtExpr ck .self =>
          let n := (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
          match sourceId.bind g.findObject? with
          | some o =>
            if o.isOnBattlefield && (n == 0 || !g.cantPutCountersOn o ck n) then
              if n > 0 then
                let forObj :=
                  if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
                  else g.resolvingAbility <|> g.resolvingSpell
                g := g.putCountersDeferredLog o.id ck n (some p) (.playerPutsOn p)
                  (cause := some (.costPayment .putCounters p forObj))
            else throw s!"Can't put {ck.countersPhrase n} on {g.name o}"
          | none => throw "The source is gone"
        | .putCounters amtExpr ck .payer =>
          let n := (EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) amtExpr).toNat * times
          if n > 0 then
            let forObj :=
              if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
              else g.resolvingAbility <|> g.resolvingSpell
            g := (g.record (GameEvent.playerCounters g.turnNumber p ck (.put n)
              (byPlayer := some p) (cause := .costPayment .putCounters p forObj)))
              |>.logMsg s!"{g.playerName p} gets {ck.countersPhrase n}"
        | .havePlayerDraw who amtExpr =>
          let drawEnv : EvalEnv :=
            match g.topInterp? with
            | some st =>
              { controller := p, sourceId := st.ctx.sourceId <|> sourceId,
                targetSlots := st.ctx.targetSlots, chosenX := st.ctx.chosenX }
            | none => { controller := p, sourceId }
          let n := (EvalExpr.evalValue g drawEnv amtExpr).toNat * times
          if n > 0 then
            let targets := (EvalExpr.evalPlayer g drawEnv who).filter g.stillInGame
            for t in targets do
              g := g.draw t n
        | .haveSourceDealDamage amtExpr =>
          let dmgEnv : EvalEnv :=
            match g.topInterp? with
            | some st =>
              { controller := p, sourceId := st.ctx.sourceId <|> sourceId,
                targetSlots := st.ctx.targetSlots, chosenX := st.ctx.chosenX }
            | none => { controller := p, sourceId }
          let n := (EvalExpr.evalValue g dmgEnv amtExpr).toNat * times
          if n > 0 then
            let srcObj? := dmgEnv.sourceId.bind g.damageSourceById?
            let forObj := resolvingForObj <|> dmgEnv.sourceId
            g := g.dealDamageToPlayer p n (source := srcObj?)
              (cause := some (.oneShotEffect none forObj (some p)))
        | .mill amtExpr =>
          let millEnv : EvalEnv :=
            match g.topInterp? with
            | some st =>
              { controller := p, sourceId := st.ctx.sourceId <|> sourceId,
                targetSlots := st.ctx.targetSlots, chosenX := st.ctx.chosenX }
            | none => { controller := p, sourceId }
          let n := (EvalExpr.evalValue g millEnv amtExpr).toNat * times
          if n > 0 then
            let forObj :=
              if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
              else g.resolvingAbility <|> g.resolvingSpell
            g := g.mill p n (cause := some (.costPayment .mill p forObj))
        | .exile (.count (.const 1)) zones .self _ =>
          if !zones.zones.contains .graveyard then
            throw s!"{g.playerName p} cannot pay {cost.toNotation}"
          match sourceId.bind fun sid => g.followMovedToZone? sid (· == .graveyard p) with
          | some gySelf =>
            let forObj :=
              if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
              else g.resolvingAbility <|> g.resolvingSpell
            let (g', _) := g.move gySelf.id .exile none (verb := some .exile) (actor := some p)
              (cause := some (.costPayment .exile p forObj))
            g := g'
          | none => throw "The card is no longer in your graveyard"
        | .exile (.count (.const 1)) zones (.filter (.sameAs .triggerSubject)) _ =>
          if !zones.zones.contains .graveyard then
            throw s!"{g.playerName p} cannot pay {cost.toNotation}"
          let subjId? :=
            (g.topInterp?.bind (·.ctx.triggerSubjectId)) <|>
              (g.resolvingAbilityObject?.bind (·.triggerCauseId))
          match subjId?.bind fun sid => g.followMovedToZone? sid (fun | .graveyard _ => true | _ => false) with
          | some gySubj =>
            if gySubj.printed.isToken then
              throw "The card is no longer in a graveyard"
            let forObj :=
              if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
              else g.resolvingAbility <|> g.resolvingSpell
            let (g', _) := g.move gySubj.id .exile none (verb := some .exile) (actor := some p)
              (cause := some (.costPayment .exile p forObj))
            g := g'
          | none => throw "The card is no longer in a graveyard"
        | .returnToHand (.count (.const 1)) .self =>
          match sourceId.bind g.findObject? with
          | some o =>
            if o.isOnBattlefield && g.controllerOf o == some p then
              let forObj :=
                if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
                else g.resolvingAbility <|> g.resolvingSpell
              let (g', _) := g.move o.id (.hand o.owner) none (verb := some .returnToHand)
                (actor := some p) (cause := some (.costPayment .returnToHand p forObj))
              g := g'.logMsg s!"{g'.playerName p} returns {g.name o} to its owner's hand"
            else throw s!"{g.name o} can't be returned to its owner's hand"
          | none => throw "The source is gone"
        | _ => throw s!"{g.playerName p} cannot pay {cost.toNotation}"
      let allPicks :=
        if times == 1 then basePicks
        else (List.replicate times basePicks.toList).flatten.toArray
      pure (g, true, allPicks)

@[noinline] private def finishAnswerChooseBoolAccept (g : Game) (p : PlayerId)
    (kind : BoolChoiceKind) (costOk : Bool) (times : Nat) : Except String Game := do
  match kind with
  | .interp .. =>
    let g := g.deliverBoolChoice costOk (if costOk then times else 0)
    return g.finishResolutionChoice
  | .maySearch searchSpec _ sKind zones =>
    let searcher :=
      match searchSpec.action with
      | .finishSearch _ _ _ _ _ _ _ _ _ s? => s?.getD p
      | _ => p
    let libOwner :=
      match searchSpec.action with
      | .finishSearch _ _ _ _ _ lo? _ _ _ _ => lo?.getD searcher
      | _ => searcher
    let oppCtrl? :=
      if zones.contains .library && libOwner == searcher then g.searchControllerOverride? searcher
      else none
    let chooser := oppCtrl?.getD searcher
    let exileOvr? :=
      if zones.contains .library && libOwner == searcher then
        g.exileFoundWhileSearchingController? searcher oppCtrl?
      else none
    let effSpec : ObjectChoiceSpec :=
      if oppCtrl?.isSome || exileOvr?.isSome then
        match searchSpec.action with
        | .finishSearch dest after k ne sh lo? er sz _ s? =>
          { searchSpec with
            action := .finishSearch dest after k ne sh
              (lo?.orElse fun _ => some libOwner) er sz exileOvr?
              (if oppCtrl?.isSome then some searcher else s?) }
        | _ => searchSpec
      else searchSpec
    if effSpec.candidates.isEmpty && ((g.findPlayer? libOwner).map (·.library.isEmpty)).getD true then
      match effSpec.action with
      | .finishSearch dest after k _ shuffles lo? exileRest searchZones exileForCtrl? s? =>
        return (g.finishLibrarySearch chooser #[] dest after k (noneEligible := true)
          (shufflesLibrary := shuffles) (libraryOwner? := lo?) (exileRest := exileRest)
          (searchZones := searchZones) (exileForController? := exileForCtrl?)
          (searcher? := s?.orElse fun _ => some searcher)).finishResolutionChoice
      | _ => return g.finishResolutionChoice
    else
      return (g.change (.pending (.resolutionChoice chooser (.chooseObjects effSpec)))).logMsg
        (if oppCtrl?.isSome then
           s!"{g.playerName chooser} controls {g.playerName searcher} while searching for {sKind}"
         else s!"{g.playerName searcher} searches for {sKind}")
  | .beginOnBattlefield ids =>
    let wasAwaiting := g.awaitingOpeningBegin
    let rest := ids.extract 1 ids.size
    match ids[0]? with
    | some id =>
      match g.findObject? id with
      | some o =>
        if o.zone != .hand o.owner then
          let g := g.continueOpeningBegin rest
          return if wasAwaiting then g else g.finishResolutionChoice
        else
          let (extraCtrs, exileOwner?) : CounterBag × Option PlayerId :=
            match g.openingBeginSpec? o with
            | some (_, some k, exHand) => (#[(k, 1)], if exHand then some o.owner else none)
            | some (_, none, exHand) => (#[], if exHand then some o.owner else none)
            | none => (#[], none)
          let (g, _) := g.move id .battlefield (some o.owner)
            (extraEntersWith := extraCtrs)
            (cause := some (.gameRule .staticAbility))
          if let .chooseReplacement .. := g.pending then
            let g := g.chainWork (.finishBeginOnBattlefield id rest exileOwner?)
            return if wasAwaiting then g else g.finishResolutionChoice
          else
            let g := g.finishBeginOnBattlefield id rest exileOwner?
            return if wasAwaiting then g else g.finishResolutionChoice
      | none =>
        let g := g.continueOpeningBegin rest
        return if wasAwaiting then g else g.finishResolutionChoice
    | none =>
      let g := g.continueOpeningBegin rest
      return if wasAwaiting then g else g.finishResolutionChoice
  | .revealOpeningHandUpkeepLook ids lookCount keepTopCount =>
    let wasAwaiting := g.awaitingOpeningBegin
    let rest := ids.extract 1 ids.size
    let g :=
      match ids[0]?.bind g.findObject? with
      | some o =>
        if o.zone != Zone.hand o.owner then g
        else
          let (g, dtCause) := g.allocDelayedCause (some o.owner)
          let g := g.logMsg s!"{g.playerName o.owner} reveals {g.name o} from their opening hand"
          g.registerDelayedTrigger {
            controller := o.owner
            source := some o
            kind := .devourerFirstUpkeep o.owner lookCount keepTopCount
            cause := dtCause
          }
      | none => g
    let g := g.continueOpeningBegin rest
    return if wasAwaiting then g else g.finishResolutionChoice
  | .exploreGraveyard cardId cause? | .optionalGraveyard cardId cause? =>
    if let some pl := (g.findPlayer? p).filter (·.library.back? == some cardId) then
      let card? := g.findObject? cardId
      let cName := card?.map g.name |>.getD "the revealed card"
      let destOwner := card?.map (·.owner) |>.getD p
      let destDesc :=
        if destOwner == p then "their graveyard"
        else s!"{g.playerName destOwner}'s graveyard"
      let msg := s!"{pl.name} puts {cName} into {destDesc}"
      let (g, _) := g.move cardId (.graveyard destOwner) none (cause := cause?)
      if let .chooseReplacement .. := g.pending then
        return (g.chainWork
          (.finishPostStep (.logDiscardIfInGraveyard cardId destOwner msg))).finishResolutionChoice
      else
        let g :=
          if (g.followMovedToZone? cardId (· == .graveyard destOwner)).isSome then g.logMsg msg
          else g
        return g.finishResolutionChoice
    else
      return g.finishResolutionChoice
  | .optionalBottom cardId cause? =>
    if let some pl := (g.findPlayer? p).filter (·.library.back? == some cardId) then
      let card? := g.findObject? cardId
      let destOwner := card?.map (·.owner) |>.getD p
      let (g, _) := g.move cardId (.library destOwner) none (libraryPosition := some .bottom) (cause := cause?)
      return (g.logMsg s!"{pl.name} puts a card on the bottom of their library").finishResolutionChoice
    else
      return g.finishResolutionChoice
  | .riddlesChoosePile controller faceUp faceDown =>
    return (g.applyRiddlesPiles controller faceUp faceDown false (alreadyRevealed := true)).finishResolutionChoice
  | .phyrexian col =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    if !g.canPayLife p (prop.payLife + 2) then
      throw s!"{g.playerName p} cannot pay 2 life for \{{col.letter}/P}"
    let nextCost := prop.cost.resolveFirstPhyrexian true
    let nextLife := prop.payLife + 2
    let g := g.changes #[.pending .none, .proposal (.cost nextCost), .proposal (.payLife nextLife)]
    let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.phyrexianLife]))
    return g.advanceProposalWindow .afterPhyrexian
  | .phyrexianHybrid a b =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    if !g.canPayLife p (prop.payLife + 2) then
      throw s!"{g.playerName p} cannot pay 2 life for \{{a.letter}/{b.letter}/P}"
    let nextCost := prop.cost.resolveFirstPhyrexian true
    let nextLife := prop.payLife + 2
    let g := g.changes #[.pending .none, .proposal (.cost nextCost), .proposal (.payLife nextLife)]
    let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.phyrexianLife]))
    return g.advanceProposalWindow .afterPhyrexian
  | .phyrexianColorless =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    if !g.canPayLife p (prop.payLife + 2) then
      throw s!"{g.playerName p} cannot pay 2 life for \{C/P}"
    let nextCost := prop.cost.resolveFirstPhyrexian true
    let nextLife := prop.payLife + 2
    let g := g.changes #[.pending .none, .proposal (.cost nextCost), .proposal (.payLife nextLife)]
    let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.phyrexianLife]))
    return g.advanceProposalWindow .afterPhyrexian
  | .colorLifeSubstitute col lifeAmt cursor =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    if !g.canPayLife p (prop.payLife + lifeAmt) then
      throw s!"{g.playerName p} cannot pay {lifeAmt} life instead of \{{col.letter}}"
    let nextSyms :=
      if h : cursor < prop.cost.symbols.size then prop.cost.symbols.eraseIdx cursor h
      else prop.cost.symbols
    let nextCost : ManaCost := { symbols := nextSyms }
    let nextLife := prop.payLife + lifeAmt
    let g := g.changes #[.pending .none, .proposal (.cost nextCost), .proposal (.payLife nextLife)]
    return g.advanceProposalWindow .afterPhyrexian
  | .demonstrateCopy spellId =>
    let some spell := g.findObject? spellId | return g.finishResolutionChoice
    if spell.zone != .stack then return g.finishResolutionChoice
    let cause := some (g.resolvingOrRuleCause p)
    let (g, copyId?) := g.copyStackSpellWithId spell p (cause := cause)
    let opponents := (g.livingOpponents p).map (·.id)
    let targeted := copyId?.any fun cid =>
      ((g.stackEntry? cid).map (!·.targets.isEmpty)).getD false
    if opponents.isEmpty then
      if targeted then
        if let some cid := copyId? then
          return g.beginResolutionChoice p (.retargetStackObjects #[cid] 0 #[] true)
            s!"{g.playerName p} may choose new targets for the copy"
      return g.finishResolutionChoice
    else if targeted then
      -- CR 702.144a / Ruling 1869: caster retargets their copy before chosen opponent copies and retargets.
      let g := g.chainWork (.restorePending
        (.resolutionChoice p (.chooseOption (.demonstrateOpponent spellId opponents)))
        (promptLog := some s!"{g.playerName p} chooses an opponent to copy {g.name spell} (demonstrate)"))
      if let some cid := copyId? then
        return g.beginResolutionChoice p (.retargetStackObjects #[cid] 0 #[] true)
          s!"{g.playerName p} may choose new targets for the copy"
      return g.finishResolutionChoice
    else if h1 : opponents.size = 1 then
      let opp := opponents[0]'(by omega)
      let (g, _) := g.copyStackSpellWithId spell opp (cause := cause)
      return (g.logMsg s!"{g.playerName opp} copies {g.name spell} (demonstrate)").finishResolutionChoice
    else
      return g.beginResolutionChoice p (.chooseOption (.demonstrateOpponent spellId opponents))
        s!"{g.playerName p} chooses an opponent to copy {g.name spell} (demonstrate)"
  | .limDulsVault owner topIds lookCount lifeCost cause =>
    let g ← g.payLifeCost owner lifeCost (cause := some cause)
    let g := g.pushTopInterpCont (.limDulsVaultLoop owner lookCount lifeCost cause) owner
    let liveTop := topIds.filter fun id => (g.findObject? id).any (·.zone == .library owner)
    if liveTop.size > 1 then
      let g := g.change (.stashedCause (some cause))
      return g.beginResolutionChoice owner
        (.orderObjects liveTop (.library owner)
          "order the cards on the bottom of your library (first listed on bottom)" (onTop := false))
        s!"{g.playerName owner} puts the cards on the bottom of their library in any order"
    else
      let g :=
        if liveTop.isEmpty then g
        else g.moveIdsInOrder liveTop (.library owner) (cause := some cause)
          (log := s!"{g.playerName owner} puts the card on the bottom of their library")
      return g.finishResolutionChoice

/-- Handle `ResolutionChoice.chooseBool`. -/
def answerChooseBool (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId)
    (prompt : String) (cost? : Option CostSpec) (maxTimes : Nat)
    (kind : BoolChoiceKind) (sourceId : Option ObjectId) (guard : BoolChoiceGuard)
    (answer : ChoiceAnswer) : Except String Game := do
  let acceptPath (times : Nat) : Except String Game := do
    if times == 0 then return (← answerChooseBoolDecline g p kind guard)
    if times > maxTimes then throw s!"Pay at most {maxTimes} times"
    let (g, costOk, chainedPicks) ← payAnswerChooseBoolCost g p resolvingForObj sourceId cost? guard times
    let g :=
      if costOk then
        match guard.optionalOnceSource? with
        | some sid => g.record (GameEvent.optionalOnceActed g.turnNumber p sid)
        | none => g
      else g
    if costOk then
      if let some firstPick := chainedPicks[0]? then
        let restPicks := chainedPicks.extract 1 chainedPicks.size
        let nextChoice := mkChainedCostPickChoice g p firstPick sourceId restPicks times
        if g.pending != .none then
          return g.chainWork (.restorePending (.resolutionChoice p nextChoice) none #[])
        else
          return g.beginResolutionChoice p nextChoice
            s!"{g.playerName p} chooses what to {firstPick.phrase}"
    finishAnswerChooseBoolAccept g p kind costOk times
  match answer with
  | .accept => acceptPath 1
  | .decline => answerChooseBoolDecline g p kind guard
  | .mode n =>
    if maxTimes > 1 || cost?.isSome then acceptPath n
    else throw s!"Answer accept or decline ({prompt})"
  | _ =>
    if maxTimes > 1 then throw "Pay (accept, or a number of times), or decline"
    else throw s!"Answer accept or decline ({prompt})"

@[noinline] private def answerChooseObjectsDiscardChain (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec) (remaining : Array PlayerId) (recruit : Bool)
    (drawAfter : Nat) (logSuffix : String) (answer : ChoiceAnswer) : Except String Game := do
  let hand := g.discardableHandIds p
  let singleDiscardStep (id : ObjectId) : Except String Game := do
    let (g, card) ← g.discardPendingCard p p id (logSuffix := logSuffix)
    if recruit then
      let g :=
        if g.sbaPaused then
          g.chainWork (.finishRecruitDiscard p (g.isLand card))
        else
          g.finishRecruitDiscard p (g.isLand card)
      return g.finishResolutionChoice
    else if drawAfter > 0 then
      let g :=
        if g.sbaPaused then
          g.chainWork (.finishPostStep (.drawCardsPlayer p drawAfter none))
        else
          g.draw p drawAfter
      return g.finishResolutionChoice
    else
      return (g.finishChooseDiscardCard p card remaining).finishResolutionChoice
  let declineDiscardChain (g : Game) : Except String Game := do
    let canDecline :=
      hand.isEmpty ||
        match spec.policy with
        | .range minC _ cd _ _ => cd || minC == 0
        | .costPick _ _ cd => cd
        | .discardOrType .. | .maxTotalPower _ | .party => false
    if !canDecline then throw "Choose a card to discard"
    if hand.isEmpty && drawAfter > 0 && (match spec.policy with | .range minC _ _ _ _ => minC > 0 | _ => false) then
      return (g.draw p drawAfter).finishResolutionChoice
    if !recruit && drawAfter == 0 && (g.pendingDiscardsLeft > 0 || !remaining.isEmpty) then
      let perPlayer := max 1 g.discardCountPerPlayer
      let g := g.changes #[.pendingDiscardsLeft 0, .discardCountPerPlayer 0]
      return (if remaining.isEmpty then g.closeCurrentDiscardBatch else g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)).finishResolutionChoice
    let g := if drawAfter > 0 then g.logMsg s!"{g.playerName p} declines to discard" else g
    return g.finishResolutionChoice
  match answer with
  | .discard id => return (← singleDiscardStep id)
  | .objects #[] =>
    if g.thirstDiscardsLeft == 0 then
      return (← declineDiscardChain g)
    else if hand.isEmpty then
      let g := g.change (.thirstDiscardsLeft 0)
      let perPlayer := max 1 g.discardCountPerPlayer
      let g :=
        if remaining.isEmpty then g.closeCurrentDiscardBatch
        else g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)
      return g.finishResolutionChoice
    else
      match spec.policy with
      | .discardOrType count escapeType =>
        throw s!"Discard a {escapeType.oracleWord} card or {Nat.min count hand.size} card(s)"
      | _ => throw "Choose a card to discard"
  | .objects #[id] =>
    let singleStep :=
      recruit || drawAfter > 0 || g.pendingDiscardsLeft > 1 || g.thirstDiscardsLeft > 0 ||
        (match spec.policy with | .range _ maxC _ _ _ => maxC <= 1 | .discardOrType .. => true | _ => false)
    if singleStep then return (← singleDiscardStep id)
    else throw "Choose the required cards to discard"
  | .objects ids =>
    if ids.toList.eraseDups.length != ids.size || !ids.all (hand.contains ·) then
      throw "Choose distinct cards from your hand"
    match spec.policy with
    | .discardOrType count escapeType =>
      let escapeOk := ids.size == 1 && (ids[0]?.bind g.findObject?).any (g.hasType · escapeType)
      let fullOk := ids.size == Nat.min count hand.size
      if !escapeOk && !fullOk then
        throw s!"Discard a {escapeType.oracleWord} card or {Nat.min count hand.size} card(s)"
      let g := g.withBatch none fun g => g.discardHandIdsLoop p ids (logEach := true)
      let g := g.change (.thirstDiscardsLeft 0)
      let perPlayer := max 1 g.discardCountPerPlayer
      let g :=
        if remaining.isEmpty then
          if let .chooseReplacement .. := g.pending then
            g.chainWork (.finishPostStep .closeDiscardBatchStep)
          else g.closeCurrentDiscardBatch
        else if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishPostStep (.continueAfterDiscardStep remaining false perPlayer))
        else
          g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)
      return g.finishResolutionChoice
    | .range minC maxC _ _ _ =>
      let lo := Nat.min minC hand.size
      let hi := Nat.min maxC hand.size
      if ids.size < lo || ids.size > hi then
        throw s!"Choose {lo} card(s) to discard"
      let discardedCards := ids.filterMap g.findObject?
      let g := g.withBatch none fun g => g.discardHandIdsLoop p ids (logEach := true)
      let g := g.finishConniveDiscards discardedCards (clearSource := true)
      let g := g.change (.pendingDiscardsLeft 0)
      let perPlayer := max 1 g.discardCountPerPlayer
      let g :=
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishPostStep (.continueAfterDiscardStep remaining false perPlayer))
        else
          g.continueAfterDiscard remaining (samePlayer := false) (count := perPlayer)
      return g.finishResolutionChoice
    | _ => throw "Choose a card to discard"
  | .decline =>
    if g.thirstDiscardsLeft > 0 then
      let n := g.thirstDiscardsLeft
      let perPlayer := if n > 1 then n else 0
      let tyWord := g.thirstDiscardType.oracleWord
      let art :=
        match tyWord.toList[0]? with
        | some 'a' | some 'e' | some 'i' | some 'o' | some 'u' => "an"
        | _ => "a"
      let g := g.changes #[
        .thirstDiscardsLeft 0,
        .discardCountPerPlayer perPlayer,
        .pendingDiscardsLeft perPlayer]
      let g := g.logMsg
        s!"{g.playerName p} declines to discard {art} {tyWord} card; {g.playerName p} must discard {n} card(s)"
      if hand.isEmpty then
        return (g.continueAfterDiscard (#[p] ++ remaining) (samePlayer := true) (count := max 1 n)).finishResolutionChoice
      else
        let nReq := Nat.min n hand.size
        let nextSpec : ObjectChoiceSpec :=
          { spec with candidates := hand, policy := .range nReq nReq false }
        return g.change (.pending (.resolutionChoice p (.chooseObjects nextSpec)))
    else
      return (← declineDiscardChain g)
  | _ => throw "Choose a card to discard"

@[noinline] private def answerChooseObjectsSpecial (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (answer : ChoiceAnswer) :
    Except String Game := do
  match spec.action with
  | .payPickThen pick next sourceId restPicks paidTimes =>
    let canDecline :=
      match spec.policy with
      | .costPick _ _ cd => cd
      | _ => true
    match answer with
    | .objects ids =>
      let abId := resolvingForObj <|> sourceId
      if let .custom (.removeCounters _ none _ _ allowedKinds) := pick then
        g.validateRemoveCountersPick p sourceId pick none ids (allowedKinds := allowedKinds)
        match resolveCostCounterKinds g ids #[] allowedKinds with
        | .inl (tid, kinds, remIds, acc) =>
          return g.change (.pending (.resolutionChoice p
            (.chooseOption (.counterKind tid kinds remIds acc pick sourceId (some next) restPicks paidTimes canDecline))))
        | .inr finalChosen =>
          return (← finishPayPickThen g p abId sourceId pick
            (finalChosen.map Prod.fst) (finalChosen.map Prod.snd) next restPicks paidTimes)
      return (← finishPayPickThen g p abId sourceId pick ids #[] next restPicks paidTimes)
    | .decline =>
      if !canDecline && g.costPicksPayable p sourceId #[pick] then
        throw s!"You must {pick.phrase}"
      let g := g.deliverBoolChoice false 0
      return g.finishResolutionChoice
    | _ =>
      throw (if canDecline then s!"Choose what to {pick.phrase}, or decline"
        else s!"Choose what to {pick.phrase}")
  | .createTokenCopy mods count tapped attacking attackingTarget extraCounters cause sourceId attackTargetOptions =>
    match answer with
    | .decline =>
      if spec.candidates.isEmpty then return g.finishResolutionChoice
      else throw "Choose one of the tied objects to copy"
    | ans =>
      let chosen? : Option ObjectId :=
        match ans with
        | .objects #[oid] => if spec.candidates.contains oid then some oid else none
        | .mode idx => spec.candidates[idx]?
        | _ => none
      let some oid := chosen? | throw "Choose one of the tied objects to copy"
      let g :=
        if attacking && attackingTarget.isNone then
          g.createAndMarkTokensAttacking p (.copyOf (.target 0) mods) count tapped true
            (sourceId := sourceId) (cause := cause)
            (copyEnv := { controller := p, targetSlots := #[#[.permanent oid]] })
            (extraCounters := extraCounters) (attackTargetOptions := attackTargetOptions)
        else
          match g.resolveCopyTokenForObject? oid mods with
          | none => g.logMsg "no token is created (CR 111.5 / 111.12)"
          | some printed =>
            let resolvedTarget := g.resolveEnteringAttackTarget? p attacking attackingTarget
            let isAttacking := resolvedTarget.isSome
            (g.createToken p printed (tapped := tapped) (attacking := isAttacking)
              (attackingTarget := resolvedTarget) (extraCounters := extraCounters)
              (recordRecent := true) (cause := cause) (count := count)).1
      return g.finishResolutionChoice
  | .discardFromRevealedHand victim permanentOnly =>
    let cands := g.revealedHandChoices victim permanentOnly
    match answer with
    | .objects #[id] =>
      if !cands.contains id then throw "That card can't be chosen"
      return (g.discardFromHand victim id (chooser := some p)).finishResolutionChoice
    | .decline =>
      if cands.isEmpty then return g.finishResolutionChoice
      else throw "Choose one card from the revealed hand"
    | _ => throw "Choose one card from the revealed hand"
  | _ => return g

/-- Finish moving a resolving cipher spell card off the stack when its controller
declines to encode it onto a creature (CR 702.99a / 608.2n / OTC rulings 10959, 11040). -/
@[noinline] private def finishDeclinedCipherSpell (g : Game) (p : PlayerId)
    (spellId : ObjectId) (finishCause : EventCause) : Game :=
  match g.findObject? spellId with
  | some obj =>
    if obj.zone == Zone.stack then
      let hasActiveBuyback := g.hasBuyback obj && GameEvent.wasBuybackPaid g.events obj.id
      let hasParadigm := (g.currentKeywords obj).contains (.simple (.mechanic .paradigm))
      let hasFlashback := g.castViaFlashback obj
      let hasHarmonize := g.castViaHarmonize obj
      let hasAftermath := g.castViaAftermath obj
      let hasJumpStart := g.castViaJumpStart obj
      if hasParadigm then
        let objName := g.name obj
        let (g, _) := g.move obj.id Zone.exile none
          (verb := some .resolve) (actor := some p) (cause := some finishCause)
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishPostStep (.logExiledIfInExile obj.id s!"{objName} is exiled (paradigm)"))
        else if (g.followMovedToZone? obj.id (· == Zone.exile)).isSome then
          g.logMsg s!"{objName} is exiled (paradigm)"
        else g
      else if (hasFlashback || hasHarmonize || hasAftermath || hasJumpStart) && !hasActiveBuyback then
        let objName := g.name obj
        let tag :=
          if hasFlashback then "flashback"
          else if hasHarmonize then "harmonize"
          else if hasAftermath then "aftermath"
          else "jump-start"
        let (g, _) := g.move obj.id Zone.exile none
          (verb := some .resolve) (actor := some p) (cause := some finishCause)
        if let .chooseReplacement .. := g.pending then
          g.chainWork (.finishPostStep (.logExiledIfInExile obj.id s!"{objName} is exiled ({tag})"))
        else if (g.followMovedToZone? obj.id (· == Zone.exile)).isSome then
          g.logMsg s!"{objName} is exiled ({tag})"
        else g
      else
        g.moveToOwnerGraveyard obj s!"{g.name obj} goes to the graveyard"
          (verb := some .resolve) (actor := some p) (cause := some finishCause)
    else g
  | none => g

@[noinline] def answerChooseObjectsGeneralDecline (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec) (canDecline : Bool) (effMin : Nat) : Except String Game := do
  if !canDecline && effMin > 0 then
    match spec.action with
    | .sacrificeOne _ => throw "Not time to decline"
    | _ => throw s!"Choose at least {effMin} ({spec.prompt})"
  match spec.action with
  | .openingBeginExileHand remainingIds =>
    let wasAwaiting := g.awaitingOpeningBegin
    let g := g.continueOpeningBegin remainingIds
    return if wasAwaiting then g else g.finishResolutionChoice
  | .resumeInterp =>
    let g := match spec.declineLog? with | some msg => g.logMsg msg | none => g
    return (g.deliverObjectsChoice #[]).finishResolutionChoice
  | .finishSearch dest after kind noneEligible shufflesLibrary libraryOwner? exileRest searchZones exileForCtrl? searcher? =>
    return (g.finishLibrarySearch p #[] dest after kind (noneEligible := noneEligible)
      (shufflesLibrary := shufflesLibrary) (libraryOwner? := libraryOwner?) (exileRest := exileRest)
      (searchZones := searchZones) (exileForController? := exileForCtrl?)
      (searcher? := searcher?)).finishResolutionChoice
  | .finishSearchOppHand searcher libOwner allFound shufflesLibrary after cause =>
    return (g.finishLibrarySearchOppHand p searcher libOwner #[] allFound shufflesLibrary after cause).finishResolutionChoice
  | .finishSearchOppDest searcher libOwner allFound chosenDest chosenMods restDest restMods shufflesLibrary after cause =>
    return (g.finishLibrarySearchOppDest p searcher libOwner #[] allFound chosenDest chosenMods restDest restMods shufflesLibrary after cause).finishResolutionChoice
  | .finishSearchDual secondPred dest after kind shufflesLibrary libOwner? exileRest searchZones exileForCtrl? searcher? firstFound? =>
    match firstFound? with
    | some firstIds =>
      return (g.finishLibrarySearch p firstIds dest after kind (noneEligible := firstIds.isEmpty)
        (shufflesLibrary := shufflesLibrary) (libraryOwner? := libOwner?) (exileRest := exileRest)
        (searchZones := searchZones) (exileForController? := exileForCtrl?)
        (searcher? := searcher?)).finishResolutionChoice
    | none =>
      let searcher := searcher?.getD p
      let libOwner := libOwner?.getD searcher
      let env : EvalEnv := { controller := searcher }
      let cands2 := (((g.findPlayer? libOwner).map (·.library)).getD #[]).filter fun oid =>
        (g.findObject? oid).any fun o => EvalExpr.evalObjectPred g env (.live o) secondPred
      if cands2.isEmpty then
        return (g.finishLibrarySearch p #[] dest after kind (noneEligible := true)
          (shufflesLibrary := shufflesLibrary) (libraryOwner? := libOwner?) (exileRest := exileRest)
          (searchZones := searchZones) (exileForController? := exileForCtrl?)
          (searcher? := searcher?)).finishResolutionChoice
      else
        return g.change (.pending (.resolutionChoice p (.chooseObjects {
          candidates := cands2
          prompt := "choose up to one matching second card, or decline"
          policy := .range 0 1 true
          defaultPick := .agentFirst 1
          action := .finishSearchDual secondPred dest after kind shufflesLibrary libOwner?
            exileRest searchZones exileForCtrl? searcher? (firstFound? := some #[])
        })))
  | .chooseSubsetTotalPower maxPower rem chosen cause =>
    return (g.stepChooseSubsetTotalPower maxPower rem (chosen.push (p, #[])) cause).finishResolutionChoice
  | .chooseParty allPlayers rem chosen cause =>
    return (g.stepChooseParty allPlayers rem (chosen.push (p, #[])) cause).finishResolutionChoice
  | .chooseUpToKeepThenSacrificeRest filter keepCount rem chosen cause destroyInstead destroyFilter? =>
    return (g.stepChooseUpToKeepThenSacrificeRest filter keepCount rem (chosen.push (p, #[])) cause destroyInstead destroyFilter?).finishResolutionChoice
  | .eachDiscardOrSacrifice cardPred permPred rem chosen cause =>
    let (g1, out?) := g.stepEachDiscardOrSacrifice cardPred permPred rem chosen cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .eachDiscardThenDrawIfNot ctrl pred allTargets rem chosen cause =>
    let (g1, out?) := g.stepEachDiscardThenDrawIfNot ctrl pred allTargets rem chosen cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .eachPlayerChooseExile ctrl filter maxPerPlayer rem chosen cause destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen =>
    return (g.stepEachPlayerChooseExile ctrl filter maxPerPlayer rem chosen cause destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen).finishResolutionChoice
  | .eachPlayerMayPutCounters ctrl kind amount goadChosen cantAtk rem chosen cause =>
    return (g.stepEachPlayerMayPutCounters ctrl kind amount goadChosen cantAtk rem chosen cause).finishResolutionChoice
  | .attachFoundEquipmentToHost _ libOwner shufflesLibrary after _ =>
    let g := if shufflesLibrary then g.shuffleSearch libOwner after else g
    return g.finishResolutionChoice
  | .eachMayPutPermanentFromHand rem cause =>
    return (g.stepEachMayPutPermanentFromHand rem cause).finishResolutionChoice
  | .secretCouncilVotePermanent ctrl cands ctrKind tapAfter rem votes cause _ =>
    return (g.stepSecretCouncilVotePermanent ctrl cands ctrKind tapAfter rem votes cause).finishResolutionChoice
  | .eachOpponentExilesGreatestPower ctrl srcId? dealDmg rem chosen cause =>
    return (g.stepEachOpponentExilesGreatestPower ctrl srcId? dealDmg rem chosen cause).finishResolutionChoice
  | .eachPlayerReturnsFromGraveyard maxCount rem chosen cause =>
    return (g.stepEachPlayerReturnsFromGraveyard maxCount rem chosen cause).finishResolutionChoice
  | .eachOpponentChoosesPermanent ctrl pred rem chosen cause =>
    let (g1, out?) := g.stepEachOpponentChoosesPermanent ctrl pred rem chosen cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .seventhDoctorChooseCard ctrl _ cause =>
    let (g1, _) := g.createToken ctrl clueToken (cause := some cause)
    let g1 := (g1.record (GameEvent.investigated g1.turnNumber ctrl (cause := cause)))
      |>.logMsg s!"{g1.playerName ctrl} investigates"
    let g2 := (g1.deliverStepOutcomeToInterp? { createdCount := 1, succeeded := true }).getD g1
    return g2.finishResolutionChoice
  | .chooseLeftCreatureToCopy grantMenace rem chosen cause =>
    let (g1, out?) := g.stepChooseLeftCreatureToCopy grantMenace rem chosen cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .metaCrisisChooseFirst rem chosen cause =>
    let (g1, out?) := g.stepMetaCrisisChooseFirst rem chosen cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .metaCrisisChooseSecond firstId rem chosen cause =>
    let (g1, out?) := g.stepMetaCrisisChooseFirst rem (chosen.push (p, firstId, none)) cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .copyForEachChosenTarget _ _ _ _ =>
    return g.finishResolutionChoice
  | .chooseCraftCard _ _ _ =>
    return g.finishResolutionChoice
  | .chooseNextExplorer pool cause =>
    let g := if pool.isEmpty then g else g.pushTopInterpCont (.afterExploreLoop none pool cause) p
    return g.finishResolutionChoice
  | .chooseRingBearer rem =>
    let pick := spec.candidates[0]?
    let g := (g.temptWithTheRing p pick).finishResolutionChoice
    return g.stepTemptWithRingPlayers rem
  | .eachOpponentChooseDistinctToBattlefield ctrl zones filter rem chosen cause =>
    return (g.stepEachOpponentChooseDistinctToBattlefield ctrl zones filter rem chosen cause).finishResolutionChoice
  | .chooseLinkedExileObject srcId =>
    return (g.changeObject srcId (.linkedObjects #[])).finishResolutionChoice
  | .waterbendResolutionTap payer _ _ _ _ _ =>
    let g := g.logMsg s!"{g.playerName payer} declines to waterbend"
    return (g.deliverBoolChoice false 0).finishResolutionChoice
  | .avernaCascadeLand p maxMv cause castCard? exiled =>
    let others := match castCard? with
      | some cid => exiled.filter (· != cid)
      | none => exiled
    return (g.finishAvernaCascadeLand p maxMv cause castCard? others).finishResolutionChoice
  | .toHand | .creaturesToBattlefield | .landsTappedGainLife _
  | .keepDestroyRest | .amassArmy .. | .putCounters .. =>
    let cause := g.stashedCause.orElse (fun _ => spec.candidates[0]?.bind g.lastMoveCauseOf?)
    let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
    return (g.finishChooseCards p #[] spec.action (cause := cause)).finishResolutionChoice
  | .riddlesSplit looked =>
    return (g.continueRiddlesSplit p #[] looked).finishResolutionChoice
  | .attachEquipment .. =>
    let g := (g.deliverStepOutcomeToInterp? { objects := #[], succeeded := false }).getD g
    return (g.logMsg s!"{g.playerName p} declines to attach Equipment").finishResolutionChoice
  | .putFromHand _ isArtifact =>
    let g :=
      if isArtifact then
        g.logMsg s!"{g.playerName p} declines to put an artifact onto the battlefield"
      else g
    return g.finishResolutionChoice
  | .extrapolatePick _ | .sacrificeOne _ =>
    return g.finishResolutionChoice
  | .chooseAdditionalSacrifice _ =>
    let g := g.changes #[
      .pending .none,
      .proposal (.additionalSacrificeAnnounced true),
      .proposal (.additionalSacrificeIds #[])]
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseCasualtySacrifice _ _ =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let powers := (g.proposedSpellKeywords prop spell).filterMap fun | .counted .casualty n => some n | _ => none
    let nextIdx := prop.casualtyPendingIdx + 1
    let done := nextIdx >= powers.size
    let g := g.changes #[
      .pending .none,
      .proposal (.casualtyPendingIdx nextIdx),
      .proposal (.casualtyAnnounced done)]
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseBargainSacrifice _ =>
    let g := g.changes #[
      .pending .none,
      .proposal (.bargained false),
      .proposal (.bargainAnnounced true),
      .proposal (.bargainSacrificeId none)]
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseConspireTap _ =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let conspireCnt := ((g.proposedSpellKeywords prop spell).filter (· == .simple (.mechanic .conspire))).size
    let nextIdx := prop.conspirePendingIdx + 1
    let done := nextIdx >= conspireCnt
    let g := g.changes #[
      .pending .none,
      .proposal (.conspirePendingIdx nextIdx),
      .proposal (.conspireAnnounced done)]
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseBlightTarget _ amount _ _ _ =>
    throw s!"Must choose a creature you control to blight {amount} (CR 701.68a)"
  | .chooseBolsterTarget _ amount _ _ _ =>
    throw s!"Must choose a creature you control with the least toughness to bolster {amount} (CR 701.39a)"
  | .chooseSpellBlight _ amount =>
    throw s!"Must choose a creature you control to blight {amount} (CR 701.68a)"
  | .chooseOnePerPlayerUnshared .. =>
    throw "Must choose a creature that player controls"
  | .chooseOnePerSubtype .. =>
    throw "Must choose a land of that basic land type"
  | .exileOnePerControlledColor ctrl tail revealed exiled castPerm rest cause =>
    return (g.stepExileOnePerControlledColor ctrl tail revealed exiled castPerm rest cause).finishResolutionChoice
  | .takeOnePerCardType ctrl tail revealed taken dest rest cause =>
    return (g.stepTakeOnePerCardType ctrl tail revealed taken dest rest cause).finishResolutionChoice
  | .takeOnePerExactColorPair .. =>
    throw "Must choose a card of that exact color pair"
  | .eachExilesCardOrPermanent .. =>
    throw "Must choose a card from your hand or a permanent you control to exile"
  | .moveAuraToAnotherSameController .. =>
    throw "Must choose another permanent to attach the Aura to"
  | .finishSearchMulti remPreds foundSoFar dest after kind shufflesLibrary libOwner? exileRest searchZones exileForCtrl? searcher? =>
    return (stepSearchMulti g (searcher?.getD p) remPreds foundSoFar dest after kind
      shufflesLibrary libOwner? exileRest searchZones exileForCtrl?).finishResolutionChoice
  | .putCounterPerColor .. =>
    throw "Choose a permanent to put a counter on"
  | .pairFightNext .. =>
    throw "Must choose a creature to fight (CR 701.14)"
  | .cipherEncode spellId finishCause =>
    return (finishDeclinedCipherSpell g p spellId finishCause).finishResolutionChoice
  | .enlistCreature _ remainingAttackers enlistedPairs declarer allIds defender each planeswalkers exertAttackers =>
    let already := enlistedPairs.map Prod.snd
    let cands := g.legalEnlistCandidates declarer allIds already
    match remainingAttackers[0]? with
    | some nextAtk =>
      if !cands.isEmpty then
        let rest := remainingAttackers.extract 1 remainingAttackers.size
        let atkName := (g.findObject? nextAtk).map g.name |>.getD "attacking creature"
        return g.change (.pending (.resolutionChoice declarer (.chooseObjects {
          candidates := cands
          prompt := s!"may tap a creature to enlist with {atkName} (choose <id>), or decline"
          policy := .range 0 1 true
          defaultPick := .decline
          action := .enlistCreature nextAtk rest enlistedPairs declarer allIds defender each planeswalkers exertAttackers
          liveZone? := some .battlefield
          requireUntapped := true
        })))
      else
        (g.change (.pending .declareAttackers)).commitDeclaredAttackersWith trampolineDrain
          declarer allIds defender each planeswalkers exertAttackers enlistedPairs
    | none =>
      (g.change (.pending .declareAttackers)).commitDeclaredAttackersWith trampolineDrain
        declarer allIds defender each planeswalkers exertAttackers enlistedPairs
  | .chooseEscalateTap _ =>
    throw "Must choose untapped creature(s) to tap for escalate (CR 702.120a)"
  | .chooseEscalateDiscard _ =>
    throw "Must choose card(s) to discard for escalate (CR 702.120a)"
  | .chooseEmergeSacrifice _ emOpt =>
    let noun := if emOpt.fromQuality?.isSome then "permanent" else "creature"
    let cite := if emOpt.fromQuality?.isSome then "CR 702.119b" else "CR 702.119a"
    throw s!"Must choose a {noun} to sacrifice for emerge ({cite})"
  | .chooseOfferingSacrifice _ _ requiredForFlash =>
    if requiredForFlash then
      throw "Must choose an eligible permanent to sacrifice for offering (CR 702.48a)"
    else
      let g := g.changes #[
        .pending .none,
        .proposal (.offeringAnnounced true),
        .proposal (.offeringPaid false),
        .proposal (.offeringSacrificeId none),
        .proposal (.offeringManaReduction none)]
      return g.advanceProposalWindow .afterAdditionalCost
  | .chooseSpellCostObject _ _ isReveal =>
    if isReveal then
      throw "Must reveal card(s) from your hand as an additional cost (CR 601.2h)"
    else
      throw "Must choose object(s) as an additional cost (CR 601.2h)"
  | .choosePreUnattach _ =>
    throw "Must choose an attached Equipment to unattach (CR 601.2b)"
  | .discardChain .. | .discardFromRevealedHand .. | .createTokenCopy .. | .payPickThen .. =>
    return g.finishResolutionChoice

@[noinline] def validateGeneralObjectPick (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec) (effMin maxCount : Nat) (distinctNames : Bool)
    (maxTotalManaValue? : Option Nat) (maxTotalPower? : Option Int) (ids : Array ObjectId) : Except String Unit := do
  if ids.toList.eraseDups.length != ids.size then
    throw "Choose each card only once"
  if ids.size > maxCount then
    throw s!"Choose at most {maxCount} card(s)"
  if ids.size < effMin then
    throw s!"Choose at least {effMin} ({spec.prompt})"
  if !ids.all (spec.candidates.contains ·) then
    match spec.action, ids.find? (!spec.candidates.contains ·) with
    | .sacrificeOne _, some badId =>
      let nm := ((g.findObject? badId).map g.name).getD "that object"
      throw s!"Can't sacrifice {nm}"
    | .attachEquipment _ _ false, some badId =>
      let nm := ((g.findObject? badId).map g.name).getD "that object"
      throw s!"{nm} is not an Equipment you control"
    | _, _ => throw "That object can't be chosen"
  if let some zk := spec.liveZone? then
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      let ok :=
        match zk with
        | .battlefield => o.isOnBattlefield && (!spec.requireUntapped || !o.status.tapped)
        | .hand => o.zone == Zone.hand p && isDiscardableCard o
        | .outside =>
          g.canChooseOutsideGame ((g.controllingPlayerOf? p).getD p) p && o.zone == Zone.outside p
        | _ => o.zone.kind == zk
      if !ok then
        if zk == .outside && !g.canChooseOutsideGame ((g.controllingPlayerOf? p).getD p) p then
          throw s!"{g.playerName p} cannot choose cards from outside the game while controlled by another player (CR 724.5b)"
        throw s!"{g.name o} can't be chosen"
  if distinctNames then
    let names := ids.filterMap (fun id => (g.findObject? id).map g.name)
    if names.toList.eraseDups.length != names.size then
      throw "Choose cards with different names"
  if spec.distinctPowers then
    let powers := ids.filterMap (fun id => (g.findObject? id).map g.power)
    if powers.toList.eraseDups.length != powers.size then
      throw "Choose cards with different powers"
  if spec.distinctManaValues then
    let mvs := ids.filterMap (fun id => (g.findObject? id).map g.objectManaValue)
    if mvs.toList.eraseDups.length != mvs.size then
      throw "Choose cards with different mana values"
  if let some minTypes := spec.minCardTypes? then
    let distinctTypes := ids.foldl (fun acc id =>
      match g.findObject? id with
      | some o => (g.types o).foldl (fun a ty => if a.contains ty then a else a.push ty) acc
      | none => acc) #[]
    if distinctTypes.size < minTypes then
      throw s!"Choose cards with at least {minTypes} card types among them"
  if spec.shareLandType && ids.size ≥ 2 then
    let landSubtypesOf (id : ObjectId) : Array CardSubtype :=
      match g.findObject? id with
      | some o => (g.subtypes o).filter (·.kind == .land)
      | none => #[]
    match ids[0]? with
    | some id0 =>
      let subs0 := landSubtypesOf id0
      if !subs0.any (fun s => ids.all (fun id => (landSubtypesOf id).contains s)) then
        throw "Chosen cards must share a land type"
    | none => pure ()
  if let some maxMv := maxTotalManaValue? then
    let totalMv := ids.foldl (fun acc id => acc + ((g.findObject? id).map g.objectManaValue).getD 0) 0
    if totalMv > maxMv then
      throw s!"Total mana value of chosen cards ({totalMv}) exceeds {maxMv}"
  if let some maxPw := maxTotalPower? then
    let totalPw : Int := ids.foldl (fun acc id => acc + ((g.findObject? id).map g.power).getD 0) 0
    if totalPw > maxPw then
      throw s!"Total power of chosen creatures ({totalPw}) exceeds {maxPw}"
  match spec.policy with
  | .party =>
    if !g.isValidPartySelection p ids then
      throw "Chosen creatures must form a valid party (up to one each of Cleric, Rogue, Warrior, and Wizard)"
  | _ => pure ()

@[noinline] private def answerChooseObjectsAttachEquipment (g : Game) (p : PlayerId)
    (hostId : ObjectId) (anyNumber : Bool) (ids : Array ObjectId) : Except String Game := do
  if ids.isEmpty then
    let g := (g.deliverStepOutcomeToInterp? { objects := #[], succeeded := false }).getD g
    return (g.logMsg s!"{g.playerName p} declines to attach Equipment").finishResolutionChoice
  let some host := g.findObject? hostId
    | let g := (g.deliverStepOutcomeToInterp? { objects := #[], succeeded := false }).getD g
      return g.finishResolutionChoice
  if !host.isOnBattlefield then
    let g := (g.deliverStepOutcomeToInterp? { objects := #[], succeeded := false }).getD g
    return g.finishResolutionChoice
  if !anyNumber then
    match ids[0]? with
    | none =>
      let g := (g.deliverStepOutcomeToInterp? { objects := #[], succeeded := false }).getD g
      return g.finishResolutionChoice
    | some id =>
      let some eq := g.findObject? id | throw "no such object"
      if !eq.isOnBattlefield || !g.controlledBy eq p || !g.isEquipment eq ||
          eq.attachedTo == some hostId || !g.canAttachEquipmentTo eq host then
        throw s!"Can't attach {g.name eq}"
      let g := g.attachSourceToWithExpiry eq host
      let g := (g.deliverStepOutcomeToInterp? { objects := #[eq.id], succeeded := true }).getD g
      return g.finishResolutionChoice
  else
    let g := g.withBatch none fun g => Id.run do
      let mut g := g
      for id in ids do
        match g.findObject? id, g.findObject? hostId with
        | some eq, some h =>
          if eq.attachedTo != some hostId && g.canAttachEquipmentTo eq h then
            g := g.attachSourceToWithExpiry eq h
        | _, _ => pure ()
      return g
    return g.finishResolutionChoice

@[noinline] private def answerChooseObjectsPutFromHand (g : Game) (p : PlayerId)
    (tapped isArtifact : Bool) (ids : Array ObjectId) : Except String Game := do
  match ids[0]? with
  | none =>
    let g :=
      if isArtifact then
        g.logMsg s!"{g.playerName p} declines to put an artifact onto the battlefield"
      else g
    return g.finishResolutionChoice
  | some id =>
    let some o := g.findObject? id | throw "no such object"
    if !isDiscardableCard o || o.zone != Zone.hand p then
      throw s!"{g.name o} is not in your hand"
    if isArtifact && !g.isArtifact o then
      throw s!"{g.name o} is not an artifact card"
    let isLand := g.isLand o
    let name := g.name o
    let effCause? : Option EventCause :=
      g.topInterp?.bind fun st =>
        if st.ctx.oneShotEffectId.raw != 0 then
          some (.oneShotEffect (some st.ctx.oneShotEffectId) st.ctx.sourceId (some st.ctx.controller))
        else none
    let (g, newId) := g.putOntoBattlefield id p (tapped := tapped) (cause := effCause?)
    let artLog? : Option String :=
      if isArtifact then some s!"{g.playerName p} puts {name} onto the battlefield" else none
    let g :=
      if g.sbaPaused || (match g.pending with | .chooseReplacement .. => true | _ => false) then
        g.chainWork (.finishPostStep (.enteredBattlefieldSilent id (isLand && !isArtifact) artLog?))
      else
        match g.followMovedToZone? id (· == Zone.battlefield) with
        | some entered =>
          let g := match artLog? with | some msg => g.logMsg msg | none => g
          if isLand && !isArtifact then g.afterLandEnters entered
          else g.afterPermanentEnters entered
        | none =>
          let _ := newId
          g
    return g.finishResolutionChoice

@[noinline] private def answerChooseObjectsProposalPick (g : Game) (p : PlayerId)
    (action : ObjectChoiceAction) (ids : Array ObjectId) : Except String Game := do
  match action with
  | .chooseAdditionalSacrifice _ =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let prop' : ProposedSpell :=
      { prop with additionalSacrificeAnnounced := true, additionalSacrificeIds := ids }
    let gWithProp := g.changes #[
      .pending .none,
      .proposal (.additionalSacrificeAnnounced true),
      .proposal (.additionalSacrificeIds ids)]
    let (_, newCost) := prop'.effectiveFaceAndCost gWithProp spell
    let g := gWithProp.changeProposal (.cost newCost)
    let g :=
      if ids.isEmpty then g
      else
        (g.record (GameEvent.announced g.turnNumber prop.spellId (costs := ids.map .sacrifice))).logMsg
          s!"{g.playerName p} announces sacrificing {ids.size} permanent(s) as an additional cost"
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseCasualtySacrifice _ minPower =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let powers := (g.proposedSpellKeywords prop spell).filterMap fun | .counted .casualty n => some n | _ => none
    let nextIdx := prop.casualtyPendingIdx + 1
    let done := nextIdx >= powers.size
    match ids[0]? with
    | none =>
      let g := g.changes #[
        .pending .none,
        .proposal (.casualtyPendingIdx nextIdx),
        .proposal (.casualtyAnnounced done)]
      return g.advanceProposalWindow .afterAdditionalCost
    | some cid =>
      let some perm := g.findObject? cid | throw "That creature is no longer on the battlefield"
      if !(perm.isOnBattlefield && g.isCreature perm && g.controlledBy perm p &&
          !g.cantSacrificeObject p perm && g.power perm ≥ Int.ofNat minPower &&
          !prop.additionalSacrificeIds.contains cid && !prop.casualtySacrificeIds.contains cid) then
        throw s!"Must choose a creature you control with power {minPower} or greater not already chosen (CR 702.153a)"
      let newTimes := prop.timesCasualty + 1
      let g := g.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.casualty newTimes]))
      let g := g.changes #[
        .pending .none,
        .proposal (.timesCasualty newTimes),
        .proposal (.casualtySacrificeIds (prop.casualtySacrificeIds.push cid)),
        .proposal (.casualtyPendingIdx nextIdx),
        .proposal (.casualtyAnnounced done)]
      let g := g.logMsg s!"{g.playerName p} announces casualty {minPower} (sacrificing {g.name perm})"
      return g.advanceProposalWindow .afterAdditionalCost
  | .chooseBargainSacrifice _ =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    match ids[0]? with
    | none =>
      let g := g.changes #[
        .pending .none,
        .proposal (.bargained false),
        .proposal (.bargainAnnounced true),
        .proposal (.bargainSacrificeId none)]
      return g.advanceProposalWindow .afterAdditionalCost
    | some cid =>
      let some perm := g.findObject? cid | throw "That permanent is no longer on the battlefield"
      if !(perm.isOnBattlefield && g.controlledBy perm p &&
          !g.cantSacrificeObject p perm &&
          (g.isArtifact perm || g.isEnchantment perm || perm.printed.isToken) &&
          !prop.additionalSacrificeIds.contains cid && !prop.casualtySacrificeIds.contains cid) then
        throw "Must choose an artifact, enchantment, or token you control not already chosen (CR 702.166a)"
      let prop' := { prop with bargained := true, bargainAnnounced := true, bargainSacrificeId := some cid }
      let gWithProp := g.changes #[
        .pending .none,
        .proposal (.bargained true),
        .proposal (.bargainAnnounced true),
        .proposal (.bargainSacrificeId (some cid))]
      let gWithProp := gWithProp.record (GameEvent.announced g.turnNumber prop.spellId (costs := #[.bargain cid]))
      let (_, newCost) := prop'.effectiveFaceAndCost gWithProp spell
      let g := gWithProp.changeProposal (.cost newCost)
      let g := g.logMsg s!"{g.playerName p} announces bargain (sacrificing {g.name perm})"
      return g.advanceProposalWindow .afterAdditionalCost
  | .chooseConspireTap _ =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some spell := g.findObject? prop.spellId | return g.change (.pending .none)
    let conspireCnt := ((g.proposedSpellKeywords prop spell).filter (· == .simple (.mechanic .conspire))).size
    let nextIdx := prop.conspirePendingIdx + 1
    let done := nextIdx >= conspireCnt
    if ids.size != 2 then
      throw "Choose two untapped creatures that share a color with this spell for conspire (CR 702.78a)"
    let spellCols := g.colors spell
    for cid in ids do
      let some perm := g.findObject? cid | throw "That creature is no longer on the battlefield"
      if !(perm.isOnBattlefield && g.isCreature perm && g.controlledBy perm p &&
          !perm.status.tapped && !prop.conspireTapIds.contains cid &&
          Color.all.any fun c => spellCols.contains c && (g.colors perm).contains c) then
        throw "Must choose two untapped creatures you control that share a color with this spell (CR 702.78a)"
    let newTimes := prop.timesConspire + 1
    let g := g.changes #[
      .pending .none,
      .proposal (.timesConspire newTimes),
      .proposal (.conspireTapIds (prop.conspireTapIds ++ ids)),
      .proposal (.conspirePendingIdx nextIdx),
      .proposal (.conspireAnnounced done)]
    let g := g.logMsg s!"{g.playerName p} announces conspire (CR 702.78a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseSpellBlight spellId amount =>
    let some prop := g.proposedSpell | return g.change (.pending .none)
    let some cid := ids[0]? | throw s!"Choose a creature you control to blight {amount}"
    let some perm := g.findObject? cid | throw "That creature is no longer on the battlefield"
    if !(perm.isOnBattlefield && g.isCreature perm && g.controlledBy perm p &&
        !g.cantPutCountersOn perm .minusOneMinusOne amount) then
      throw s!"{g.name perm} cannot receive -1/-1 counters (CR 701.68b / 122.4)"
    let cause := EventCause.costPayment .blight p (some spellId)
    let g := g.changes #[.pending .none, .proposal (.needsBlight 0)]
    let g := g.record (GameEvent.announced g.turnNumber spellId
      (costs := #[.blight amount]) (cause := some cause))
    let g := g.putCountersDeferredLog cid .minusOneMinusOne amount (some p)
      (.playerPutsOn p) (cause := some cause)
    g.finishProposedSpellCosts .finalize (!prop.resolutionCast)
  | .chooseEscalateTap _ =>
    let g := g.changes #[
      .pending .none,
      .proposal (.escalateAnnounced true),
      .proposal (.escalateTapIds ids)]
    let g := g.logMsg s!"{g.playerName p} chooses {ids.size} permanent(s) to tap for escalate (CR 702.120a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseEscalateDiscard _ =>
    let g := g.changes #[
      .pending .none,
      .proposal (.escalateAnnounced true),
      .proposal (.escalateDiscardIds ids)]
    let g := g.logMsg s!"{g.playerName p} chooses {ids.size} card(s) to discard for escalate (CR 702.120a)"
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseEmergeSacrifice spellId emOpt =>
    let isQuality := emOpt.fromQuality?.isSome
    let noun := if isQuality then "permanent" else "creature"
    let cite := if isQuality then "CR 702.119b" else "CR 702.119a"
    let some sacId := ids[0]?
      | throw s!"Must choose a {noun} to sacrifice for emerge ({cite})"
    let some prop := g.proposedSpell | throw "No spell is waiting for emerge sacrifice"
    let some spell := g.findObject? spellId | throw "The spell left the stack"
    let sacName := ((g.findObject? sacId).map g.name).getD s!"a {noun}"
    let prop' : ProposedSpell :=
      { prop with
        chosenAltCast := some .emerge
        emergeAnnounced := true
        emergeCost? := some emOpt
        emergeSacrificeId? := some sacId
        altCostSpec? := some emOpt.cost
        alternativeCost := true }
    let (_, newCost) := prop'.effectiveFaceAndCost g spell
    let g := g.record (GameEvent.announced g.turnNumber spellId (costs := #[.emerge sacId]))
    let g := g.changes #[
      .pending .none,
      .proposal (.emergeSacrificeId (some sacId)),
      .proposal (.cost newCost)]
    let g := g.logMsg s!"{g.playerName p} chooses {sacName} to sacrifice for emerge ({cite})"
    return g.advanceProposalWindow .afterAdditionalCost
  | .chooseOfferingSacrifice spellId qual requiredForFlash =>
    let some prop := g.proposedSpell | throw "No spell is waiting for offering sacrifice"
    let some spell := g.findObject? spellId | throw "The spell left the stack"
    match ids[0]? with
    | none =>
      if requiredForFlash then
        throw "Must choose an eligible permanent to sacrifice for offering (CR 702.48a)"
      else
        let g := g.changes #[
          .pending .none,
          .proposal (.offeringAnnounced true),
          .proposal (.offeringPaid false),
          .proposal (.offeringSacrificeId none),
          .proposal (.offeringManaReduction none)]
        return g.advanceProposalWindow .afterAdditionalCost
    | some sacId =>
      let some perm := g.findObject? sacId | throw "That permanent is no longer on the battlefield"
      if !(g.eligibleOfferingSacrifices p spellId qual).any (·.id == sacId) then
        throw s!"{g.name perm} cannot be sacrificed for offering (CR 702.48a)"
      -- CR 702.48b: Choose which matching permanent to sacrifice at CR 601.2b and lock its
      -- copiable mana cost for the CR 601.2f cost reduction; the sacrifice itself happens at
      -- CR 601.2h in `finishProposedSpellCostsWith`, so the permanent remains on the battlefield
      -- through targeting (601.2c) and mana abilities (601.2g).
      let sacMc : ManaCost := (g.copiableValues perm).manaCost
      let sacName := g.name perm
      let prop' : ProposedSpell :=
        { prop with
          offeringAnnounced := true
          offeringPaid := true
          offeringSacrificeId? := some sacId
          offeringManaReduction? := some sacMc }
      let (_, newCost) := prop'.effectiveFaceAndCost g spell
      let g := g.record (GameEvent.announced g.turnNumber spellId (costs := #[.sacrifice sacId])
        (cause := some (.costPayment .offering p (some spellId))))
      let g := g.changes #[
        .pending .none,
        .proposal (.offeringAnnounced true),
        .proposal (.offeringPaid true),
        .proposal (.offeringSacrificeId (some sacId)),
        .proposal (.offeringManaReduction (some sacMc)),
        .proposal (.cost newCost)]
      let g := g.logMsg s!"{g.playerName p} chooses {sacName} to sacrifice for offering (CR 702.48b)"
      return g.advanceProposalWindow .afterAdditionalCost
  | .chooseSpellCostObject spellId grantPriority isReveal =>
    let g := g.changes #[
      .pending .none,
      .proposal (.chosenCostObjects ids),
      .proposal (.chooseObjectCostDone true)]
    let g :=
      if isReveal then
        g.record (GameEvent.revealed g.turnNumber p ids
          (cause := some (.costPayment .reveal p (some spellId))))
      else g
    let g := g.record (GameEvent.announced g.turnNumber spellId
      (costs := ids.map AdditionalCostChoice.chosenObject))
    let names := String.intercalate ", " (ids.toList.map fun cid => (g.findObject? cid).map g.name |>.getD "object")
    let g :=
      if isReveal then
        g.logMsg s!"{g.playerName p} reveals {names} from their hand as an additional cost"
      else
        g.logMsg s!"{g.playerName p} chooses {names} as an additional cost"
    g.finishProposedSpellCosts .sneak grantPriority
  | .choosePreUnattach _ =>
    let some eqId := ids[0]?
      | throw "Must choose an attached Equipment to unattach (CR 601.2b)"
    let g := g.changes #[
      .pending .none,
      .proposal (.announcedUnattachId (some eqId))]
    let eqName := ((g.findObject? eqId).map g.name).getD "an Equipment"
    let g := g.logMsg s!"{g.playerName p} chooses {eqName} to unattach (CR 601.2b)"
    return g.advanceProposalWindow .afterAdditionalCost
  | _ => return g.finishResolutionChoice

@[noinline] def answerChooseObjectsGeneralPick (g : Game) (p : PlayerId)
    (spec : ObjectChoiceSpec) (effMin maxCount : Nat) (distinctNames : Bool)
    (maxTotalManaValue? : Option Nat) (maxTotalPower? : Option Int) (ids : Array ObjectId) : Except String Game := do
  validateGeneralObjectPick g p spec effMin maxCount distinctNames maxTotalManaValue? maxTotalPower? ids
  match spec.action with
  | .openingBeginExileHand remainingIds =>
    let wasAwaiting := g.awaitingOpeningBegin
    match ids[0]? with
    | some cid =>
      let cName := (g.findObject? cid).map g.name |>.getD "a card"
      let (g, _) := g.move cid .exile none (verb := some .exile) (actor := some p)
        (cause := some (.gameRule .staticAbility))
      let g := g.logMsg s!"{g.playerName p} exiles {cName} from their hand"
      if let .chooseReplacement .. := g.pending then
        let g := g.chainWork (.finishPostStep (.continueOpeningBegin remainingIds))
        return if wasAwaiting then g else g.finishResolutionChoice
      else
        let g := g.continueOpeningBegin remainingIds
        return if wasAwaiting then g else g.finishResolutionChoice
    | none =>
      let g := g.continueOpeningBegin remainingIds
      return if wasAwaiting then g else g.finishResolutionChoice
  | .resumeInterp =>
    return (g.deliverObjectsChoice ids).finishResolutionChoice
  | .finishSearch dest after kind noneEligible shufflesLibrary libraryOwner? exileRest searchZones exileForCtrl? searcher? =>
    if ids.any (fun id => (g.findObject? id).any (g.isControlledOutsideForbidden p spec)) then
      throw s!"{g.playerName p} cannot choose cards from outside the game while controlled by another player (CR 724.5b)"
    return (g.finishLibrarySearch p ids dest after kind (noneEligible := noneEligible)
      (shufflesLibrary := shufflesLibrary) (libraryOwner? := libraryOwner?) (exileRest := exileRest)
      (searchZones := searchZones) (exileForController? := exileForCtrl?)
      (searcher? := searcher?)).finishResolutionChoice
  | .finishSearchOppHand searcher libOwner allFound shufflesLibrary after cause =>
    return (g.finishLibrarySearchOppHand p searcher libOwner ids allFound shufflesLibrary after cause).finishResolutionChoice
  | .finishSearchOppDest searcher libOwner allFound chosenDest chosenMods restDest restMods shufflesLibrary after cause =>
    return (g.finishLibrarySearchOppDest p searcher libOwner ids allFound chosenDest chosenMods restDest restMods shufflesLibrary after cause).finishResolutionChoice
  | .finishSearchDual secondPred dest after kind shufflesLibrary libOwner? exileRest searchZones exileForCtrl? searcher? firstFound? =>
    if ids.any (fun id => (g.findObject? id).any (g.isControlledOutsideForbidden p spec)) then
      throw s!"{g.playerName p} cannot choose cards from outside the game while controlled by another player (CR 724.5b)"
    match firstFound? with
    | some firstIds =>
      let combined := firstIds ++ ids
      return (g.finishLibrarySearch p combined dest after kind (noneEligible := combined.isEmpty)
        (shufflesLibrary := shufflesLibrary) (libraryOwner? := libOwner?) (exileRest := exileRest)
        (searchZones := searchZones) (exileForController? := exileForCtrl?)
        (searcher? := searcher?)).finishResolutionChoice
    | none =>
      let searcher := searcher?.getD p
      let libOwner := libOwner?.getD searcher
      let env : EvalEnv := { controller := searcher }
      let cands2 := (((g.findPlayer? libOwner).map (·.library)).getD #[]).filter fun oid =>
        !ids.contains oid && (g.findObject? oid).any fun o => EvalExpr.evalObjectPred g env (.live o) secondPred
      if cands2.isEmpty then
        return (g.finishLibrarySearch p ids dest after kind (noneEligible := ids.isEmpty)
          (shufflesLibrary := shufflesLibrary) (libraryOwner? := libOwner?) (exileRest := exileRest)
          (searchZones := searchZones) (exileForController? := exileForCtrl?)
          (searcher? := searcher?)).finishResolutionChoice
      else
        return g.change (.pending (.resolutionChoice p (.chooseObjects {
          candidates := cands2
          prompt := "choose up to one matching second card, or decline"
          policy := .range 0 1 true
          defaultPick := .agentFirst 1
          action := .finishSearchDual secondPred dest after kind shufflesLibrary libOwner?
            exileRest searchZones exileForCtrl? searcher? (firstFound? := some ids)
        })))
  | .chooseSubsetTotalPower maxPower rem chosen cause =>
    return (g.stepChooseSubsetTotalPower maxPower rem (chosen.push (p, ids)) cause).finishResolutionChoice
  | .chooseParty allPlayers rem chosen cause =>
    return (g.stepChooseParty allPlayers rem (chosen.push (p, ids)) cause).finishResolutionChoice
  | .chooseUpToKeepThenSacrificeRest filter keepCount rem chosen cause destroyInstead destroyFilter? =>
    return (g.stepChooseUpToKeepThenSacrificeRest filter keepCount rem (chosen.push (p, ids)) cause destroyInstead destroyFilter?).finishResolutionChoice
  | .eachDiscardOrSacrifice cardPred permPred rem chosen cause =>
    let chosen' := match ids[0]? with | some oid => chosen.push (p, oid) | none => chosen
    let (g1, out?) := g.stepEachDiscardOrSacrifice cardPred permPred rem chosen' cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .eachDiscardThenDrawIfNot ctrl pred allTargets rem chosen cause =>
    let chosen' := match ids[0]? with | some oid => chosen.push (p, oid) | none => chosen
    let (g1, out?) := g.stepEachDiscardThenDrawIfNot ctrl pred allTargets rem chosen' cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .eachPlayerChooseExile ctrl filter maxPerPlayer rem chosen cause destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen =>
    return (g.stepEachPlayerChooseExile ctrl filter maxPerPlayer rem (chosen ++ ids) cause destroyInstead ownControlOnly exactCount untilSourceLeaves sourceId? phaseOutUnchosen).finishResolutionChoice
  | .eachPlayerMayPutCounters ctrl kind amount goadChosen cantAtk rem chosen cause =>
    let chosen' := match ids[0]? with | some cid => chosen.push (p, cid) | none => chosen
    return (g.stepEachPlayerMayPutCounters ctrl kind amount goadChosen cantAtk rem chosen' cause).finishResolutionChoice
  | .attachFoundEquipmentToHost eqId libOwner shufflesLibrary after cause =>
    let g :=
      match ids[0]?.bind g.findObject?, g.findObject? eqId with
      | some host, some eq =>
        if host.isOnBattlefield && eq.isOnBattlefield && g.canAttachEquipmentTo eq host then
          (g.attachSourceToWithExpiry eq host (cause := some cause)).logMsg
            s!"{g.name eq} is attached to {g.name host}"
        else g
      | _, _ => g
    let g := if shufflesLibrary then g.shuffleSearch libOwner after else g
    return g.finishResolutionChoice
  | .eachMayPutPermanentFromHand rem cause =>
    let g :=
      match ids[0]? with
      | some cid =>
        let g1 := g.enterBattlefieldBatch p #[cid] (entryLog := .enters) (cause := some cause)
        if g1.pending != Pending.none then
          g1.chainWork (.continueEachMayPutPermanentFromHand rem cause)
        else
          g1.stepEachMayPutPermanentFromHand rem cause
      | none => g.stepEachMayPutPermanentFromHand rem cause
    return g.finishResolutionChoice
  | .secretCouncilVotePermanent ctrl cands ctrKind tapAfter rem votes cause _ =>
    let votes' := match ids[0]? with | some oid => votes.push (p, oid) | none => votes
    return (g.stepSecretCouncilVotePermanent ctrl cands ctrKind tapAfter rem votes' cause).finishResolutionChoice
  | .eachOpponentExilesGreatestPower ctrl srcId? dealDmg rem chosen cause =>
    let chosen' := match ids[0]? with | some cid => chosen.push (p, cid) | none => chosen
    return (g.stepEachOpponentExilesGreatestPower ctrl srcId? dealDmg rem chosen' cause).finishResolutionChoice
  | .eachPlayerReturnsFromGraveyard maxCount rem chosen cause =>
    let chosen' := if ids.isEmpty then chosen else chosen.push (p, ids)
    return (g.stepEachPlayerReturnsFromGraveyard maxCount rem chosen' cause).finishResolutionChoice
  | .eachOpponentChoosesPermanent ctrl pred rem chosen cause =>
    let chosen' := match ids[0]? with | some cid => chosen.push cid | none => chosen
    let (g1, out?) := g.stepEachOpponentChoosesPermanent ctrl pred rem chosen' cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .seventhDoctorChooseCard ctrl defP cause =>
    match ids[0]? with
    | none =>
      let (g1, _) := g.createToken ctrl clueToken (cause := some cause)
      let g1 := (g1.record (GameEvent.investigated g1.turnNumber ctrl (cause := cause)))
        |>.logMsg s!"{g1.playerName ctrl} investigates"
      let g2 := (g1.deliverStepOutcomeToInterp? { createdCount := 1, succeeded := true }).getD g1
      return g2.finishResolutionChoice
    | some cardId =>
      let g := g.logMsg s!"{g.playerName ctrl} secretly separates a card from their hand face down"
      if !g.stillInGame defP then
        let (g1, _) := g.createToken ctrl clueToken (cause := some cause)
        let g1 := (g1.record (GameEvent.investigated g1.turnNumber ctrl (cause := cause)))
          |>.logMsg s!"{g1.playerName ctrl} investigates"
        let g2 := (g1.deliverStepOutcomeToInterp? { createdCount := 1, succeeded := true }).getD g1
        return g2.finishResolutionChoice
      else
        let artCount := (g.battlefield.filter fun o => g.controlledBy o ctrl && g.isArtifact o).size
        return g.beginResolutionChoice defP
          (.chooseOption (.seventhDoctorGuess ctrl cardId cause))
          s!"{g.playerName defP} guesses whether the chosen card's mana value is greater than {artCount} (0 greater, 1 not greater)"
  | .chooseLeftCreatureToCopy grantMenace rem chosen cause =>
    let chosen' := match ids[0]? with | some cid => chosen.push (p, cid) | none => chosen
    let (g1, out?) := g.stepChooseLeftCreatureToCopy grantMenace rem chosen' cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .metaCrisisChooseFirst rem chosen cause =>
    match ids[0]? with
    | none =>
      let (g1, out?) := g.stepMetaCrisisChooseFirst rem chosen cause
      let g2 := match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      return g2.finishResolutionChoice
    | some firstId =>
      let (g1, out?) := g.stepMetaCrisisChooseSecond p firstId rem chosen cause
      let g2 := match out? with
        | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
        | none => g1
      return g2.finishResolutionChoice
  | .metaCrisisChooseSecond firstId rem chosen cause =>
    let chosen' := chosen.push (p, firstId, ids[0]?)
    let (g1, out?) := g.stepMetaCrisisChooseFirst rem chosen' cause
    let g2 := match out? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .copyForEachChosenTarget ctrl spellId costPerTarget cause =>
    if ids.isEmpty then
      return g.finishResolutionChoice
    let mut g := g
    let totalMana := repeatManaCost costPerTarget.mana ids.size
    if totalMana.includesManaPayment then
      if !g.canPayCostNow ctrl totalMana (allowLifeSub := true) then
        throw s!"{g.playerName ctrl} cannot pay {totalMana} for {ids.size} copy/copies; add mana first"
      g ← g.payCost ctrl totalMana (forObject := some spellId) (allowLifeSub := true)
      g := g.logMsg s!"{g.playerName ctrl} pays {totalMana}"
    let spell? : Option GameObject :=
      (g.findObject? spellId).orElse fun _ =>
        (g.lastKnownBefore? spellId).map Game.damageSourceObjectFromLki
    if let some spell := spell? then
      let origEntry? := g.lastKnownStackEntryOf? spell.id ctrl
      let origTargets := (origEntry?.map (·.targets)).getD #[]
      let origDiv := (origEntry?.map (·.dividedDamage)).getD #[]
      for cid in ids do
        if let some cand := (g.findObject? cid).filter (·.isOnBattlefield) then
          let (g', copyId?) := g.copyStackSpellWithId spell ctrl (cause := some cause)
          g :=
            match copyId? with
            | some copyId =>
              let copyTgts :=
                if origTargets.isEmpty then #[.permanent cand.id]
                else Array.replicate origTargets.size (.permanent cand.id)
              (g'.setStackEntryTargets copyId copyTgts origDiv).logMsg
                s!"Copy of {g'.name spell} targets {g'.name cand}"
            | none => g'
    return g.finishResolutionChoice
  | .chooseCraftCard eqId hostId cause =>
    let g :=
      match ids[0]?.bind g.findObject? with
      | some chosen =>
        if (g.findObject? eqId).any (fun (eq : GameObject) => eq.isOnBattlefield && eq.attachedTo == some hostId) then
          let g := g.createEffect
            (.layered (.objects #[hostId]) (.copy chosen.printed) (.whileAttached eqId hostId))
            (cause := some cause)
          g.logMsg s!"{g.playerName p} chooses {g.name chosen} for {g.effectSourceName (some eqId)}"
        else g
      | none => g
    return g.finishResolutionChoice
  | .chooseNextExplorer pool cause =>
    let g :=
      match ids[0]? with
      | some chosenId =>
        let restPool := pool.filter (· != chosenId)
        let reps :=
          match (g.findObject? chosenId).filter GameObject.isOnBattlefield with
          | some o => g.exploreDoubleCount o
          | none =>
            match g.lastKnownBefore? chosenId with
            | some eo => g.exploreDoubleCount (lkiEventObjectAsGameObject eo)
            | none => 1
        g.pushTopInterpCont (.afterExploreLoop (some (chosenId, reps)) restPool cause) p
      | none =>
        if pool.isEmpty then g else g.pushTopInterpCont (.afterExploreLoop none pool cause) p
    return g.finishResolutionChoice
  | .chooseRingBearer rem =>
    let pick := ids[0]?.orElse (fun _ => spec.candidates[0]?)
    let g := (g.temptWithTheRing p pick).finishResolutionChoice
    return g.stepTemptWithRingPlayers rem
  | .eachOpponentChooseDistinctToBattlefield ctrl zones filter rem chosen cause =>
    return (g.stepEachOpponentChooseDistinctToBattlefield ctrl zones filter rem (chosen ++ ids) cause).finishResolutionChoice
  | .chooseLinkedExileObject srcId =>
    let g := g.changeObject srcId (.linkedObjects ids)
    let nm := (ids[0]?.bind g.findObject?).map g.name |>.getD "no card"
    return (g.logMsg s!"{g.playerName p} chooses {nm} for {g.effectSourceName (some srcId)}").finishResolutionChoice
  | .waterbendResolutionTap payer wbMc maxTaps _ _ cause =>
    if ids.size > maxTaps then
      throw s!"Choose at most {maxTaps} untapped artifact(s)/creature(s) for waterbend"
    for id in ids do
      let some o := g.findObject? id | throw "no such object"
      if !(o.isOnBattlefield && g.controlledBy o payer && !o.status.tapped &&
          (g.isArtifact o || g.isCreature o)) then
        throw s!"{g.name o} can't be tapped for waterbend (CR 701.67a)"
    let remMc := wbMc.reduceGeneric ids.size
    if remMc.includesManaPayment &&
        !(g.findPlayer? payer).any (fun pl => pl.manaPool.canPay remMc (g.withSpendAsAnyColor payer {})) then
      throw s!"{g.playerName payer} cannot pay remaining {remMc}; add mana first"
    let mut g := g
    if !ids.isEmpty then
      g := g.withBatch (some cause) fun g0 =>
        ids.foldl (fun acc id =>
          match acc.findObject? id with
          | some o => acc.becomeTapped o (cause := some cause)
          | none => acc) g0
    if remMc.includesManaPayment then
      let forObj := g.resolvingSpell <|> g.resolvingAbility
      g ← g.payCost payer remMc (forObject := forObj)
    g := g.record (GameEvent.bent g.turnNumber payer .waterbend cause)
    g := g.logMsg s!"{g.playerName payer} waterbends {wbMc}"
    return (g.deliverBoolChoice true 1).finishResolutionChoice
  | .toHand | .creaturesToBattlefield | .landsTappedGainLife _
  | .keepDestroyRest | .amassArmy .. | .putCounters .. =>
    let cause := g.stashedCause.orElse (fun _ => spec.candidates[0]?.bind g.lastMoveCauseOf?)
    let g := if g.stashedCause.isSome then g.change (.stashedCause none) else g
    return (g.finishChooseCards p ids spec.action (cause := cause)).finishResolutionChoice
  | .sacrificeOne logSuffix =>
    match ids[0]? with
    | none => return g.finishResolutionChoice
    | some id =>
      let some o := g.findObject? id | throw "no such object"
      if !o.isOnBattlefield || !g.controlledBy o p then
        throw s!"Can't sacrifice {g.name o}"
      return (g.sacrificeToGraveyard o s!"{g.playerName p} sacrifices {g.name o}{logSuffix}").finishResolutionChoice
  | .extrapolatePick _revealer =>
    match ids[0]? with
    | none => return g.finishResolutionChoice
    | some id =>
      let some o := g.findObject? id | throw "no such object"
      let destOwner := o.owner
      let name := g.name o
      let (g, _) := g.move id (.hand destOwner) none
      let g :=
        if g.sbaPaused then
          g.chainWork (.finishPostStep (.logPutsIntoHand destOwner id name))
        else if (g.followMovedToZone? id (· == Zone.hand destOwner)).isSome then
          g.logMsg s!"{g.playerName destOwner} puts {name} into their hand"
        else g
      return g.finishResolutionChoice
  | .riddlesSplit looked =>
    let faceDown := looked.filter (!ids.contains ·)
    return (g.continueRiddlesSplit p ids faceDown).finishResolutionChoice
  | .attachEquipment hostId _ anyNumber =>
    answerChooseObjectsAttachEquipment g p hostId anyNumber ids
  | .putFromHand tapped isArtifact =>
    answerChooseObjectsPutFromHand g p tapped isArtifact ids
  | .chooseAdditionalSacrifice _ | .chooseCasualtySacrifice _ _ | .chooseBargainSacrifice _ | .chooseConspireTap _
  | .chooseSpellBlight _ _ | .chooseEscalateTap _ | .chooseEscalateDiscard _
  | .chooseEmergeSacrifice _ _ | .chooseOfferingSacrifice .. | .chooseSpellCostObject .. | .choosePreUnattach _ =>
    answerChooseObjectsProposalPick g p spec.action ids
  | .chooseBlightTarget _ amount cause tail blighted =>
    let some cid := ids[0]? | throw s!"Choose a creature you control to blight {amount}"
    let some perm := g.findObject? cid | throw "That creature is no longer on the battlefield"
    if !(perm.isOnBattlefield && g.isCreature perm && g.controlledBy perm p &&
        !g.cantPutCountersOn perm .minusOneMinusOne amount) then
      throw s!"{g.name perm} cannot receive -1/-1 counters (CR 701.68b / 122.4)"
    let blighted' := blighted.push cid
    let g := g.putCountersDeferredLog cid .minusOneMinusOne amount (some p)
      (.playerPutsOn p) (cause := some cause)
    let (g, ov?, cs) :=
      if g.pending != .none || g.sbaPaused then
        (g, none, #[.afterBlightLoop tail amount cause blighted'])
      else g.stepBlightPlayers tail amount cause blighted'
    let g := cs.foldl (fun acc c => acc.pushTopInterpCont c p) g
    let g := match ov? with
      | some ov => (g.deliverStepOutcomeToInterp? ov).getD g
      | none => g
    return g.finishResolutionChoice
  | .chooseBolsterTarget _ amount cause tail chosen =>
    let some cid := ids[0]? | throw s!"Choose a creature you control with the least toughness to bolster {amount}"
    let tied := g.leastToughnessCreatures p
    if !tied.any (·.id == cid) then
      throw "Choose a creature you control with the least toughness (CR 701.39a)"
    let (g1, ov?) := g.stepBolsterChoose tail amount cause (chosen.push (p, cid))
    let g2 := match ov? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .chooseOnePerPlayerUnshared chooser filter tail chosen cause =>
    let some cid := ids[0]? | throw "Choose a creature that player controls"
    let targetP := spec.subjectPlayer?.getD p
    return (g.stepChooseOnePerPlayerUnshared chooser filter tail (chosen.push (targetP, cid)) cause).finishResolutionChoice
  | .chooseOnePerSubtype chooser pool tail chosen =>
    let some cid := ids[0]? | throw "Choose a land of that basic land type"
    let (g1, ov?) := g.stepChooseOnePerSubtype chooser pool tail (chosen.push cid)
    let g2 := match ov? with
      | some ov => (g1.deliverStepOutcomeToInterp? ov).getD g1
      | none => g1
    return g2.finishResolutionChoice
  | .exileOnePerControlledColor ctrl tail revealed exiled castPerm rest cause =>
    let exiled' := match ids[0]? with | some cid => exiled.push cid | none => exiled
    return (g.stepExileOnePerControlledColor ctrl tail revealed exiled' castPerm rest cause).finishResolutionChoice
  | .takeOnePerCardType ctrl tail revealed taken dest rest cause =>
    let taken' := match ids[0]? with | some cid => taken.push cid | none => taken
    return (g.stepTakeOnePerCardType ctrl tail revealed taken' dest rest cause).finishResolutionChoice
  | .takeOnePerExactColorPair ctrl tail revealed taken dest rest cause =>
    let some cid := ids[0]? | throw "Choose a card of that exact color pair"
    return (g.stepTakeOnePerExactColorPair ctrl tail revealed (taken.push cid) dest rest cause).finishResolutionChoice
  | .eachExilesCardOrPermanent tail cardPred permPred chosenIds cause =>
    let some cid := ids[0]? | throw "Choose a card from your hand or a permanent you control to exile"
    return (g.stepEachExilesCardOrPermanent tail cardPred permPred (chosenIds.push cid) cause).finishResolutionChoice
  | .moveAuraToAnotherSameController auraId cause =>
    let some hostId := ids[0]? | throw "Choose another permanent to attach the Aura to"
    let g1 :=
      match g.findObject? auraId, g.findObject? hostId with
      | some aura, some host =>
        if aura.isOnBattlefield && host.isOnBattlefield && g.auraObjCanEnchant host aura then
          g.attachSourceTo aura host (cause := some cause)
        else g
      | _, _ => g
    return g1.finishResolutionChoice
  | .finishSearchMulti remPreds foundSoFar dest after kind shufflesLibrary libOwner? exileRest searchZones exileForCtrl? searcher? =>
    if ids.any (fun id => (g.findObject? id).any (g.isControlledOutsideForbidden p spec)) then
      throw s!"{g.playerName p} cannot choose cards from outside the game while controlled by another player (CR 724.5b)"
    return (stepSearchMulti g (searcher?.getD p) remPreds (foundSoFar ++ ids) dest after kind
      shufflesLibrary libOwner? exileRest searchZones exileForCtrl?).finishResolutionChoice
  | .putCounterPerColor ctrl pred kind winIf? remCols chosenDistinct cause srcId? =>
    let some cid := ids[0]? | throw "Choose a permanent to put a counter on"
    let some perm := g.findObject? cid | throw "That permanent is no longer on the battlefield"
    let evBefore := g.events.size
    let g1 := g.addCounters perm kind 1 (byPlayer := some ctrl) (cause := some cause)
    let putCounter := (g1.events.extract evBefore g1.events.size).any fun e =>
      e.countersPutInEvent.any fun (eo, k, n, _) =>
        eo.id == some cid && k == kind && n > 0
    let distinct' :=
      if putCounter && !chosenDistinct.contains cid then chosenDistinct.push cid else chosenDistinct
    return (stepPutCounterPerColor g1 ctrl pred kind winIf? remCols distinct' cause srcId?).finishResolutionChoice
  | .avernaCascadeLand ownerP maxMv cause castCard? exiled =>
    match ids[0]? with
    | none =>
      let others := match castCard? with
        | some cid => exiled.filter (· != cid)
        | none => exiled
      return (g.finishAvernaCascadeLand ownerP maxMv cause castCard? others).finishResolutionChoice
    | some landId =>
      let some land := g.findObject? landId | throw "That land is no longer in exile"
      if land.zone != .exile || !g.isLand land then
        throw s!"{g.name land} is not an exiled land card"
      let landName := g.name land
      let others := (exiled.filter (· != landId)).filter (fun id => castCard? != some id)
      let (g1, _) := g.move landId .battlefield (some ownerP) (tapped := true) (cause := some cause)
      let g2 :=
        if g1.sbaPaused || (match g1.pending with | .chooseReplacement .. => true | _ => false) then
          g1.chainWork (.finishPostStep (.finishAvernaCascadeLand ownerP maxMv cause castCard? others))
        else
          let g1 :=
            match g1.followMovedToZone? landId (· == .battlefield) with
            | some entered => (g1.logMsg s!"{g1.playerName ownerP} puts {landName} onto the battlefield tapped").afterLandEnters entered
            | none => g1
          g1.finishAvernaCascadeLand ownerP maxMv cause castCard? others
      return g2.finishResolutionChoice
  | .pairFightNext ctrl fixedIsA curFixed remFixed remPool chosenPairs cause =>
    let some pickedId := ids[0]? | throw "Must choose a creature to fight (CR 701.14)"
    if !remPool.contains pickedId then
      throw "Chosen creature is not an available fight partner"
    let pair := if fixedIsA then (curFixed, pickedId) else (pickedId, curFixed)
    let restPool := remPool.filter (· != pickedId)
    return (advancePairFights g ctrl fixedIsA remFixed restPool (chosenPairs.push pair) cause).finishResolutionChoice
  | .cipherEncode spellId finishCause =>
    match ids[0]? with
    | none =>
      return (finishDeclinedCipherSpell g p spellId finishCause).finishResolutionChoice
    | some crId =>
      let some cr := g.findObject? crId | throw "That creature is no longer on the battlefield"
      if !cr.isOnBattlefield || !g.isCreature cr || !g.controlledBy cr p then
        throw s!"{g.name cr} is not a creature you control (CR 702.99a)"
      let some obj := g.findObject? spellId | return g.finishResolutionChoice
      if obj.zone != Zone.stack then return g.finishResolutionChoice
      let objName := g.name obj
      let crName := g.name cr
      let (g, _) := g.move obj.id Zone.exile none
        (verb := some .resolve) (actor := some p) (cause := some finishCause)
      let g :=
        match g.followMovedToZone? obj.id (· == Zone.exile) with
        | some exObj =>
          let g := g.change (.object exObj.id (.encodedOn (some crId)))
          let cipherTrig : TriggeredAbility := {
            word := .whenever
            pattern := .damageDealt (.sameAs .this) (.player .any) (combatOnly := true)
            grouping := .perOccurrence
            effect := {
              body := .stack (.mayCastOrPlay .grantor {
                duration := .untilEndOfTurn
                landsAllowed := false
                freeCast := true
                copyAndCast := true
                castNow := true
              })
            }
          }
          let g := g.createEffect
            (.layered (.objects #[crId])
              (.abilities { triggeredAbilities := #[cipherTrig], grantorId? := some exObj.id } .none)
              (.whileEncoded exObj.id crId))
            (cause := some finishCause)
          g.logMsg s!"{objName} is exiled encoded on {crName} (cipher)"
        | none => g
      return g.finishResolutionChoice
  | .enlistCreature attackerId remainingAttackers enlistedPairs declarer allIds defender each planeswalkers exertAttackers =>
    let nextPairs :=
      match ids[0]? with
      | some enlId => enlistedPairs.push (attackerId, enlId)
      | none => enlistedPairs
    let already := nextPairs.map Prod.snd
    let cands := g.legalEnlistCandidates declarer allIds already
    match remainingAttackers[0]? with
    | some nextAtk =>
      if !cands.isEmpty then
        let rest := remainingAttackers.extract 1 remainingAttackers.size
        let atkName := (g.findObject? nextAtk).map g.name |>.getD "attacking creature"
        return g.change (.pending (.resolutionChoice declarer (.chooseObjects {
          candidates := cands
          prompt := s!"may tap a creature to enlist with {atkName} (choose <id>), or decline"
          policy := .range 0 1 true
          defaultPick := .decline
          action := .enlistCreature nextAtk rest nextPairs declarer allIds defender each planeswalkers exertAttackers
          liveZone? := some .battlefield
          requireUntapped := true
        })))
      else
        (g.change (.pending .declareAttackers)).commitDeclaredAttackersWith trampolineDrain
          declarer allIds defender each planeswalkers exertAttackers nextPairs
    | none =>
      (g.change (.pending .declareAttackers)).commitDeclaredAttackersWith trampolineDrain
        declarer allIds defender each planeswalkers exertAttackers nextPairs
  | .discardChain .. | .discardFromRevealedHand .. | .createTokenCopy .. | .payPickThen .. =>
    return g.finishResolutionChoice

/-- Handle `ResolutionChoice.chooseObjects`. -/
def answerChooseObjects (g : Game) (p : PlayerId) (resolvingForObj : Option ObjectId)
    (spec : ObjectChoiceSpec) (answer : ChoiceAnswer) : Except String Game :=
  -- 1. Discard chain (single-card step-by-step via `.discard` / `.objects #[id]`, batch via `.objects`, thirst decline).
  if let .discardChain remaining recruit drawAfter logSuffix := spec.action then
    answerChooseObjectsDiscardChain g p spec remaining recruit drawAfter logSuffix answer
  else
  -- 2. Normalize `.discard id` to `.objects #[id]` for all other object-choice actions.
  let answer : ChoiceAnswer :=
    match answer with
    | .discard id => .objects #[id]
    | other => other
  -- 3–5. Specialized object-choice actions.
  match spec.action with
  | .payPickThen .. | .createTokenCopy .. | .discardFromRevealedHand .. =>
    answerChooseObjectsSpecial g p resolvingForObj spec answer
  | _ =>
    -- 6. General range-validated `chooseObjects`.
    let live := g.liveObjectCandidates p spec
    let (minCount, maxCount, canDecline, distinctNames, maxTotalMv?, maxTotalPw?) :
        Nat × Nat × Bool × Bool × Option Nat × Option Int :=
      match spec.policy with
      | .range lo hi cd dn mv? => (lo, hi, cd, dn, mv?, none)
      | .discardOrType n _ => (n, n, false, false, none, none)
      | .costPick pick _ cd =>
        let minC := match pick.atLeastMin? with | some n => n | none => if pick.isVariableCount then 1 else pick.count
        (minC, if pick.isVariableCount then live.size else pick.count, cd, pick.requiresDistinctNames, none, none)
      | .maxTotalPower maxPw => (0, live.size, true, false, none, some maxPw)
      | .party => (0, Nat.min 4 live.size, true, false, none, none)
    let effMin := Nat.min minCount live.size
    match answer with
    | .decline => answerChooseObjectsGeneralDecline g p spec canDecline effMin
    | .objects ids => answerChooseObjectsGeneralPick g p spec effMin maxCount distinctNames maxTotalMv? maxTotalPw? ids
    | _ => .error s!"Choose objects ({spec.prompt})"

/-- CR 702.86a / CR 608.2d: Declining a mandatory `.resumeInterp` range-choice prompt
(`canDecline = false` and effective minimum `min lo live.size > 0`) is rejected with an error. -/
theorem answerChooseObjects_resumeInterp_mandatory_decline_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (lo hi : Nat)
    (hact : spec.action = .resumeInterp)
    (hpol : spec.policy = .range lo hi false)
    (hmin : 0 < Nat.min lo (g.liveObjectCandidates p spec).size) :
    answerChooseObjects g p resolvingForObj spec .decline =
      .error s!"Choose at least {Nat.min lo (g.liveObjectCandidates p spec).size} ({spec.prompt})" := by
  unfold answerChooseObjects answerChooseObjectsGeneralDecline
  simp [hact, hpol, hmin, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]

/-- CR 702.86a / CR 608.2d: Declining a mandatory `.sacrificeOne` prompt (`canDecline = false`
and effective minimum `min lo live.size > 0`) is rejected with `"Not time to decline"`. -/
theorem answerChooseObjects_sacrificeOne_mandatory_decline_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (lo hi : Nat) (sfx : String)
    (hact : spec.action = .sacrificeOne sfx)
    (hpol : spec.policy = .range lo hi false)
    (hmin : 0 < Nat.min lo (g.liveObjectCandidates p spec).size) :
    answerChooseObjects g p resolvingForObj spec .decline = .error "Not time to decline" := by
  unfold answerChooseObjects answerChooseObjectsGeneralDecline
  simp [hact, hpol, hmin, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting duplicate object IDs for a `.resumeInterp`
prompt is rejected with `"Choose each card only once"`. -/
theorem answerChooseObjects_resumeInterp_dup_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (ids : Array ObjectId)
    (hact : spec.action = .resumeInterp)
    (hdup : ids.toList.eraseDups.length ≠ ids.size) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .error "Choose each card only once" := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  simp [hact, hdup, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting more than `hi` unique object IDs for a
`.resumeInterp` range-choice prompt is rejected with an error. -/
theorem answerChooseObjects_resumeInterp_range_tooMany_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (lo hi : Nat) (ids : Array ObjectId)
    (hact : spec.action = .resumeInterp)
    (hpol : spec.policy = .range lo hi false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hgt : hi < ids.size) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .error s!"Choose at most {hi} card(s)" := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  simp [hact, hpol, hnodup, hgt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting fewer than `effMin` unique object IDs for a
`.resumeInterp` range-choice prompt is rejected with an error. -/
theorem answerChooseObjects_resumeInterp_range_tooFew_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (lo hi : Nat) (ids : Array ObjectId)
    (hact : spec.action = .resumeInterp)
    (hpol : spec.policy = .range lo hi false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hle : ids.size ≤ hi)
    (hlt : ids.size < Nat.min lo (g.liveObjectCandidates p spec).size) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .error s!"Choose at least {Nat.min lo (g.liveObjectCandidates p spec).size} ({spec.prompt})" := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  have hng : ¬ hi < ids.size := Nat.not_lt.mpr hle
  simp [hact, hpol, hnodup, hng, hlt, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

private theorem forIn_ok_of_step {α : Type} (xs : Array α)
    (f : α → PUnit → Except String (ForInStep PUnit))
    (hstep : ∀ x ∈ xs, f x PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) :
    forIn xs PUnit.unit f = Except.ok PUnit.unit := by
  rw [← Array.forIn_toList]
  suffices ∀ (ls : List α), (∀ x ∈ ls, f x PUnit.unit = Except.ok (ForInStep.yield PUnit.unit)) →
      forIn ls PUnit.unit f = Except.ok PUnit.unit from
    this xs.toList (fun x hx => hstep x (Array.mem_toList_iff.mp hx))
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons x rest ih =>
    intro hall
    rw [List.forIn_cons, hall x List.mem_cons_self]
    exact ih (fun y hy => hall y (List.mem_cons_of_mem x hy))

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting a valid non-duplicate array of candidate
battlefield permanent IDs within `[effMin, hi]` for Annihilator's `.resumeInterp` prompt delivers
those exact IDs to the interpreter continuation and finishes the resolution choice. -/
theorem answerChooseObjects_resumeInterp_battlefield_pick_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (lo hi : Nat) (ids : Array ObjectId)
    (hact : spec.action = .resumeInterp)
    (hpol : spec.policy = .range lo hi false)
    (hlz : spec.liveZone? = some .battlefield)
    (huntap : spec.requireUntapped = false)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hle : ids.size ≤ hi)
    (hge : Nat.min lo (g.liveObjectCandidates p spec).size ≤ ids.size)
    (hcands : ids.all (spec.candidates.contains ·) = true)
    (hlive : ∀ id ∈ ids, ∃ o, g.findObject? id = some o ∧ o.isOnBattlefield = true) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .ok ((g.deliverObjectsChoice ids).finishResolutionChoice) := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  have hng : ¬ hi < ids.size := Nat.not_lt.mpr hle
  have hnl : ¬ ids.size < Nat.min lo (g.liveObjectCandidates p spec).size := Nat.not_lt.mpr hge
  simp only [hact, hpol, hlz, hdp, hdmv, hmct, hslt, hnodup, hng, hnl, hcands,
    bne_self_eq_false, Bool.false_eq_true, Bool.not_true, Bool.false_and, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [forIn_ok_of_step ids _ (fun id hid => by
    rcases hlive id hid with ⟨o, hfind, hbf⟩
    simp [hfind, hbf, huntap])]

/-- CR 702.86a / CR 608.2d / CR 701.21a: Submitting a valid battlefield creature `id` controlled by
`p` for `beginSacrificeCreature`'s `.sacrificeOne ""` prompt sacrifices `o` to its owner's graveyard
and finishes the resolution choice. -/
theorem answerChooseObjects_sacrificeOne_battlefield_pick_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec) (id : ObjectId) (o : GameObject)
    (hact : spec.action = .sacrificeOne "")
    (hpol : spec.policy = .range 1 1 false)
    (hlz : spec.liveZone? = some .battlefield)
    (huntap : spec.requireUntapped = false)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hcand : spec.candidates.contains id = true)
    (hfind : g.findObject? id = some o)
    (hbf : o.isOnBattlefield = true)
    (hctrl : g.controlledBy o p = true) :
    answerChooseObjects g p resolvingForObj spec (.objects #[id]) =
      .ok ((g.sacrificeToGraveyard o s!"{g.playerName p} sacrifices {g.name o}").finishResolutionChoice) := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  have hnl : ¬ 1 < Nat.min 1 (g.liveObjectCandidates p spec).size :=
    Nat.not_lt.mpr (Nat.min_le_left 1 _)
  have hnd : (#[id] : Array ObjectId).toList.eraseDups.length = (#[id] : Array ObjectId).size := by
    simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  have hall : (#[id] : Array ObjectId).all (spec.candidates.contains ·) 0 1 = true := by
    change (#[id] : Array ObjectId).all (spec.candidates.contains ·) = true
    rw [← Array.all_toList]
    simp [hcand]
  have hget : (#[id] : Array ObjectId)[0]? = some id := rfl
  simp only [hact, hpol, hlz, hdp, hdmv, hmct, hslt, hnd, Array.size_singleton,
    Nat.lt_irrefl, hnl, hall, bne_self_eq_false, Bool.false_eq_true, Bool.not_true,
    Bool.false_and, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [forIn_ok_of_step #[id] _ (fun x hx => by
    have hxeq : x = id := by simpa using hx
    subst hxeq
    simp [hfind, hbf, huntap])]
  simp only [hget, hfind, hbf, hctrl, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hemp : (toString "" : String) = "" := rfl
  rw [hemp, String.append_empty]

private theorem logMsg_topInterp?_bo (g : Game) (msg : String) :
    (g.logMsg msg).topInterp? = g.topInterp? := by
  unfold Game.logMsg Game.change applyEngineEvent GameEvent.change
    applyChange applyEngineChange Game.pushEvent Game.topInterp?
  dsimp only
  split <;> rfl

/-- CR 118.12 / CR 608.2d / CR 702.123a: Declining a `.chooseBool` prompt with `kind = .interp`
and `guard.declineLog? = none` while the top interpreter frame has `.afterOptionalCost` on top of
its continuation stack logs `"{player} declines"`, delivers `(false, 0)` to the interpreter, and
finishes the resolution choice. -/
theorem answerChooseBool_interp_afterOptionalCost_decline (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String) (cost? : Option CostSpec)
    (maxTimes : Nat) (sourceId : Option ObjectId) (guard : BoolChoiceGuard)
    (st : InterpState) (who : PlayerExpr) (c : CostSpec) (onYes onNo : Instruction)
    (startIdx maxExtra : Nat) (accepted? : Option Bool) (paidTimes : Nat)
    (hdeclLog : guard.declineLog? = none)
    (htop : g.topInterp? = some st)
    (hback : st.stack.back? = some (.afterOptionalCost who c onYes onNo startIdx maxExtra accepted? paidTimes)) :
    answerChooseBool g p resolvingForObj prompt cost? maxTimes .interp sourceId guard .decline =
      .ok (((g.logMsg s!"{g.playerName p} declines").deliverBoolChoice false 0).finishResolutionChoice) := by
  unfold answerChooseBool answerChooseBoolDecline
  simp only [hdeclLog, Option.isNone_none, Bool.false_eq_true, ↓reduceIte,
    logMsg_topInterp?_bo, htop, Option.any_some, hback]
  rfl

/-- CR 118.12 / CR 608.2d / CR 614.17b / CR 702.123a: Accepting a `.chooseBool` prompt for a
self-counter-placement cost `CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)`
(`maxTimes = 1`) when `canPayResolutionNonManaCost` is `false` (e.g. source left battlefield,
phased out, or blocked by `cantHaveCountersPutOn`) is rejected with an error. -/
theorem answerChooseBool_interp_putCountersSelf_unpayable_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String) (n : Nat) (ck : CounterKind)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard)
    (hcant : g.canPayResolutionNonManaCost p
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) sourceId guard 1 = false) :
    let cost := CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)
    answerChooseBool g p resolvingForObj prompt (some cost) 1 .interp sourceId guard .accept =
      .error s!"{g.playerName p} cannot pay {cost.toNotation}" := by
  have hsplit : splitResolutionNonManaCost
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) =
      some (#[.putCounters (.const (Int.ofNat n)) ck .self], #[]) := by
    unfold splitResolutionNonManaCost CostSpec.ofItem
    dsimp only [Id.run]
    rw [← Array.forIn_toList]
    rfl
  have hmana : (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)).mana.includesManaPayment = false := by
    unfold CostSpec.mana CostSpec.manaCost CostSpec.ofItem
    rw [← Array.foldl_toList]
    rfl
  have h10 : (1 == 0) = false := rfl
  unfold answerChooseBool payAnswerChooseBoolCost
  dsimp only [CostSpec.ofItem] at hsplit hmana hcant ⊢
  simp only [hsplit, hmana, hcant,
    h10, Nat.lt_irrefl, Bool.false_and, Bool.false_eq_true, Bool.not_false,
    ↓reduceIte, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- CR 118.12 / CR 122.6 / CR 702.123a: Accepting a `.chooseBool` prompt for a zero-count
self-counter-placement cost (`n = 0`, e.g. `Fabricate 0`) with `sourceId` pointing to a phased-in
battlefield object and `guard.optionalOnceSource? = none` puts zero counters (no counter event
emitted) and delivers `(true, 1)` to the interpreter. -/
theorem answerChooseBool_interp_putCountersSelf_accept_zero (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String) (ck : CounterKind)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (honce : guard.optionalOnceSource? = none)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hbf : o.isOnBattlefield = true)
    (hcan : g.canPayResolutionNonManaCost p
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat 0)) ck .self)) sourceId guard 1 = true) :
    let cost := CostSpec.ofItem (.putCounters (.const (Int.ofNat 0)) ck .self)
    answerChooseBool g p resolvingForObj prompt (some cost) 1 .interp sourceId guard .accept =
      .ok ((g.deliverBoolChoice true 1).finishResolutionChoice) := by
  have hsplit : splitResolutionNonManaCost
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat 0)) ck .self)) =
      some (#[.putCounters (.const (Int.ofNat 0)) ck .self], #[]) := by
    unfold splitResolutionNonManaCost CostSpec.ofItem
    dsimp only [Id.run]
    rw [← Array.forIn_toList]
    rfl
  have hmana : (CostSpec.ofItem (.putCounters (.const (Int.ofNat 0)) ck .self)).mana.includesManaPayment = false := by
    unfold CostSpec.mana CostSpec.manaCost CostSpec.ofItem
    rw [← Array.foldl_toList]
    rfl
  have heval0 : EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) (.const (Int.ofNat 0)) = 0 := by
    unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.evalValueFuel.eq_def]
    rfl
  have h10 : (1 == 0) = false := rfl
  unfold answerChooseBool payAnswerChooseBoolCost finishAnswerChooseBoolAccept
  dsimp only [CostSpec.ofItem] at hsplit hmana hcan ⊢
  simp only [hsplit, hmana, hcan, honce,
    h10, Nat.lt_irrefl, Bool.false_and, Bool.false_eq_true, Bool.not_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, heval0, hsrc, hbf,
    Int.toNat_zero, Nat.zero_mul, beq_self_eq_true, Bool.true_or, Bool.and_true,
    Nat.lt_irrefl, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rfl

/-- CR 118.12 / CR 614.16 / CR 702.123a: Accepting a `.chooseBool` prompt for a positive
self-counter-placement cost (`n > 0`, e.g. `Fabricate N`) with `sourceId` pointing to a phased-in
battlefield object `o` that can receive `n` counters of kind `ck` (`!g.cantPutCountersOn o ck n`) and
`guard.optionalOnceSource? = none` invokes `putCountersDeferredLog o.id ck n (some p) (.playerPutsOn p)`
with `cause := some (.costPayment .putCounters p forObj)` (CR 614.16 cost-payment cause) and
delivers `(true, 1)` to the interpreter. -/
theorem answerChooseBool_interp_putCountersSelf_accept_pos (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (prompt : String) (n : Nat) (ck : CounterKind)
    (sourceId : Option ObjectId) (guard : BoolChoiceGuard) (o : GameObject)
    (hpos : 0 < n)
    (honce : guard.optionalOnceSource? = none)
    (hsrc : sourceId.bind g.findObject? = some o)
    (hbf : o.isOnBattlefield = true)
    (hnotCant : g.cantPutCountersOn o ck n = false)
    (hcan : g.canPayResolutionNonManaCost p
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) sourceId guard 1 = true) :
    let cost := CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)
    let forObj :=
      if g.currentResolvingContext?.isSome then resolvingForObj <|> sourceId
      else g.resolvingAbility <|> g.resolvingSpell
    let g1 := g.putCountersDeferredLog o.id ck n (some p) (.playerPutsOn p)
      (cause := some (.costPayment .putCounters p forObj))
    answerChooseBool g p resolvingForObj prompt (some cost) 1 .interp sourceId guard .accept =
      .ok ((g1.deliverBoolChoice true 1).finishResolutionChoice) := by
  have hsplit : splitResolutionNonManaCost
      (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) =
      some (#[.putCounters (.const (Int.ofNat n)) ck .self], #[]) := by
    unfold splitResolutionNonManaCost CostSpec.ofItem
    dsimp only [Id.run]
    rw [← Array.forIn_toList]
    rfl
  have hmana : (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)).mana.includesManaPayment = false := by
    unfold CostSpec.mana CostSpec.manaCost CostSpec.ofItem
    rw [← Array.foldl_toList]
    rfl
  have hevalN : EvalExpr.evalValue g (g.resolutionCostEvalEnv p sourceId) (.const (Int.ofNat n)) = Int.ofNat n := by
    unfold EvalExpr.evalValue EvalExpr.evalValueWith EvalExpr.defaultEvalFuel
    rw [EvalExpr.evalValueFuel.eq_def]
    rfl
  have htoNat : (Int.ofNat n).toNat * 1 = n := by simp
  have h10 : (1 == 0) = false := rfl
  unfold answerChooseBool payAnswerChooseBoolCost finishAnswerChooseBoolAccept
  dsimp only [CostSpec.ofItem] at hsplit hmana hcan ⊢
  simp only [hsplit, hmana, hcan, honce,
    h10, Nat.lt_irrefl, Bool.false_and, Bool.false_eq_true, Bool.not_true,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil, hevalN, htoNat, hsrc, hbf,
    hnotCant, hpos, Bool.not_false, Bool.or_true, Bool.and_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rfl

/-- CR 702.154a / 508.8: Declining the final CR 702.154a Enlist choice (when no
further enlist attacker slots remain or no legal enlist candidates remain)
restores `Pending.declareAttackers` and delegates directly to
`commitDeclaredAttackersWith trampolineDrain` with the accumulated `enlistedPairs`. -/
theorem answerChooseObjects_enlistCreature_final_decline (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (attackerId : ObjectId) (remainingAttackers : Array ObjectId)
    (enlistedPairs : Array (ObjectId × ObjectId)) (declarer : PlayerId)
    (allIds : Array ObjectId) (defender : Option PlayerId)
    (each : Array (Option PlayerId)) (planeswalkers : Array (Option ObjectId))
    (exertAttackers : Array ObjectId)
    (hact : spec.action = .enlistCreature attackerId remainingAttackers enlistedPairs
      declarer allIds defender each planeswalkers exertAttackers)
    (hpol : spec.policy = .range 0 1 true)
    (hfinal : remainingAttackers[0]? = none ∨
      (g.legalEnlistCandidates declarer allIds (enlistedPairs.map Prod.snd)).isEmpty = true) :
    answerChooseObjects g p resolvingForObj spec .decline =
      (g.change (.pending .declareAttackers)).commitDeclaredAttackersWith trampolineDrain
        declarer allIds defender each planeswalkers exertAttackers enlistedPairs := by
  unfold answerChooseObjects answerChooseObjectsGeneralDecline
  rcases hfinal with hnone | hemp
  · simp [hact, hpol, hnone]
  · cases hr : remainingAttackers[0]? with
    | none => simp [hact, hpol, hr]
    | some _ => simp [hact, hpol, hr, hemp]

/-- CR 702.154a / 508.8: Picking a legal untapped battlefield creature `enlId`
for the final CR 702.154a Enlist choice (when no further enlist attacker slots
remain or no legal enlist candidates remain afterward) appends `(attackerId, enlId)`
to `enlistedPairs`, restores `Pending.declareAttackers`, and delegates directly to
`commitDeclaredAttackersWith trampolineDrain`. -/
theorem answerChooseObjects_enlistCreature_final_pick (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (attackerId : ObjectId) (remainingAttackers : Array ObjectId)
    (enlistedPairs : Array (ObjectId × ObjectId)) (declarer : PlayerId)
    (allIds : Array ObjectId) (defender : Option PlayerId)
    (each : Array (Option PlayerId)) (planeswalkers : Array (Option ObjectId))
    (exertAttackers : Array ObjectId)
    (enlId : ObjectId) (enlObj : GameObject)
    (hact : spec.action = .enlistCreature attackerId remainingAttackers enlistedPairs
      declarer allIds defender each planeswalkers exertAttackers)
    (hpol : spec.policy = .range 0 1 true)
    (hlive : spec.liveZone? = some .battlefield)
    (huntapped : spec.requireUntapped = true)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hcand : spec.candidates.contains enlId = true)
    (hfind : g.findObject? enlId = some enlObj)
    (hbf : enlObj.isOnBattlefield = true)
    (htap : enlObj.status.tapped = false)
    (hfinal : remainingAttackers[0]? = none ∨
      (g.legalEnlistCandidates declarer allIds
        ((enlistedPairs.push (attackerId, enlId)).map Prod.snd)).isEmpty = true) :
    answerChooseObjects g p resolvingForObj spec (.objects #[enlId]) =
      (g.change (.pending .declareAttackers)).commitDeclaredAttackersWith trampolineDrain
        declarer allIds defender each planeswalkers exertAttackers
        (enlistedPairs.push (attackerId, enlId)) := by
  have hval : validateGeneralObjectPick g p spec (Nat.min 0 (g.liveObjectCandidates p spec).size)
      1 false none none #[enlId] = Except.ok () := by
    unfold validateGeneralObjectPick
    have herase : (#[enlId] : Array ObjectId).toList.eraseDups.length = 1 := rfl
    have hsz : (#[enlId] : Array ObjectId).size = 1 := rfl
    simp only [herase, hsz, Nat.zero_min, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.lt_irrefl, Nat.not_lt_zero, hlive, hdp, hdmv, hmct, hslt,
      bind, Except.bind, pure, Except.pure]
    rw [← Array.forIn_toList]
    simp [hcand, hfind, hbf, huntapped, htap, hpol]
    rfl
  unfold answerChooseObjects answerChooseObjectsGeneralPick
  simp only [hact, hpol, bind, Except.bind, hval]
  rcases hfinal with hnone | hemp
  · simp [hnone]
  · cases remainingAttackers[0]? with
    | none => simp
    | some _ =>
      simp only [Array.map_push] at hemp
      simp [hemp]

/-- CR 700.8d: Declining a `.chooseParty` prompt chooses an empty party (`#[]`) for `p`,
advances `stepChooseParty` with `(p, #[])`, and finishes the resolution choice. -/
theorem answerChooseObjects_chooseParty_decline_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (allPlayers remaining : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause)
    (hact : spec.action = .chooseParty allPlayers remaining chosen cause)
    (hpol : spec.policy = .party) :
    answerChooseObjects g p resolvingForObj spec .decline =
      .ok ((g.stepChooseParty allPlayers remaining (chosen.push (p, #[])) cause).finishResolutionChoice) := by
  unfold answerChooseObjects answerChooseObjectsGeneralDecline
  simp only [hact, hpol, Nat.zero_min, Nat.not_lt_zero, Bool.not_true]
  rfl

/-- CR 700.8d: Answering a `.chooseParty` prompt with a selection that fails
`Game.isValidPartySelection` is rejected with an error. -/
theorem answerChooseObjects_chooseParty_invalid_error (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (allPlayers remaining : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause) (ids : Array ObjectId)
    (hact : spec.action = .chooseParty allPlayers remaining chosen cause)
    (hpol : spec.policy = .party)
    (hlz : spec.liveZone? = some .battlefield)
    (huntap : spec.requireUntapped = false)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hle : ids.size ≤ Nat.min 4 (g.liveObjectCandidates p spec).size)
    (hcands : ids.all (spec.candidates.contains ·) = true)
    (hlive : ∀ id ∈ ids, ∃ o, g.findObject? id = some o ∧ o.isOnBattlefield = true)
    (hinvalid : g.isValidPartySelection p ids = false) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .error "Chosen creatures must form a valid party (up to one each of Cleric, Rogue, Warrior, and Wizard)" := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  have hng : ¬ Nat.min 4 (g.liveObjectCandidates p spec).size < ids.size := Nat.not_lt.mpr hle
  simp only [hact, hpol, hlz, hdp, hdmv, hmct, hslt, hnodup, hng, hcands, hinvalid,
    bne_self_eq_false, Bool.false_eq_true, Bool.not_true, Bool.not_false, Bool.false_and,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [forIn_ok_of_step ids _ (fun id hid => by
    rcases hlive id hid with ⟨o, hfind, hbf⟩
    simp [hfind, hbf, huntap])]
  rfl

/-- CR 700.8d: Answering a `.chooseParty` prompt with a valid party selection advances
`stepChooseParty` with `(p, ids)` and finishes the resolution choice. -/
theorem answerChooseObjects_chooseParty_valid_ok (g : Game) (p : PlayerId)
    (resolvingForObj : Option ObjectId) (spec : ObjectChoiceSpec)
    (allPlayers remaining : Array PlayerId) (chosen : Array (PlayerId × Array ObjectId))
    (cause : EventCause) (ids : Array ObjectId)
    (hact : spec.action = .chooseParty allPlayers remaining chosen cause)
    (hpol : spec.policy = .party)
    (hlz : spec.liveZone? = some .battlefield)
    (huntap : spec.requireUntapped = false)
    (hdp : spec.distinctPowers = false)
    (hdmv : spec.distinctManaValues = false)
    (hmct : spec.minCardTypes? = none)
    (hslt : spec.shareLandType = false)
    (hnodup : ids.toList.eraseDups.length = ids.size)
    (hle : ids.size ≤ Nat.min 4 (g.liveObjectCandidates p spec).size)
    (hcands : ids.all (spec.candidates.contains ·) = true)
    (hlive : ∀ id ∈ ids, ∃ o, g.findObject? id = some o ∧ o.isOnBattlefield = true)
    (hvalid : g.isValidPartySelection p ids = true) :
    answerChooseObjects g p resolvingForObj spec (.objects ids) =
      .ok ((g.stepChooseParty allPlayers remaining (chosen.push (p, ids)) cause).finishResolutionChoice) := by
  unfold answerChooseObjects answerChooseObjectsGeneralPick validateGeneralObjectPick
  have hng : ¬ Nat.min 4 (g.liveObjectCandidates p spec).size < ids.size := Nat.not_lt.mpr hle
  simp only [hact, hpol, hlz, hdp, hdmv, hmct, hslt, hnodup, hng, hcands, hvalid,
    bne_self_eq_false, Bool.false_eq_true, Bool.not_true, Bool.false_and,
    ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [forIn_ok_of_step ids _ (fun id hid => by
    rcases hlive id hid with ⟨o, hfind, hbf⟩
    simp [hfind, hbf, huntap])]
  rfl

end Game
end Mtg.Engine
