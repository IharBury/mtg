import Mtg.Engine.Game.Interpreter.MoveZoneHelpers
import Mtg.Engine.Game.Interpreter.Permanent
import Mtg.Engine.Game.Interpreter.DamageLife
import Mtg.Engine.Game.Interpreter.Player
import Mtg.Engine.Game.Interpreter.Stack

/-!
# Interpreter Continuation Step (`InterpCont` Dispatch)

Handles popped `InterpCont` frames when the active instruction queue finishes,
resuming multi-step loops, interactive choices, bindings, and conditional branches.
-/

namespace Mtg.Engine
namespace Game

@[noinline] private def stepInterpContPutLookedAndRest (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (ids : Array ObjectId) (chooser : PlayerId)
    (ownersLooked : Array (PlayerId × Array ObjectId)) (dest : DestZoneSpec)
    (mods : MoveMods) (rest : RestPlacement) (cause : EventCause)
    (revealTaken : Bool)
    (secondTake? : Option (ObjectPred × ExprCountRange × DestZoneSpec × MoveMods) := none)
    (splitDest? : Option (ObjectPred × DestZoneSpec × MoveMods) := none)
    (attachEquipmentTo? : Option ObjectExpr := none)
    (splitDestOptional : Bool := false)
    (requireAtLeastOne : Bool := false)
    (pendingFirstPicks : Array ObjectId := #[]) :
    Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let env := interpEnv g ctx
  let liveChosen := (pendingFirstPicks ++ ids).filter fun id => (g.findObject? id).isSome
  -- When a two-category take (`secondTake? = some ...`) moves both chosen cards to the same
  -- destination with identical modifiers (e.g. Green Sun's Twilight), defer moving the first
  -- pick until the second pick is also chosen so both enter/move simultaneously in one batch
  -- (CR 614.12: e.g. Dryad Arbor + Hinterland Harbor).
  match secondTake?, splitDest?, attachEquipmentTo? with
  | some (f2, cnt2, dest2, mods2), none, none =>
    if dest == dest2 && mods == mods2 && !mods.mayTransformOnEnter then
      let ownersRem := ownersLooked.map fun (op, ls) => (op, ls.filter (!liveChosen.contains ·))
      return (g, stack.push (.afterInspectSecondTake chooser ownersRem f2 cnt2 dest2 mods2 rest cause revealTaken requireAtLeastOne liveChosen))
  | _, _, _ => pure ()
  let p := ownersLooked[0]?.map Prod.fst |>.getD ctx.controller
  let pushRests (st : Array InterpCont) (skipIds : Array ObjectId) : Array InterpCont :=
    match secondTake? with
    | some (f2, cnt2, dest2, mods2) =>
      let ownersRem := ownersLooked.map fun (op, ls) => (op, ls.filter (!skipIds.contains ·))
      st.push (.afterInspectSecondTake chooser ownersRem f2 cnt2 dest2 mods2 rest cause revealTaken requireAtLeastOne #[])
    | none =>
      if rest == .leaveInPlace then st
      else
        let shuffle := rest == .shuffleIntoLibrary
        ownersLooked.reverse.foldl (fun acc (ownerP, ownerLooked) =>
          if !g.stillInGame ownerP then acc
          else
            let pRest := ownerLooked.filter (!skipIds.contains ·)
            if pRest.isEmpty && !shuffle then acc
            else acc.push (.afterRevealUntil ownerP pRest shuffle #[] cause (some rest))) st
  if let some (splitPred, sDest, sMods) := splitDest? then
    let mut moveCs : Array InterpCont := #[]
    if !liveChosen.isEmpty then
      if revealTaken then
        g := g.record (GameEvent.revealed g.turnNumber p liveChosen (cause := some cause))
        g := liveChosen.foldl (fun g id =>
          match g.findObject? id with
          | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
          | none => g) g
      let splitIds := liveChosen.filter fun id =>
        (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) splitPred
      let mainIds := liveChosen.filter fun id => !splitIds.contains id
      if splitDestOptional && !splitIds.isEmpty && g.stillInGame chooser then
        let names := String.intercalate ", " (splitIds.filterMap fun id => (g.findObject? id).map g.name).toList
        g := g.beginResolutionChoice chooser
          (.chooseBool s!"may put {names} onto the battlefield (accept), or put into your hand (decline)"
            (defaultAns := .accept) (kind := .interp))
          s!"{g.playerName chooser} may put {names} onto the battlefield"
        stack := pushRests stack liveChosen |>.push
          (.ext (.optionalSplitDestChoice splitIds mainIds sDest sMods dest mods cause none))
        return (g, stack)
      let (g1, sCs) :=
        if splitIds.isEmpty then (g, #[])
        else g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx splitIds sDest .put sMods cause
      g := g1
      if !mainIds.isEmpty then
        if g.sbaPaused || !sCs.isEmpty then
          moveCs := #[.afterMoveLoop mainIds dest .put mods cause] ++ sCs
        else
          let (g2, mCs) := g.withBatchReturn (some cause) fun g =>
            execMoveLoopStep g env ctx mainIds dest .put mods cause
          g := g2; moveCs := mCs
      else
        moveCs := sCs
    stack := pushRests stack liveChosen ++ moveCs
    return (g, stack)
  match dest with
  | .hand _toWho =>
    let mut movedHandIds : Array ObjectId := #[]
    if !liveChosen.isEmpty then
      if revealTaken then
        g := g.record (GameEvent.revealed g.turnNumber p liveChosen (cause := some cause))
      let (g1, arrivedIds) := g.withBatchReturn (some cause) fun g => Id.run do
        let mut g := g
        let mut arrived : Array ObjectId := #[]
        for i in [0:liveChosen.size] do
          if let some id := liveChosen[i]? then
            if let some o := g.findObject? id then
              -- CR 400.3: a card can enter only its owner's hand.
              let dstP := o.owner
              let name := g.name o
              let (g', _) := g.move id (.hand dstP) none (cause := some cause)
              g := g'
              if g.sbaPaused then
                let rem := liveChosen.extract (i + 1) liveChosen.size
                if !rem.isEmpty then
                  g := g.chainTask (.interp {
                    ctx, queue := #[],
                    stack := #[.afterMoveLoop rem dest .put mods cause] })
                return (g, arrived)
              else if let some moved := g.followMovedToZone? id (· == .hand dstP) then
                arrived := arrived.push moved.id
                let handDesc := if dstP == p then "their hand" else s!"{g.playerName dstP}'s hand"
                if revealTaken then
                  g := g.logMsg s!"{g.playerName p} reveals {name} and puts it into {handDesc}"
                else
                  g := g.logMsg s!"{g.playerName p} puts {name} into {handDesc}"
        return (g, arrived)
      g := g1
      movedHandIds := arrivedIds
    let (g2, st') := deliverStepOutcomeOverride g stack
      { objects := movedHandIds, movedCount := movedHandIds.size
        movedCardsCount? := some movedHandIds.size, succeeded := !movedHandIds.isEmpty }
    g := g2; stack := st'
    stack := pushRests stack liveChosen
  | .battlefield _ =>
    if mods.mayTransformOnEnter then
      let looked := ownersLooked[0]?.map Prod.snd |>.getD #[]
      match liveChosen[0]? with
      | some id =>
        let restIds := looked.filter (· != id)
        stack := stack.push (.afterRevealUntil p restIds (rest == .shuffleIntoLibrary) #[] cause (some rest))
        g := g.enterFromNickFury p id (cause := some cause)
        if g.sbaPaused then
          stack := stack.push (.afterPutToBattlefield id false { mayTransformOnEnter := true } cause true)
        else if g.stillInGame p then
          if let some o := g.followMovedToZone? id (· == .battlefield) then
            let (g1, cont?) := maybePromptTransformEntered g ctx o.id { mayTransformOnEnter := true } cause
            g := g1
            if let some cont := cont? then
              stack := stack.push cont
      | none =>
        stack := pushRests stack #[]
    else
      let mut moveCs : Array InterpCont := #[]
      if !liveChosen.isEmpty then
        if revealTaken then
          g := g.record (GameEvent.revealed g.turnNumber p liveChosen (cause := some cause))
          g := liveChosen.foldl (fun g id =>
            match g.findObject? id with
            | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
            | none => g) g
        let (g1, cs) := g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx liveChosen dest .put mods cause
        g := g1; moveCs := cs
      if secondTake?.isNone && moveCs.isEmpty then
        let movedBfIds := liveChosen.filterMap fun id =>
          (g.followMovedToZone? id (· == .battlefield)).map (·.id)
        let (g2, st') := deliverStepOutcomeOverride g stack
          { objects := movedBfIds, movedCount := movedBfIds.size,
            movedCardsCount? := some movedBfIds.size, succeeded := !movedBfIds.isEmpty }
        g := g2; stack := st'
      let attachCs : Array InterpCont :=
        match attachEquipmentTo? with
        | some ae =>
          if liveChosen.isEmpty then #[]
          else #[.afterInspectAttachEquipment chooser liveChosen ae cause]
        | none => #[]
      stack := pushRests stack liveChosen ++ attachCs ++ moveCs
  | _ =>
    let mut moveCs : Array InterpCont := #[]
    if !liveChosen.isEmpty then
      if revealTaken then
        g := g.record (GameEvent.revealed g.turnNumber p liveChosen (cause := some cause))
        g := liveChosen.foldl (fun g id =>
          match g.findObject? id with
          | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
          | none => g) g
      let (g1, cs) := g.withBatchReturn (some cause) fun g =>
        execMoveLoopStep g env ctx liveChosen dest .put mods cause
      g := g1; moveCs := cs
    stack := pushRests stack liveChosen ++ moveCs
  return (g, stack)

@[noinline] private def stepInterpContObjectsRevealPile (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (action : InterpObjectsAction) (chosen? : Option (Array ObjectId)) :
    Game × InterpState := Id.run do
  let mut g := g
  let mut stack := stack
  let ids := chosen?.getD #[]
  match action with
  | .putLookedAndRest chooser ownersLooked dest mods rest cause revealTaken secondTake? splitDest? attachEquipmentTo? splitDestOptional requireAtLeastOne pendingFirstPicks =>
    let (g1, st1) := stepInterpContPutLookedAndRest g ctx stack ids chooser ownersLooked dest mods rest cause revealTaken secondTake? splitDest? attachEquipmentTo? splitDestOptional requireAtLeastOne pendingFirstPicks
    g := g1; stack := st1
  | .excludeOneThenCast controller allExiled castPerm cause =>
    let env := interpEnv g ctx
    let remaining := allExiled.filter fun id => !ids.contains id && (g.findObject? id).any (·.zone == .exile)
    if !ids.isEmpty then
      let exclName := ((ids[0]?.bind g.findObject?).map g.name).getD "a card"
      g := g.logMsg s!"{exclName} is excluded"
    if !remaining.isEmpty && g.stillInGame controller then
      g := offerResolutionCastOrPlay g env { ctx with controller } (remaining.filterMap g.findObject?) castPerm cause
  | .deliverChosenObjects linkSrc? =>
    let liveIds := ids.filter fun id => (g.findObject? id).isSome
    if let some sid := linkSrc? then
      if (g.findObject? sid).isSome then
        g := g.changeObject sid (.linkedObjects liveIds)
    let (g2, st') := deliverStepOutcomeOverride g stack
      { objects := liveIds, movedCount := liveIds.size, succeeded := !liveIds.isEmpty }
    g := g2; stack := st'
  | .splitPilesChoose splitter pileChooser looked chosenDest otherDest cause pileChooserOptions faceDownAndFaceUp =>
    let pile1 := ids.filter fun id => (g.findObject? id).isSome
    let pile2 := looked.filter fun id => !pile1.contains id && (g.findObject? id).isSome
    let fmtPile (xs : Array ObjectId) : String :=
      if xs.isEmpty then "(empty)"
      else String.intercalate ", " (xs.filterMap fun id => (g.findObject? id).map g.name).toList
    let p1Desc := fmtPile pile1
    let p2Desc := fmtPile pile2
    if faceDownAndFaceUp then
      if !pile1.isEmpty then
        g := g.record (GameEvent.revealed g.turnNumber splitter pile1 (cause := some cause))
        g := pile1.foldl (fun acc id =>
          match acc.findObject? id with
          | some o => acc.logMsg s!"{acc.playerName splitter} puts {acc.name o} into the face-up pile"
          | none => acc) g
      g := g.logMsg s!"{g.playerName splitter} separates the cards into a face-up pile [{p1Desc}] and a face-down pile ({pile2.size} card(s))"
    else
      g := g.logMsg s!"{g.playerName splitter} separates the cards into Pile 1 [{p1Desc}] and Pile 2 [{p2Desc}]"
    let liveChooserOpts := pileChooserOptions.filter g.stillInGame
    if liveChooserOpts.size > 1 && g.stillInGame ctx.controller then
      stack := stack.push (.ext (.chooseSplitPileChooser pile1 pile2 chosenDest otherDest cause none))
      g := g.beginResolutionChoice ctx.controller
        (.chooseOption (.player liveChooserOpts none "choose an opponent to choose one of the piles"))
        s!"{g.playerName ctx.controller} chooses an opponent to choose one of the piles"
    else
      let effChooser := liveChooserOpts[0]?.getD pileChooser
      if g.stillInGame effChooser then
        let defaultAns : BoolDefault := if pile1.size ≥ pile2.size then .accept else .decline
        let promptStr :=
          if faceDownAndFaceUp then
            s!"choose the face-up pile [{p1Desc}] (accept) or the face-down pile ({pile2.size} card(s)) (decline)"
          else
            s!"choose Pile 1 [{p1Desc}] (accept) or Pile 2 [{p2Desc}] (decline)"
        stack := stack.push (.afterSplitPilePick pile1 pile2 chosenDest otherDest cause none (some effChooser))
        g := g.beginResolutionChoice effChooser
          (.chooseBool promptStr
            (defaultAns := defaultAns)
            (guard := { subjectPlayer? := some effChooser }))
          s!"{g.playerName effChooser} chooses one of the piles"
  | .revealObjects p cause remainingPids whoExpr objsExpr count? accumObjs accumPlayers =>
    let liveIds := ids.filter fun id => (g.findObject? id).isSome
    if !liveIds.isEmpty then
      g := g.record (GameEvent.revealed g.turnNumber p liveIds (cause := some cause))
      g := liveIds.foldl (fun g id =>
        match g.findObject? id with
        | some c => g.logMsg s!"{g.playerName p} reveals {g.name c}"
        | none => g) g
    let nextObjs := accumObjs ++ liveIds
    let nextPlayers := if liveIds.isEmpty then accumPlayers else accumPlayers.push p
    if remainingPids.isEmpty then
      let (g2, st') := deliverStepOutcomeOverride g stack
        { objects := nextObjs, players := nextPlayers,
          movedCount := nextObjs.size,
          matchingManaValueCount := countMatchingManaValues g nextObjs,
          succeeded := !nextObjs.isEmpty || count? == some .anyNumber }
      g := g2; stack := st'
    else
      let env := interpEnv g ctx
      let (g1, ov?, conts) := execRevealLoopStep g env ctx remainingPids whoExpr objsExpr count? cause nextObjs nextPlayers
      g := g1
      if let some ov := ov? then
        let (g2, st') := deliverStepOutcomeOverride g stack ov
        g := g2; stack := st'
      if !conts.isEmpty then
        stack := stack ++ conts
  | .exileRevealedHand p victim sourceId cause =>
    if let some id := ids[0]? then
      if (g.findObject? id).any (·.zone == .hand victim) then
        let (g1, _) := g.move id .exile none (cause := some cause)
        g := g1
        if g.sbaPaused then
          stack := stack.push (.onObjectsChoice (.exileRevealedHand p victim sourceId cause) (some #[id]))
        else if let some ex := g.followMovedToZone? id (· == .exile) then
          g := (g.changeObject ex.id (.exiledBy sourceId)).logMsg
            s!"{g.playerName p} exiles {g.name ex} from {g.playerName victim}'s hand"
          let (g2, st') := deliverStepOutcomeOverride g stack { objects := #[ex.id], movedCount := 1, succeeded := true }
          g := g2; stack := st'
        else
          let (g2, st') := deliverStepOutcomeOverride g stack {}
          g := g2; stack := st'
      else if let some ex := g.followMovedToZone? id (· == .exile) then
        g := (g.changeObject ex.id (.exiledBy sourceId)).logMsg
          s!"{g.playerName p} exiles {g.name ex} from {g.playerName victim}'s hand"
        let (g2, st') := deliverStepOutcomeOverride g stack { objects := #[ex.id], movedCount := 1, succeeded := true }
        g := g2; stack := st'
      else
        let (g2, st') := deliverStepOutcomeOverride g stack {}
        g := g2; stack := st'
    else
      let (g2, st') := deliverStepOutcomeOverride g stack {}
      g := g2; stack := st'
  | .extrapolateReveal p chooserExpr =>
    match ids with
    | #[a, b] =>
      g := g.record (GameEvent.revealed g.turnNumber p #[a, b]
        (cause := some (g.resolvingOrRuleCause p)))
      let nameA := ((g.findObject? a).map g.name).getD ""
      let nameB := ((g.findObject? b).map g.name).getD ""
      g := g.logMsg s!"{g.playerName p} reveals {nameA} and {nameB}"
      let env := interpEnv g ctx
      let choosers := (EvalExpr.evalPlayer g env chooserExpr).filter g.stillInGame
      if h1 : choosers.size = 1 then
        let oppId := choosers[0]'(by omega)
        g := g.beginResolutionChoice oppId
          (.chooseObjects {
            candidates := #[a, b]
            prompt := "choose one of the revealed cards"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .extrapolatePick p
            subjectPlayer? := some p
          })
          s!"{g.playerName oppId} chooses one of them"
      else if choosers.size > 1 then
        g := g.beginResolutionChoice p
          (.chooseOption (.player choosers none "choose an opponent to choose one of the revealed cards"))
          s!"{g.playerName p} chooses an opponent to choose one of the revealed cards"
        stack := stack.push (.afterChooseExtrapolateOpponent p a b)
    | _ => pure ()
  | .sequentialPickStep chooser owner remaining picks rest cause byOpp chosenOpp? =>
    let env := interpEnv g ctx
    match chosen? with
    | none =>
      let (g1, cs) := stepSequentialPick g env ctx (some chooser) owner remaining picks rest cause byOpp chosenOpp?
      g := g1
      if !cs.isEmpty then stack := stack ++ cs
    | some picked =>
      match picks[0]? with
      | none =>
        let liveRem := remaining.filter fun id => (g.findObject? id).isSome
        if rest != .leaveInPlace && (!liveRem.isEmpty || rest == .shuffleIntoLibrary) && g.stillInGame owner then
          g := g.finishInspectLibraryRest owner rest liveRem cause
      | some (dest, mods) =>
        let restPicks := picks.extract 1 picks.size
        let restByOpp := byOpp.extract 1 byOpp.size
        let chosenId? := picked[0]?.filter fun id => (g.findObject? id).isSome
        let nextRem :=
          match chosenId? with
          | some cid => remaining.filter fun id => id != cid && (g.findObject? id).isSome
          | none => remaining.filter fun id => (g.findObject? id).isSome
        let (g1, (moveCs, paused)) :=
          match chosenId? with
          | some cid =>
            g.withBatchReturn (some cause) fun g =>
              let (g', cs) := execMoveLoopStep g env ctx #[cid] dest .put mods cause
              (g', (cs, g'.sbaPaused || g'.pending != Pending.none || g'.afterRandom != AfterRandom.none))
          | none => (g, (#[], false))
        g := g1
        if paused || !moveCs.isEmpty then
          stack := stack.push (.onObjectsChoice (.sequentialPickStep chooser owner nextRem restPicks rest cause restByOpp chosenOpp?) none) ++ moveCs
        else
          let (g2, cs2) := stepSequentialPick g env ctx (some chooser) owner nextRem restPicks rest cause restByOpp chosenOpp?
          g := g2
          if !cs2.isEmpty then stack := stack ++ cs2
  | _ => pure ()
  return (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContObjectsBoardStack (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (action : InterpObjectsAction) (chosen? : Option (Array ObjectId)) :
    Game × InterpState := Id.run do
  let mut g := g
  let mut ctx := ctx
  let mut queue := queue
  let mut pc := pc
  let mut stack := stack
  let ids := chosen?.getD #[]
  match action with
  | .removeAnyCounterAndDraw p cause =>
    if let some id := ids[0]? then
      if let some cur := g.findObject? id then
        if cur.isOnBattlefield then
          g := g.removeOneCounterFrom p cur cause
  | .moveObjects dest verb mods linkedExileSrcIds cause discardChooser? invertPool? =>
    let ids := match invertPool? with
      | some pool => pool.filter (!ids.contains ·)
      | none => ids
    if !ids.isEmpty then
      let env := interpEnv g ctx
      let (effMods, upkeepBatchRet?) : MoveMods × Option (TurnOwnerSpec × Bool × DestOwnerSpec) :=
        match dest, mods.delayedReturn? with
        | .exile, some (.atNextUpkeep whose tapped under) =>
          if ids.size > 1 then ({ mods with delayedReturn? := none }, some (whose, tapped, under))
          else (mods, none)
        | _, _ => (mods, none)
      let (g1, (cs, paused)) := g.withBatchReturn (some cause) fun g =>
        let (g', cs) := execMoveLoopStep g env ctx ids dest verb effMods cause discardChooser?
        (g', (cs, g'.sbaPaused))
      g := g1
      if let some (whose, tapped, under) := upkeepBatchRet? then
        let movedIds := ids.foldl (fun acc oid =>
          acc ++ (g.followMovedAllToZone oid (· == .exile)).map (·.id)) #[]
        if !movedIds.isEmpty then
          let retBody : Instruction :=
            .moveZone (.stepObjects ⟨0⟩) (.battlefield under) .put
              { tapped := tapped, enterTransformed := mods.enterTransformed }
          let dt : DelayedTrigger := {
            controller := ctx.controller
            source := ctx.sourceId.bind g.findObject?
            kind := .generic (.stepBegins .upkeep whose) .perOccurrence none { body := retBody } true .indefinite
            cause
            stepEnv := #[(⟨0⟩, { objects := movedIds, movedCount := movedIds.size, succeeded := true })]
          }
          g := (g.registerDelayedTrigger dt).logMsg
            s!"{movedIds.size} exiled card(s) will return at the beginning of the next upkeep"
      if !linkedExileSrcIds.isEmpty then
        if paused || !cs.isEmpty then
          stack := stack.push (.unlinkExileAfterMove linkedExileSrcIds ids)
        else
          g := unlinkExileIds g linkedExileSrcIds ids
      match dest, mods.grantPlayPerm? with
      | .exile, some gp =>
        if gp.castNow && !gp.copyAndCast then
          if paused || !cs.isEmpty then
            stack := stack.push (.afterExileCastNow ids gp cause)
          else
            let exiledCards := ids.foldl (fun acc oid =>
              acc ++ g.followMovedAllToZone oid (· == .exile)) #[]
            g := offerResolutionCastOrPlay g env ctx exiledCards gp cause
      | _, _ => pure ()
      if !cs.isEmpty then
        stack := stack ++ cs
  | .sacrificeObjects chooser cause =>
    let validIds := ids.filter fun id =>
      (g.findObject? id).any fun o =>
        o.isOnBattlefield && !g.cantSacrificeObject chooser o (causeCtrl? := some ctx.controller)
    if !validIds.isEmpty then
      let preBf := g.battlefield
      let pairs := validIds.map fun id => (chooser, id)
      g := g.withBatch (some cause) fun g =>
        g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause)
  | .setTappedObjects tapped cause actor? =>
    let validIds := ids.filter fun id =>
      (g.findObject? id).any (·.isOnBattlefield)
    if !validIds.isEmpty then
      g := g.withBatch (some cause) fun g =>
        if tapped then
          validIds.foldl (fun g id =>
            match g.findObject? id with
            | some cur => if cur.isOnBattlefield && !cur.status.tapped then g.becomeTapped cur (cause := some cause) (actor := actor?) else g
            | none => g) g
        else
          g.untapPermanentsLoop validIds (cause := some cause) (logged := true)
            (sourceId := ctx.sourceId)
  | .assimilateObjects linkToSource cause =>
    if !ids.isEmpty then
      g := execAssimilateObjects g ctx ids linkToSource cause
  | .beholdQuality chooser quality onYes onNo cause =>
    let chosenObj? : Option GameObject :=
      if !g.stillInGame chooser then none
      else
        ids[0]?.bind fun oid =>
          (g.findObject? oid).filter fun o =>
            g.hasSubtype o quality &&
              ((o.isOnBattlefield && g.controlledBy o chooser) ||
               (o.zone == .hand chooser && isDiscardableCard o))
    match chosenObj? with
    | some o =>
      let effCause := g.resolveOptionalCause (some cause) (fallbackCtrl := some chooser)
      g := g.withBatch (some effCause) fun g =>
        let g :=
          if o.zone == .hand chooser then
            g.record (GameEvent.revealed g.turnNumber chooser #[o.id] (cause := some effCause))
          else g
        g.record (GameEvent.beheld g.turnNumber chooser quality (cause := effCause))
      g := g.logMsg s!"{g.playerName chooser} beholds a {quality}"
      if g.currentResolvingContext?.isSome then
        let id : EffectId := ⟨max 1 g.nextEffectId⟩
        g := g.change (.nextEffectId (id.raw + 1))
        ctx := { ctx with oneShotEffectId := id }
      if onYes != .noop then
        queue := #[onYes]; pc := 0
    | none =>
      if g.stillInGame chooser then
        g := g.logMsg s!"{g.playerName chooser} does not behold a {quality}"
      if onNo != .noop then
        queue := #[onNo]; pc := 0
  | .tapAnyNumberForOptional chooser onYes onNo cause =>
    let validIds :=
      if !g.stillInGame chooser then #[]
      else ids.filter fun oid =>
        (g.findObject? oid).any fun o =>
          o.isOnBattlefield && !o.status.tapped && g.controlledBy o chooser
    if !validIds.isEmpty then
      let effCause := g.resolveOptionalCause (some cause) (fallbackCtrl := some chooser)
      g := g.withBatch (some effCause) fun g =>
        validIds.foldl (fun g oid =>
          match g.findObject? oid with
          | some cur =>
            if cur.isOnBattlefield && !cur.status.tapped then
              g.becomeTapped cur (cause := some effCause) (actor := some chooser)
            else g
          | none => g) g
      ctx := { ctx with costPaidObjects := validIds, lastKnownPower := some (Int.ofNat validIds.size) }
      if onYes != .noop then
        queue := #[onYes]; pc := 0
    else
      if g.stillInGame chooser then
        g := g.logMsg s!"{g.playerName chooser} taps 0 permanents"
      if onNo != .noop then
        queue := #[onNo]; pc := 0
  | .modifyCountersObjects mode cause =>
    if !ids.isEmpty then
      let (g1, cs) := g.withBatchReturn (some cause) fun g =>
        execCounterOpStep g ctx ids mode cause
      g := g1
      if !cs.isEmpty then
        stack := stack ++ cs
  | .attachObjectToChosen attId =>
    match ids[0]?.bind g.findObject?, g.findObject? attId with
    | some liveHost, some liveAtt =>
      if liveAtt.isOnBattlefield && liveHost.isOnBattlefield then
        g := g.attachSourceToWithExpiry liveAtt liveHost
    | _, _ => pure ()
  | .attachOnePerHost chooser curHostId remHosts remEqs chosenPairs cause =>
    let (remEqs', chosenPairs') :=
      match ids[0]? with
      | some eqId =>
        if remEqs.contains eqId then
          (remEqs.filter (· != eqId), chosenPairs.push (eqId, curHostId))
        else (remEqs, chosenPairs)
      | none => (remEqs, chosenPairs)
    let (g1, cs) := stepAttachOnePerHost g chooser remHosts remEqs' chosenPairs' cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .meldWithChosen srcId res cause tapped attacking =>
    match g.findObject? srcId, ids[0]?.bind g.findObject? with
    | some liveSrc, some livePartner =>
      if liveSrc.isOnBattlefield && livePartner.isOnBattlefield &&
          liveSrc.id != livePartner.id &&
          liveSrc.owner == ctx.controller && g.controlledBy liveSrc ctx.controller &&
          livePartner.owner == ctx.controller && g.controlledBy livePartner ctx.controller then
        g := execMeldPair g ctx.controller liveSrc livePartner res cause tapped attacking
    | _, _ => pure ()
  | .forEachChosenObjects v body =>
    let liveIds := ids.filter fun id => (g.findObject? id).isSome
    if let some o0 := liveIds[0]? then
      let rem := liveIds.extract 1 liveIds.size
      if !rem.isEmpty then stack := stack.push (.forEachObjectRest v rem body)
      g := g.change (.bindStepOutcome v { objects := #[o0], succeeded := true })
      queue := #[body]; pc := 0
  | .copyChosenLinkedCard copiesN mayNewTargets copier? cause nonlegendary enterMods? =>
    let copier := copier?.getD ctx.controller
    if g.stillInGame copier then
      let (g1, targetedCopies) := ids.foldl (fun (acc : Game × Array ObjectId) cid =>
        match acc.1.findObject? cid with
        | some spell =>
          let (g', _, cs) :=
            copySingleStackOrCardCollecting acc.1 copier spell copiesN cause nonlegendary enterMods?
          (g', acc.2 ++ cs)
        | none => acc) (g, #[])
      g :=
        if !mayNewTargets || targetedCopies.isEmpty then g1
        else
          g1.beginResolutionChoice copier (.retargetStackObjects targetedCopies 0 #[] true)
            s!"{g1.playerName copier} may choose new targets for the copies"
  | .onePerTypeKeep chooser victim allCands remTypes kept cause =>
    let kept' := ids.foldl (fun acc id => if acc.contains id then acc else acc.push id) kept
    let (g1, cs) := stepOnePerTypeKeep g chooser victim allCands remTypes kept' cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .onePerTypeMove chooser allCands remTypes picked dest verb mods cause =>
    let picked' := ids.foldl (fun acc id => if acc.contains id then acc else acc.push id) picked
    let env := interpEnv g ctx
    let (g1, cs) := stepOnePerTypeMove g env ctx chooser allCands remTypes picked' dest verb mods cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .onePerManaValueMove chooser allCands remMvs picked filter? dest verb mods cause =>
    let picked' := ids.foldl (fun acc id => if acc.contains id then acc else acc.push id) picked
    let env := interpEnv g ctx
    let (g1, cs) := stepOnePerManaValueMove g env ctx chooser allCands remMvs picked' filter? dest verb mods cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .dreamsHandThenGyExile victim gyPred cause =>
    let handChosen := ids.filter fun id => (g.findObject? id).isSome
    let env := interpEnv g ctx
    let gyCands :=
      (((g.findPlayer? victim).map (·.graveyard)).getD #[]).filterMap fun id =>
        (g.findObject? id).filter fun o =>
          isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) gyPred
    if !gyCands.isEmpty && g.stillInGame ctx.controller then
      g := g.beginResolutionChoice ctx.controller
        (.chooseObjects {
          candidates := gyCands.map (·.id)
          prompt := s!"choose a matching card from {g.playerName victim}'s graveyard to exile"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .resumeInterp
          liveZone? := some .graveyard
        })
        s!"{g.playerName ctx.controller} chooses a card from {g.playerName victim}'s graveyard"
      stack := stack.push (.onObjectsChoice (.dreamsGyExile handChosen cause))
    else if !handChosen.isEmpty then
      g := g.withBatch (some cause) fun g =>
        handChosen.foldl (fun g oid =>
          match g.findObject? oid with
          | some o =>
            let nm := g.name o
            let (g', _) := g.move oid .exile none (verb := some .exile) (actor := some ctx.controller) (cause := some cause)
            g'.logMsg s!"{g'.playerName ctx.controller} exiles {nm}"
          | none => g) g
  | .dreamsGyExile handChosen cause =>
    let gyChosen := ids.filter fun id => (g.findObject? id).isSome
    let allToExile := (handChosen ++ gyChosen).filter fun id => (g.findObject? id).isSome
    if !allToExile.isEmpty then
      g := g.withBatch (some cause) fun g =>
        allToExile.foldl (fun g oid =>
          match g.findObject? oid with
          | some o =>
            let nm := g.name o
            let (g', _) := g.move oid .exile none (verb := some .exile) (actor := some ctx.controller) (cause := some cause)
            g'.logMsg s!"{g'.playerName ctx.controller} exiles {nm}"
          | none => g) g
  | .exploitSacrifice exploiterId exploiterSnap controller cause =>
    if let some sacId := ids[0]? then
      if let some sacObj := g.findObject? sacId then
        if sacObj.isOnBattlefield && g.controlledBy sacObj controller &&
            !g.cantSacrificeObject controller sacObj (causeCtrl? := some controller) then
          let expSnap :=
            match g.findObject? exploiterId with
            | some liveExp => if liveExp.isOnBattlefield then g.snapshot liveExp else exploiterSnap
            | none => exploiterSnap
          let sacSnap := g.snapshot sacObj
          let sacName := g.name sacObj
          g := g.withBatch (some cause) fun g =>
            let g := g.sacrificeToGraveyard sacObj s!"{g.playerName controller} sacrifices {sacName} (exploit)"
              (cause := some cause)
            g.record (GameEvent.exploited g.turnNumber expSnap sacSnap controller (cause := cause))
  | .soulbondPairChosen aId cause =>
    if let some bId := ids[0]? then
      match g.findObject? aId, g.findObject? bId with
      | some a, some b =>
        if a.isOnBattlefield && b.isOnBattlefield && a.id != b.id &&
            g.isCreature a && g.isCreature b &&
            g.controlledBy a ctx.controller && g.controlledBy b ctx.controller &&
            a.status.pairedWith.isNone && b.status.pairedWith.isNone then
          g := (g.record (GameEvent.paired g.turnNumber a.id b.id ctx.controller (cause := cause))).logMsg
            s!"{g.name a} is paired with {g.name b} (soulbond)"
      | _, _ => pure ()
  | .lilianaSeparatePiles splitter victim allPerms cause =>
    if g.stillInGame victim then
      let pile1 := ids.filter fun id =>
        allPerms.contains id && (g.findObject? id).any (fun o => o.isOnBattlefield && g.controlledBy o victim)
      let pile2 := allPerms.filter fun id =>
        !pile1.contains id && (g.findObject? id).any (fun o => o.isOnBattlefield && g.controlledBy o victim)
      let g1 := g.logMsg s!"{g.playerName splitter} separates {g.playerName victim}'s permanents into Pile 1 ({pile1.size}) and Pile 2 ({pile2.size})"
      g := g1.beginResolutionChoice victim
        (.chooseOption (.mode .interp #[0, 1]
          s!"choose a pile to sacrifice: 0 = Pile 1 ({pile1.size} permanent(s)), 1 = Pile 2 ({pile2.size} permanent(s))"))
        s!"{g1.playerName victim} chooses a pile of permanents to sacrifice"
      stack := stack.push (.afterLilianaChoosePile victim pile1 pile2 cause)
  | .manifestDreadPick p cTop cSecond restQueue manifestedIds cause =>
    let chosenId := ids[0]?.getD cTop
    let otherId := if chosenId == cTop then cSecond else cTop
    if g.stillInGame p && (g.findObject? chosenId).isSome then
      let (g', _) := g.putOntoBattlefield chosenId p (enterMods := #[.manifest]) (cause := some cause)
      g := g'
      stack := stack.push (.ext (.manifestDreadAfterManifest p chosenId (some otherId) restQueue manifestedIds cause))
    else
      stack := stack.push (.ext (.manifestDreadStep restQueue manifestedIds cause))
  | .trialOfAgonyPick c0 c1 dmg cause =>
    let pickedId := ids[0]?.getD c0
    let otherId := if pickedId == c0 then c1 else c0
    let srcObj? := ctx.sourceId.bind g.findObject?
    let srcSnap? := (srcObj?.map g.snapshot).orElse (fun _ => ctx.sourceSnapshot)
    let srcName := (srcObj?.map g.name).orElse (fun _ => srcSnap?.map (·.name)) |>.getD "it"
    if dmg > 0 then
      if let some target := g.findObject? pickedId then
        if target.isOnBattlefield then
          g := g.dealDamageFrom srcName target (Int.ofNat dmg)
            (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
    if let some other := g.findObject? otherId then
      if other.isOnBattlefield then
        g := (g.createEffect (.cantBlockUntilEot other.id) (cause := some cause)).logMsg
          s!"{g.name other} can't block this turn"
  | .turnFaceUpChosen cause =>
    if !ids.isEmpty then
      g := g.turnPermanentsFaceUp ctx.controller ids cause
  | .becomeCopyOfChosen targetId dur mods cause =>
    match g.findObject? targetId, ids[0]?.bind g.findObject? with
    | some o, some src =>
      if o.isOnBattlefield && g.durationActive dur then
        let base := { g.copiableValues src with isToken := o.printed.isToken, otherFace := none }
        let printed := mods.foldl (applyCopyModification (selfAbility? := none)) base
        g := (g.createEffect (.layered (.objects #[o.id]) (.copy printed) dur) (cause := some cause)).logMsg
          s!"{g.name o} becomes a copy of {g.name src}"
    | _, _ => pure ()
  | .exileAndCloakPileChosen enterTapped cause =>
    let srcIds := ids.filter fun oid => (g.findObject? oid).any (fun o => o.isOnBattlefield && !o.printed.isToken)
    if srcIds.isEmpty then
      let (g2, st') := deliverStepOutcomeOverride g stack { succeeded := false }
      g := g2; stack := st'
    else
      let g1 := g.withBatch (some cause) fun g => Id.run do
        let mut g := g
        for oid in srcIds do
          if (g.findObject? oid).isSome then
            let (g', _) := g.move oid .exile none (verb := some .exile) (actor := some ctx.controller)
              (cause := some cause) (faceDown? := some true)
            g := g'
        return g
      let pileIds : Array ObjectId :=
        srcIds.filterMap fun oid => (g1.followMovedToZone? oid (· == .exile)).map (·.id)
      if pileIds.isEmpty then
        let (g2, st') := deliverStepOutcomeOverride g1 stack { succeeded := false }
        g := g2; stack := st'
      else if pileIds.size == 1 then
        let g2 := g1.cloakIdsInOrder ctx.controller pileIds enterTapped (cause := some cause)
        let (g3, st') := deliverStepOutcomeOverride g2 stack { objects := pileIds, movedCount := pileIds.size, succeeded := true }
        g := g3; stack := st'
      else
        let g2 := g1.changes #[
          .pending (.resolveRandom (.orderInto pileIds .battlefield (some cause) (some (ctx.controller, enterTapped)))),
          .afterRandom (.continueInterpreter ctx.controller)
        ]
        g := g2.logMsg s!"{g1.playerName ctx.controller} shuffles {pileIds.size} face-down exiled cards to cloak"
  | .collectEvidenceChosen actor minMv cause =>
    if ids.isEmpty && minMv > 0 then
      let (g2, st') := deliverStepOutcomeOverride g stack { succeeded := false }
      g := g2; stack := st'
    else
      let g1 :=
        if ids.isEmpty then g
        else g.withBatch (some cause) fun g => Id.run do
          let mut g := g
          for oid in ids do
            if (g.findObject? oid).isSome then
              let (g', _) := g.move oid .exile none (verb := some .exile) (actor := some actor) (cause := some cause)
              g := g'
          return g
      let exiledIds := ids.filterMap fun oid => (g1.followMovedToZone? oid (· == .exile)).map (·.id)
      let g2 := (g1.record (GameEvent.collectedEvidence g1.turnNumber actor (some cause)))
        |>.logMsg s!"{g1.playerName actor} collects evidence {minMv}"
      let (g3, st') := deliverStepOutcomeOverride g2 stack
        { objects := exiledIds, movedCount := exiledIds.size, chosenNumber := Int.ofNat minMv, succeeded := true }
      g := g3; stack := st'
  | .onePerPlayerKeepDestroyRest chooser remainingPlayers allPoolIds kept filter? cause isSacrifice =>
    let kept' := ids.foldl (fun acc id => if acc.contains id then acc else acc.push id) kept
    let (g1, cs) := stepOnePerPlayerKeepDestroyRest g (interpEnv g ctx) ctx chooser remainingPlayers allPoolIds kept' filter? cause isSacrifice
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .onePerPlayerChooseAndMove chooser remainingPlayers allPoolIds picked dest verb mods cause =>
    let picked' := ids.foldl (fun acc id => if acc.contains id then acc else acc.push id) picked
    let (g1, cs) := stepOnePerPlayerChooseAndMove g (interpEnv g ctx) ctx chooser remainingPlayers allPoolIds picked' dest verb mods cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .auraSwapPick srcId cause =>
    match ids[0]? with
    | none =>
      let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
      g := g1; stack := st'
    | some handCardId =>
      let (g1, cs, doneOk?) := g.beginAuraSwapAttachStep ctx.controller srcId handCardId cause
      g := g1
      if !cs.isEmpty then
        stack := stack ++ cs
      else
        match doneOk? with
        | some ok =>
          let (g2, st') := deliverStepOutcomeOverride g stack { succeeded := ok }
          g := g2; stack := st'
        | none => pure ()
  | .auraSwapAttachObj srcId handCardId cause =>
    match ids[0]? with
    | none =>
      let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
      g := g1; stack := st'
    | some hostId =>
      let (g1, doneOk?) := g.executeAuraSwap ctx.controller srcId handCardId (some hostId) none cause
      match doneOk? with
      | some ok =>
        let (g2, st') := deliverStepOutcomeOverride g1 stack { succeeded := ok }
        g := g2; stack := st'
      | none =>
        g := g1
  | _ => pure ()
  return (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContObjectsChoice (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (action : InterpObjectsAction) (chosen? : Option (Array ObjectId)) :
    Game × InterpState :=
  match action with
  | .putLookedAndRest .. | .splitPilesChoose .. | .revealObjects ..
  | .exileRevealedHand .. | .extrapolateReveal .. | .sequentialPickStep ..
  | .excludeOneThenCast .. | .deliverChosenObjects .. =>
    stepInterpContObjectsRevealPile g ctx queue pc stack action chosen?
  | _ =>
    stepInterpContObjectsBoardStack g ctx queue pc stack action chosen?

@[noinline] private def stepInterpContCollectWorldsPut (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (mode : MultiPlayerCollectMode)
    (currentPlayer? : Option PlayerId) (rest : Array PlayerId)
    (chosen : Array (PlayerId × Array ObjectId)) (deliveredObjects? : Option (Array ObjectId))
    (exiledVar : VarId) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let mut allChosen := chosen
  if let some prevP := currentPlayer? then
    let picked := deliveredObjects?.getD #[]
    if g.stillInGame prevP && !picked.isEmpty then
      allChosen := allChosen.push (prevP, picked)
  let mut rem := rest
  let mut prompted := false
  while !prompted do
    let some pid := rem[0]? | break
    rem := rem.extract 1 rem.size
    if g.stillInGame pid then
      let eligible := (((g.findPlayer? pid).map (·.hand)).getD #[]).filter fun id =>
        (g.findObject? id).any (fun o => isDiscardableCard o && g.isCreature o)
      if !eligible.isEmpty then
        stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
        g := g.beginResolutionChoice pid
          (.chooseObjects {
            candidates := eligible
            prompt := "may put any number of creature cards from your hand onto the battlefield, or decline"
            policy := .range 0 eligible.size true
            defaultPick := .decline
            action := .resumeInterp
            liveZone? := some .hand
          })
          s!"{g.playerName pid} may put any number of creature cards from their hand onto the battlefield"
        prompted := true
  if !prompted then
    let allIds := allChosen.foldl (fun acc (_, ids) => acc ++ ids) #[]
    let validChosen : Array (ObjectId × PlayerId × String) := allIds.filterMap fun id =>
      match g.findObject? id with
      | some o =>
        if o.zone == .hand o.owner && isDiscardableCard o && g.isCreature o then some (id, o.owner, g.name o) else none
      | none => none
    let validIds := validChosen.map (·.1)
    let cause := interpCause g ctx
    g := g.withBatch (some cause) fun g =>
      g.putToBattlefieldLoop g.activePlayer validIds (useCardOwner := true)
    stack := stack.push (.afterMultiPlayerBatch (.worldsAfterPut exiledVar validChosen))
  return (g, stack)

@[noinline] private def stepInterpContCollectPutFromHand (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (mode : MultiPlayerCollectMode)
    (currentPlayer? : Option PlayerId) (rest : Array PlayerId)
    (chosen : Array (PlayerId × Array ObjectId)) (deliveredObjects? : Option (Array ObjectId))
    (pred : ObjectPred) (maxPer : Nat) (optional : Bool) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let mut allChosen := chosen
  let env := interpEnv g ctx
  if let some prevP := currentPlayer? then
    let picked := deliveredObjects?.getD #[]
    if g.stillInGame prevP && !picked.isEmpty then
      allChosen := allChosen.push (prevP, picked)
  let mut rem := rest
  let mut prompted := false
  while !prompted do
    let some pid := rem[0]? | break
    rem := rem.extract 1 rem.size
    if g.stillInGame pid then
      let eligible := (((g.findPlayer? pid).map (·.hand)).getD #[]).filter fun id =>
        (g.findObject? id).any fun o =>
          isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred
      if !eligible.isEmpty && maxPer > 0 then
        let hiEff := min maxPer eligible.size
        let loEff := if optional then 0 else hiEff
        stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
        g := g.beginResolutionChoice pid
          (.chooseObjects {
            candidates := eligible
            prompt :=
              if optional then s!"may put up to {hiEff} matching card(s) from your hand onto the battlefield, or decline"
              else s!"choose {loEff} matching card(s) from your hand to put onto the battlefield"
            policy := .range loEff hiEff optional
            defaultPick := if optional then .decline else .first loEff
            action := .resumeInterp
            liveZone? := some .hand
          })
          s!"{g.playerName pid} may put a card from their hand onto the battlefield"
        prompted := true
  if !prompted then
    let allIds := allChosen.foldl (fun acc (_, ids) => acc ++ ids) #[]
    let validIds := allIds.filter fun id =>
      match g.findObject? id with
      | some o =>
        o.zone == .hand o.owner && isDiscardableCard o && EvalExpr.evalObjectPred g env (.live o) pred
      | none => false
    if !validIds.isEmpty then
      let cause := interpCause g ctx
      g := g.withBatch (some cause) fun g =>
        g.putToBattlefieldLoop g.activePlayer validIds (useCardOwner := true)
  return (g, stack)

@[noinline] private def stepInterpContCollectSacrifice (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (mode : MultiPlayerCollectMode)
    (currentPlayer? : Option PlayerId) (rest : Array PlayerId)
    (chosen : Array (PlayerId × Array ObjectId)) (deliveredObjects? : Option (Array ObjectId))
    (pred : ObjectPred) (allowEmptyMsg : Bool) (createBeastFor? : Option PlayerId)
    (temptFor? : Option PlayerId) (passiveLog : Bool) (count : Nat := 1) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let mut allChosen := chosen
  let env := interpEnv g ctx
  let isDamager : Bool :=
    pred == .all #[.hasType .creature, .history (.dealtDamageThisTurn true (some (.player .you)) true)]
  let isNontoken : Bool := pred == .all #[.hasType .creature, .isToken false]
  if let some prevP := currentPlayer? then
    let picked := deliveredObjects?.getD #[]
    if g.stillInGame prevP && !picked.isEmpty then
      if isDamager then
        if let some o := picked[0]?.bind g.findObject? then
          g := g.logMsg s!"{g.playerName prevP} chooses {g.name o}"
      allChosen := allChosen.push (prevP, picked)
  let mut rem := rest
  let mut prompted := false
  let typeNoun (t : CardType) : String × String :=
    match t with
    | .creature => ("creature", "a creature")
    | .land => ("land", "a land")
    | .artifact => ("artifact", "an artifact")
    | .enchantment => ("enchantment", "an enchantment")
    | .planeswalker => ("planeswalker", "a planeswalker")
    | .battle => ("battle", "a battle")
    | _ => (t.oracleWord, s!"a {t.oracleWord}")
  let (noun, artNoun) : String × String :=
    match pred with
    | .hasType t => typeNoun t
    | .all ps =>
      if ps.contains (.hasType .creature) then ("creature", "a creature")
      else if ps.contains (.hasType .land) then ("land", "a land")
      else if ps.contains (.hasType .artifact) then ("artifact", "an artifact")
      else if ps.contains (.hasType .enchantment) then ("enchantment", "an enchantment")
      else if ps.contains (.hasType .planeswalker) then ("planeswalker", "a planeswalker")
      else ("permanent", "a permanent")
    | .any #[.hasType .creature, .hasType .planeswalker] =>
      ("creature or planeswalker", "a creature or planeswalker")
    | _ => ("permanent", "a permanent")
  while !prompted do
    let some pid := rem[0]? | break
    rem := rem.extract 1 rem.size
    if g.stillInGame pid then
      let cands : Array ObjectId :=
        if isDamager then
          ((g.creaturesControlledBy pid).filter fun o =>
            !g.cantSacrificeObject pid o (causeCtrl? := some ctx.controller) && (g.combatDamageToPlayers o.id).contains ctx.controller).map (·.id)
        else if isNontoken then
          ((g.permanentsOf pid).filter fun o =>
            !g.cantSacrificeObject pid o (causeCtrl? := some ctx.controller) && g.isCreature o && !o.printed.isToken).map (·.id)
        else if pred == .hasType .creature then
          ((g.creaturesControlledBy pid).filter fun o => !g.cantSacrificeObject pid o (causeCtrl? := some ctx.controller)).map (·.id)
        else
          ((g.permanentsOf pid).filter fun o =>
            !g.cantSacrificeObject pid o (causeCtrl? := some ctx.controller) && EvalExpr.evalObjectPred g env (.live o) pred).map (·.id)
      if cands.isEmpty then
        if allowEmptyMsg then
          g := g.logMsg (if isDamager then s!"{g.playerName pid} controls no creature that dealt combat damage this turn"
            else s!"{g.playerName pid} has no {noun} to sacrifice")
      else if h1 : isDamager = true ∧ cands.size = 1 then
        allChosen := allChosen.push (pid, #[cands[0]'(by omega)])
      else if count > 1 && cands.size ≤ count then
        allChosen := allChosen.push (pid, cands)
      else
        let need := if count == 0 then 1 else min count cands.size
        stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
        let prompt :=
          if isDamager then "choose a creature that dealt combat damage to sacrifice"
          else if isNontoken then "sacrifice a nontoken creature: choose <id>"
          else if need > 1 then s!"sacrifice {need} {noun}s"
          else s!"sacrifice {artNoun}"
        let logMsg :=
          if isDamager then s!"{g.playerName pid} chooses a creature that dealt combat damage to sacrifice"
          else if isNontoken then s!"{g.playerName pid} sacrifices a nontoken creature"
          else if need > 1 then s!"{g.playerName pid} must sacrifice {need} {noun}s"
          else if createBeastFor?.isSome then s!"{g.playerName pid} sacrifices {artNoun}"
          else s!"{g.playerName pid} must sacrifice {artNoun}"
        g := g.beginResolutionChoice pid
          (.chooseObjects {
            candidates := cands
            prompt
            policy := .range need need false
            defaultPick := .first need
            action := .resumeInterp
            acceptSacrificeAlias := true
            liveZone? := some .battlefield
            autoResolveOnSingle := isDamager
          })
          logMsg
        prompted := true
  if !prompted then
    let allIds := allChosen.foldl (fun acc (_, ids) => acc ++ ids) #[]
    let pairs := allIds.filterMap fun id =>
      match g.findObject? id with
      | some o =>
        let ctrl := (g.controllerOf o).getD o.owner
        if o.isOnBattlefield && !g.cantSacrificeObject ctrl o (causeCtrl? := some ctx.controller) then some (ctrl, id) else none
      | none => none
    let beastFor? := createBeastFor?.bind fun ctrl =>
      if g.stillInGame ctrl && pairs.any (fun (c, _) => c == ctrl) then some ctrl
      else none
    if !pairs.isEmpty then
      let preBf := g.battlefield
      let cause? :=
        if ctx.oneShotEffectId.raw > 0 || ctx.sourceId.isSome then some (interpCause g ctx)
        else none
      g := g.withBatch cause? fun g =>
        g.sacrificePermanentsLoop pairs (preBattlefield := some preBf)
          (cause := cause?) (createBeastFor := beastFor?) (passiveLog := passiveLog)
    if let some ctrl := temptFor? then
      stack := stack.push (.afterMultiPlayerBatch (.temptRing ctrl))
  return (g, stack)

@[noinline] private def stepInterpContCollectReturnExtreme (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (mode : MultiPlayerCollectMode)
    (currentPlayer? : Option PlayerId) (rest : Array PlayerId)
    (chosen : Array (PlayerId × Array ObjectId)) (deliveredObjects? : Option (Array ObjectId))
    (pred : ObjectPred) (isMax : Bool) (metric : ObjectMetric) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let mut allChosen := chosen
  let env := interpEnv g ctx
  if let some prevP := currentPlayer? then
    let picked := deliveredObjects?.getD #[]
    if g.stillInGame prevP && !picked.isEmpty then
      if let some o := picked[0]?.bind g.findObject? then
        g := g.logMsg s!"{g.playerName prevP} chooses {g.name o}"
      allChosen := allChosen.push (prevP, picked)
  let mut rem := rest
  let mut prompted := false
  while !prompted do
    let some pid := rem[0]? | break
    rem := rem.extract 1 rem.size
    if g.stillInGame pid then
      let pool := (g.permanentsOf pid).filter fun o => EvalExpr.evalObjectPred g env (.live o) pred
      let cands := (filterExtremeMetric g pool isMax metric).map (·.id)
      if h1 : cands.size = 1 then
        let cid := cands[0]'(by omega)
        if let some o := g.findObject? cid then
          g := g.logMsg s!"{g.playerName pid} chooses {g.name o}"
        allChosen := allChosen.push (pid, #[cid])
      else if cands.size > 1 then
        stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
        g := g.beginResolutionChoice pid
          (.chooseObjects {
            candidates := cands
            prompt := "choose a permanent to return to its owner's hand"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName pid} chooses a permanent to return to its owner's hand"
        prompted := true
  if !prompted then
    let pairs : Array (PlayerId × ObjectId) := allChosen.foldl (fun acc (pid, ids) =>
      ids.foldl (fun a id => a.push (pid, id)) acc) #[]
    let livePairs := pairs.filter fun (_, id) =>
      (g.findObject? id).any (·.isOnBattlefield)
    if !livePairs.isEmpty then
      let cause := interpCause g ctx
      let preBf := g.battlefield
      g := g.withBatch (some cause) fun g =>
        livePairs.foldl (fun g (pid, id) =>
          match g.findObject? id with
          | some o =>
            if o.isOnBattlefield then
              let (g', _) := g.move o.id (.hand o.owner) none (verb := some .returnToHand)
                (actor := some pid) (cause := some cause) (preBattlefield := some preBf)
              g'.logMsg s!"{g.name o} is returned to its owner's hand"
            else g
          | none => g) g
  return (g, stack)

@[noinline] private def stepInterpContCollectDiscard (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (mode : MultiPlayerCollectMode)
    (currentPlayer? : Option PlayerId) (rest : Array PlayerId)
    (chosen : Array (PlayerId × Array ObjectId)) (deliveredObjects? : Option (Array ObjectId))
    (lo hi : Nat) (afterBatch? : Option (Nat × ObjectPred × Instruction × Option VarId))
    (objs? : Option ObjectExpr) (filter? : Option ObjectPred)
    (extremeMetric? : Option (Bool × ObjectMetric)) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let mut allChosen := chosen
  let env := interpEnv g ctx
  if let some prevP := currentPlayer? then
    let picked := deliveredObjects?.getD #[]
    if g.stillInGame prevP then
      allChosen := allChosen.push (prevP, picked)
  let mut rem := rest
  let mut prompted := false
  while !prompted do
    let some pid := rem[0]? | break
    rem := rem.extract 1 rem.size
    if g.stillInGame pid then
      let handObjs : Array GameObject :=
        match objs? with
        | some oe =>
          (resolveLiveObjects g env oe).filter fun o => o.zone == .hand pid && isDiscardableCard o
        | none =>
          (g.discardableHandIds pid).filterMap g.findObject?
      let handObjs :=
        match filter? with
        | some fp => handObjs.filter fun o => EvalExpr.evalObjectPred g env (.live o) fp
        | none => handObjs
      let handObjs :=
        match extremeMetric? with
        | some (wantMax, metric) => filterExtremeMetric g handObjs wantMax metric
        | none => handObjs
      let hand := handObjs.map (·.id)
      if hi == 0 || hand.isEmpty then
        if hand.isEmpty then
          g := g.logMsg s!"{g.playerName pid} has no cards to discard"
        allChosen := allChosen.push (pid, #[])
      else if hand.size ≤ lo then
        allChosen := allChosen.push (pid, hand)
      else
        let hiEff := min hi hand.size
        let canDecline := lo == 0
        let prompt :=
          if canDecline then s!"may discard up to {hiEff} card(s), or decline"
          else if lo == hiEff then s!"discard {lo} cards"
          else s!"discard {lo} to {hiEff} card(s)"
        let logMsg :=
          if canDecline then s!"{g.playerName pid} may discard up to {hiEff} card(s)"
          else if lo == hiEff then s!"{g.playerName pid} discards {lo} cards"
          else s!"{g.playerName pid} chooses {lo} to {hiEff} card(s) to discard"
        stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
        g := g.beginResolutionChoice pid
          (.chooseObjects {
            candidates := hand
            prompt
            policy := .range lo hiEff canDecline
            defaultPick := if lo > 0 then .last lo else .decline
            action := .resumeInterp
            acceptDiscardAlias := true
            liveZone? := some .hand
            autoResolveOnSingle := lo > 0 && lo == hiEff
          })
          logMsg
        prompted := true
  if !prompted then
    let livingChosen := allChosen.filter (fun (pid, _) => g.stillInGame pid)
    let oppIds := livingChosen.map Prod.fst
    let pairs := livingChosen.foldl (fun acc (pid, ids) =>
      acc ++ ids.map (fun id => (pid, id))) #[]
    let startIdx := g.events.size
    let cause := interpCause g ctx
    if !pairs.isEmpty then
      g := g.withBatch (some cause) fun g =>
        g.discardMultiHandIdsLoop pairs (logEach := true) (cause := some cause)
    if let some (minMatch, matchPred, follow, loopVar?) := afterBatch? then
      stack := stack.push (.afterMultiPlayerBatch (.afterCollectDiscard oppIds startIdx minMatch matchPred follow loopVar?))
  return (g, stack)

@[noinline] private def stepInterpContCollectMayWheel (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (mode : MultiPlayerCollectMode)
    (currentPlayer? : Option PlayerId) (rest : Array PlayerId)
    (chosen : Array (PlayerId × Array ObjectId)) (deliveredBool? : Option Bool)
    (drawCount : Nat) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let mut allChosen := chosen
  if let some prevP := currentPlayer? then
    if deliveredBool? == some true then
      allChosen := allChosen.push (prevP, #[])
    else if g.stillInGame prevP then
      g := g.logMsg s!"{g.playerName prevP} keeps their hand"
  let mut rem := rest
  let mut prompted := false
  while !prompted do
    let some pid := rem[0]? | break
    rem := rem.extract 1 rem.size
    if g.stillInGame pid then
      stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
      g := g.beginResolutionChoice pid
        (.chooseBool s!"may discard your hand and draw {drawCount} cards (accept), or decline"
          (defaultAns := .decline))
        s!"{g.playerName pid} may discard their hand and draw {drawCount} cards"
      prompted := true
  if !prompted then
    let acceptedLiving := (allChosen.map Prod.fst).filter g.stillInGame
    if !acceptedLiving.isEmpty then
      let pairs := acceptedLiving.foldl (fun acc q =>
        acc ++ ((g.discardableHandIds q).map (fun id => (q, id)))) #[]
      if !pairs.isEmpty then
        let cause := interpCause g ctx
        g := g.withBatch (some cause) fun g =>
          g.discardMultiHandIdsLoop pairs (logEach := true) (cause := some cause)
      stack := stack.push (.afterMultiPlayerBatch (.wheelDraws drawCount acceptedLiving))
  return (g, stack)

@[noinline] private def stepInterpContCollectSearchLibrary (g : Game) (ctx : InterpCtx)
    (stack : Array InterpCont) (mode : MultiPlayerCollectMode)
    (currentPlayer? : Option PlayerId) (rest : Array PlayerId)
    (chosen : Array (PlayerId × Array ObjectId)) (deliveredObjects? : Option (Array ObjectId))
    (counts : Array (PlayerId × Nat)) (filter : ObjectPred)
    (tapped shuffle : Bool) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut stack := stack
  let mut allChosen := chosen
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  let isBasicLand := filter == .all #[.hasSupertype .basic, .hasType .land]
  let noun := if isBasicLand then "basic land card" else "card"
  if let some prevP := currentPlayer? then
    let picked := deliveredObjects?.getD #[]
    if g.stillInGame prevP then
      let libIds := picked.filter fun id => (g.findObject? id).any (·.zone == .library prevP)
      g := g.record (GameEvent.searched g.turnNumber prevP prevP libIds (cause := some cause))
      if libIds.isEmpty then
        g := g.logMsg s!"{g.playerName prevP} chooses not to find a {noun}"
      allChosen := allChosen.push (prevP, libIds)
  let mut rem := rest
  let mut prompted := false
  while !prompted do
    let some pid := rem[0]? | break
    rem := rem.extract 1 rem.size
    if g.stillInGame pid then
      if let some pl := g.findPlayer? pid then
        let maxCount := (counts.find? (fun (q, _) => q == pid)).map Prod.snd |>.getD 1
        let pEnv : EvalEnv := { env with controller := pid }
        let eligible :=
          if maxCount == 0 then #[]
          else pl.library.filter fun id =>
            (g.findObject? id).any fun o =>
              isDiscardableCard o && EvalExpr.evalObjectPred g pEnv (.live o) filter
        let kind :=
          if isBasicLand then
            if maxCount == 1 then "a basic land card" else s!"up to {maxCount} basic land cards"
          else
            if maxCount == 1 then "a card" else s!"up to {maxCount} cards"
        if eligible.isEmpty && pl.library.isEmpty then
          g := g.record (GameEvent.searched g.turnNumber pid pid #[] (cause := some cause))
          g := g.logMsg s!"{pl.name} finds no {noun}"
          allChosen := allChosen.push (pid, #[])
        else
          let oppCtrl? := g.searchControllerOverride? pid
          let searchChooser := oppCtrl?.getD pid
          stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
          g := g.beginResolutionChoice searchChooser
            (.chooseObjects {
              candidates := eligible
              prompt := s!"search for {kind}"
              policy := .range 0 maxCount true
              defaultPick := .first maxCount
              action := .resumeInterp
              searchDisplay? := some {
                kind, zones := #[.library], shufflesLibrary := shuffle,
                tappedThenHand := false, distinctNames := false
              }
            })
            (if oppCtrl?.isSome then
               s!"{g.playerName searchChooser} controls {pl.name} while searching for {kind}"
             else s!"{pl.name} searches for {kind}")
          prompted := true
  if !prompted then
    let livingChosen := allChosen.filter (fun (pid, _) => g.stillInGame pid)
    let searchers := livingChosen.map Prod.fst
    let mut putIds : Array ObjectId := #[]
    let mut exileGroups : Array (PlayerId × Array ObjectId × PlayerId × Bool) := #[]
    for (pid, ids) in livingChosen do
      let validIds := ids.filter fun id => (g.findObject? id).any (·.zone == .library pid)
      if !validIds.isEmpty then
        let oppCtrl? := g.searchControllerOverride? pid
        match g.exileFoundWhileSearchingController? pid oppCtrl? with
        | some (oppCtrl, anyColor) =>
          exileGroups := exileGroups.push (pid, validIds, oppCtrl, anyColor)
        | none =>
          putIds := putIds ++ validIds
    if shuffle && !searchers.isEmpty then
      stack := stack.push (.afterMultiPlayerBatch (.shufflePlayers searchers))
    if !exileGroups.isEmpty || !putIds.isEmpty then
      g := g.withBatch (some cause) fun g => Id.run do
        let mut g := g
        for (pid, ids, oppCtrl, anyColor) in exileGroups do
          for cid in ids do
            let cName := ((g.findObject? cid).map g.name).getD "card"
            let (g1, _) := g.move cid .exile none (verb := some .exile) (actor := some pid)
              (cause := some cause)
            g := g1
            if let some exiledObj := g.followMovedToZone? cid (· == .exile) then
              let perm : PlayPermission := {
                player := oppCtrl
                whileExiled := true
                anyMana := anyColor
                landsAllowed := true
              }
              g := (g.createEffect (.playPermission exiledObj.id perm) (cause := some cause)).logMsg
                s!"{g.playerName oppCtrl} exiles {cName} and may play it for as long as it remains exiled"
        if !putIds.isEmpty then
          g := g.enterBattlefieldBatch g.activePlayer putIds
            (useCardOwner := true) (tapped := tapped)
            (entryLog := if tapped then .entersTapped else .enters)
            (cause := some cause) (pauseOnAnyPending := true)
        return g
  return (g, stack)

@[noinline] private def stepInterpContMultiPlayerBatch (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (kind : MultiPlayerAfterBatch) : Game × InterpState := Id.run do
  let mut g := g
  let mut queue := queue
  let mut pc := pc
  let mut stack := stack
  match kind with
  | .worldsAfterPut exiledVar validChosen =>
    for (cid, owner, name) in validChosen do
      if (g.followMovedToZone? cid (· == .battlefield)).isSome then
        g := g.logMsg s!"{g.playerName owner} puts {name} onto the battlefield"
    let exiled := (g.currentStepEnv.find? (·.1 == exiledVar)).map (·.2.objects) |>.getD #[]
    let stillExiled := exiled.filter fun id => (g.findObject? id).any (·.zone == .exile)
    let stillCards := (stillExiled.filter fun id =>
      (g.findObject? id).any fun o => !o.printed.isToken && !o.isCopy).size
    g := g.change (.bindStepOutcome exiledVar {
      objects := stillExiled, movedCount := stillExiled.size
      movedCardsCount? := some stillCards, succeeded := !stillExiled.isEmpty })
  | .afterCollectDiscard opps startIdx minMatch matchPred follow loopVar? =>
    let env := interpEnv g ctx
    let matchedBy (opp : PlayerId) : Nat :=
      (g.events.extract startIdx g.events.size).foldl (fun acc e =>
        match e.change with
        | .rules (.zone (.moved _ after (.hand q) toZone .discard _ _ _)) =>
          if q == opp && toZone != .hand q && isPublicZone toZone &&
              !after.faceDown && EvalExpr.evalObjectPred g env (.lki after) matchPred then
            acc + 1
          else acc
        | _ => acc) 0
    let shortOpps := opps.filter (fun opp => g.stillInGame opp && matchedBy opp < minMatch)
    let shortCount := shortOpps.size
    if shortCount > 0 then
      match follow, loopVar? with
      | .player (.drawCards who (.const k)), _ =>
        queue := #[.player (.drawCards who (.const (k * Int.ofNat shortCount)))]; pc := 0
      | .life (.lose (.stepPlayers v) amtExpr), some vLoop =>
        if v == vLoop then
          let n := (EvalExpr.evalValue g env amtExpr).toNat
          if n > 0 then
            let cause := interpCause g ctx
            g := g.withBatch (some cause) fun g =>
              shortOpps.foldl (fun g opp =>
                if g.stillInGame opp then g.loseLife opp n (cause := some cause) else g) g
        else
          stack := stack.push (.forEachPlayerRest vLoop shortOpps follow)
      | _, some vLoop =>
        stack := stack.push (.forEachPlayerRest vLoop shortOpps follow)
      | _, none =>
        if shortCount > 1 then
          stack := stack.push (.repeatRest (shortCount - 1) follow)
        queue := #[follow]; pc := 0
  | .wheelDraws drawCount remainingPlayers =>
    let living := remainingPlayers.filter g.stillInGame
    if let some q := living[0]? then
      let more := living.extract 1 living.size
      if !more.isEmpty then
        stack := stack.push (.afterMultiPlayerBatch (.wheelDraws drawCount more))
      if drawCount > 0 then
        g := g.draw q drawCount
  | .shuffleThenWheelDraws drawCount remainingShuffle allDrawing =>
    let living := remainingShuffle.filter g.stillInGame
    if let some q := living[0]? then
      let more := living.extract 1 living.size
      stack := stack.push (.afterMultiPlayerBatch (.shuffleThenWheelDraws drawCount more allDrawing))
      g := g.shuffleThen q .none
    else
      let drawing := allDrawing.filter g.stillInGame
      if !drawing.isEmpty then
        stack := stack.push (.afterMultiPlayerBatch (.wheelDraws drawCount drawing))
  | .temptRing ctrl =>
    if g.stillInGame ctrl then
      g := g.temptWithTheRing ctrl
  | .shufflePlayers remainingPlayers =>
    let living := remainingPlayers.filter g.stillInGame
    if let some q := living[0]? then
      let more := living.extract 1 living.size
      if !more.isEmpty then
        stack := stack.push (.afterMultiPlayerBatch (.shufflePlayers more))
      g := g.shuffleThen q .none
  return (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContLoopSimple (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState := Id.run do
  let mut g := g
  let mut stack := stack
  match cont with
  | .afterSheHulkDamage p startIdx sourceId =>
    if g.damageDealtSince startIdx > 0 then
      g := g.record (GameEvent.sheHulkDealtDamage g.turnNumber p)
      if let some sid := sourceId then
        g := g.record (GameEvent.optionalOnceActed g.turnNumber p sid)
      g := g.logMsg "The Sensational She-Hulk deals damage (only once each turn)"
  | .afterPutToBattlefield fromId fromGyOrExile mods cause skipFinish =>
    if skipFinish then
      if let some o := g.followMovedToZone? fromId (· == .battlefield) then
        let env := interpEnv g ctx
        let g0 := applyEnterModsToMoved g env ctx o.id mods cause
        let (g1, cont?) := maybePromptTransformEntered g0 ctx o.id mods cause
        g := g1
        if let some cont := cont? then
          stack := stack.push cont
    else
      let env := interpEnv g ctx
      let (g1, cont?) := finishPutToBattlefield g env ctx fromId fromGyOrExile mods cause
      g := g1
      if let some cont := cont? then
        stack := stack.push cont
  | .afterExileReturnBriefly dstP fromId cardName returnable cause tapped mods =>
    g := finishExileReturnBriefly g ctx dstP fromId cardName returnable cause tapped mods
  | .afterReturnTappedEndStepExile dstP fromId cardName cause tapped mods =>
    g := finishReturnTappedEndStepExile g ctx dstP fromId cardName cause tapped mods
  | .logIfCountersIncreased targetId before msg =>
    if let some o := g.findObject? targetId then
      if o.status.counters.any (fun (k, c) => c > before.count k) then
        g := g.logMsg msg
  | .exploreAfterLandMove controller cardId destOwner cardName =>
    if (g.followMovedToZone? cardId (· == .hand destOwner)).isSome then
      let destDesc :=
        if destOwner == controller then "their hand"
        else s!"{g.playerName destOwner}'s hand"
      g := g.logMsg s!"{g.playerName controller} explores and puts {cardName} into {destDesc}"
  | .exploreOfferGraveyard controller cardId cause? =>
    g := g.offerExploreMayGraveyard controller cardId (cause := cause?)
  | .afterExploreLoop cur? pool cause baseTimes =>
    let (g1, cs) := execExploreLoopStep g ctx cur? pool cause baseTimes
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterAddManaLoop remainingPids out mp cause =>
    let (g1, cs) := execAddManaLoop g ctx remainingPids out mp cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterConniveLoop remaining count =>
    let (g1, cs) := execConniveLoopStep g remaining count
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterAmassLoop remainingPids subtype n cause =>
    let (g1, cs) := execAmassLoopStep g remainingPids subtype n cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterBlightLoop remainingPids n cause blightedIds =>
    let (g1, ov?, cs) := g.stepBlightPlayers remainingPids n cause blightedIds
    g := g1
    if let some ov := ov? then
      let (g2, st') := deliverStepOutcomeOverride g stack ov
      g := g2; stack := st'
    if !cs.isEmpty then stack := stack ++ cs
  | .afterScryLoop remainingPids n =>
    let (g1, cs) := execScryLoopStep g remainingPids n
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterSurveilLoop remainingPids n =>
    let (g1, cs) := execSurveilLoopStep g remainingPids n
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterFatesealLoop remainingPids n =>
    let (g1, cs) := execFatesealLoopStep g remainingPids n
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterProliferateLoop remainingPids times =>
    let (g1, cs) := execProliferateLoopStep g remainingPids times
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterTimeTravelLoop remainingPids times =>
    let (g1, cs) := execTimeTravelLoopStep g remainingPids times
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterDiscoverPlayersLoop remainingPids maxMv cause =>
    let (g1, ov?, cs) := execDiscoverPlayersLoopStep g remainingPids maxMv cause
    g := g1
    if let some ov := ov? then
      let (g2, st') := deliverStepOutcomeOverride g stack ov (appendObjects := true)
      g := g2; stack := st'
    if !cs.isEmpty then stack := stack ++ cs
  | .afterFlipCoinLoop remainingPids onWin onLose cause count uncalled =>
    let (g1, cs) := execFlipCoinLoopStep g remainingPids onWin onLose cause count uncalled
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterRollDieLoop remainingPids sides cause count =>
    let (g1, cs) := execRollDieLoopStep g remainingPids sides cause count
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterCounterStackMatchingLoop remainingIds exileInstead ifPermCastFree pred cause exilePermanentOnly =>
    let (g1, cs) := execCounterStackMatchingLoopStep g ctx remainingIds exileInstead ifPermCastFree pred cause exilePermanentOnly
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterConjureLoop remainingPids cards dest tapped extraCounters attachHost? attachPl? shuffleAfter cause =>
    let env := interpEnv g ctx
    let (g1, cs) := execConjureLoopStep g env remainingPids cards dest tapped extraCounters attachHost? attachPl? shuffleAfter cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterPopulateLoop remainingPids cause =>
    let (g1, cs) := execPopulateLoopStep g ctx remainingPids cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterCumulativeUpkeepAgeCounter permId unitCost _cause =>
    let (g1, cs) := execCumulativeUpkeepAfterAgeCounter g permId unitCost
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterDiscardHandBatch pids delta startEventIdx cause =>
    let (g1, cs) := finishDiscardHandThenDrawDelta g pids delta startEventIdx cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | .afterDiscardHandDrawLoop remaining cause =>
    let (g1, cs) := execDiscardHandDrawLoopStep g remaining cause
    g := g1
    if !cs.isEmpty then stack := stack ++ cs
  | _ => pure ()
  return (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContLoopMoveFlicker (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState := Id.run do
  let mut g := g
  let mut stack := stack
  match cont with
  | .afterRevealUntil p rest shuffle dackTargets cause restPlacement? =>
    if !dackTargets.isEmpty then
      g := applyDackOnHits g p dackTargets cause
    match restPlacement? with
    | some rp =>
      if g.stillInGame p then
        g := g.finishInspectLibraryRest p rp rest cause
    | none =>
      g := g.restBottomCards p rest shuffle (cause := some cause)
  | .afterDistinctSearchMove p remainingIds cause =>
    g := distinctSearchMoveStep g ctx p remainingIds cause
  | .afterTokensEnter startEventIdx p mods cause =>
    let env := interpEnv g ctx
    g := applyAfterTokensEnter g env ctx startEventIdx p mods cause
  | .afterCreateTokensLoop remPids n spec mods extraCounters copyEnv cause =>
    let env := interpEnv g ctx
    let (g1, conts) := execCreateTokensLoop g env ctx remPids n spec mods extraCounters copyEnv cause
    g := g1
    if !conts.isEmpty then
      stack := stack ++ conts
  | .afterMoveLoop remainingIds dest verb mods cause discardChooser? suppressShuffle =>
    let env := interpEnv g ctx
    let (g1, cs) :=
      if g.currentBatch.isSome then
        execMoveLoopStep g env ctx remainingIds dest verb mods cause discardChooser? suppressShuffle
      else
        g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx remainingIds dest verb mods cause discardChooser? suppressShuffle
    g := g1
    if !cs.isEmpty then
      stack := stack ++ cs
  | .afterDamageBatch remaining srcName srcSnap? startEventIdx cause
      oppOnlyCtrl? logIllegalSlot trackExcess accumExcess pendingExcess? =>
    let (g1, ex, paused) := dealDamageBatchStep g ctx remaining srcName srcSnap? startEventIdx cause
      oppOnlyCtrl? logIllegalSlot trackExcess accumExcess pendingExcess?
    g := g1
    if !paused && trackExcess && ex > 0 then
      let (g2, st') := deliverStepOutcomeOverride g stack { excessDamage := ex }
      g := g2; stack := st'
  | .afterCounterOpLoop remainingIds mode cause distributeShares? =>
    let (g1, cs) :=
      if g.currentBatch.isSome then
        execCounterOpStep g ctx remainingIds mode cause distributeShares?
      else
        g.withBatchReturn (some cause) fun g =>
          execCounterOpStep g ctx remainingIds mode cause distributeShares?
    g := g1
    if !cs.isEmpty then
      stack := stack ++ cs
  | .afterMoveCountersPut targetId remainingCounters cause =>
    if g.currentBatch.isSome then
      g := putMovedCountersStep g ctx targetId remainingCounters cause
    else
      g := g.withBatch (some cause) fun g =>
        putMovedCountersStep g ctx targetId remainingCounters cause
  | .afterCopyCountersFromBag targetId remainingCounters dstBefore logMsg cause =>
    if g.currentBatch.isSome then
      g := copyCountersFromBagStep g ctx targetId remainingCounters dstBefore logMsg cause
    else
      g := g.withBatch (some cause) fun g =>
        copyCountersFromBagStep g ctx targetId remainingCounters dstBefore logMsg cause
  | .afterCopyMissingKeywords targetId otherId startSpecIdx cause =>
    if g.currentBatch.isSome then
      g := copyMissingKeywordsStep g ctx targetId otherId startSpecIdx cause
    else
      g := g.withBatch (some cause) fun g =>
        copyMissingKeywordsStep g ctx targetId otherId startSpecIdx cause
  | .afterCopyAndCastExileLoop remainingIds exiledIds gp cause pendingFrom? =>
    let (g1, _) :=
      if g.currentBatch.isSome then
        execCopyAndCastExileOnly g ctx remainingIds exiledIds gp cause pendingFrom?
      else
        g.withBatchReturn (some cause) fun g =>
          execCopyAndCastExileOnly g ctx remainingIds exiledIds gp cause pendingFrom?
    g := g1
  | .afterCopyAndCastCopies origIds gp cause =>
    let env := interpEnv g ctx
    let exiledIds := origIds.foldl (fun acc oid =>
      acc ++ (g.followMovedAllToZone oid (· == .exile)).map (·.id)) #[]
    g := finishCopyAndCastCopies g env ctx exiledIds gp cause
  | .afterExileImmediateReturn dstP fromId tapped mods exileAtEndStep cause =>
    g := finishExileImmediateReturn g ctx dstP fromId tapped mods exileAtEndStep cause
  | .afterReturnImmediate fromId mods exileAtEndStep cause =>
    g := finishReturnImmediate g ctx fromId mods exileAtEndStep cause
  | .afterImmediateFlickerExileLoop rem allItems mods exileAtEndStep briefLog cause =>
    if g.currentBatch.isSome then
      g := execImmediateFlickerExileLoop g ctx rem allItems mods exileAtEndStep briefLog cause
    else
      g := g.withBatch (some cause) fun g =>
        execImmediateFlickerExileLoop g ctx rem allItems mods exileAtEndStep briefLog cause
  | .afterImmediateFlickerStartReturn allItems mods exileAtEndStep briefLog cause =>
    let (g1, conts) := startImmediateFlickerReturnBatch g ctx allItems mods exileAtEndStep briefLog cause
    g := g1
    if !conts.isEmpty then
      stack := stack ++ conts
  | .afterImmediateFlickerReturnLoop rem allReturn mods exileAtEndStep briefLog cause preBf =>
    if g.currentBatch.isSome then
      g := execImmediateFlickerReturnLoop g ctx rem allReturn mods exileAtEndStep briefLog cause preBf
    else
      g := g.withBatch (some cause) fun g =>
        execImmediateFlickerReturnLoop g ctx rem allReturn mods exileAtEndStep briefLog cause preBf
  | .afterImmediateFlickerPostReturn returned mods exileAtEndStep briefLog cause =>
    g := finishImmediateFlickerPostReturn g ctx returned mods exileAtEndStep briefLog cause
  | .afterRevealUntilExileLoop p remPids matchPred limit hits missed done action rest chooser? cause pendingTop? =>
    let (g1, ov?, conts) :=
      execRevealUntilExileLoop g ctx p remPids matchPred limit hits missed done action rest chooser? cause pendingTop?
    g := g1
    if let some ov := ov? then
      let (g2, st') := deliverStepOutcomeOverride g stack ov
      g := g2; stack := st'
    if !conts.isEmpty then
      stack := stack ++ conts
  | .afterInspectBattlefieldMove startEventIdx =>
    let placedIds : Array ObjectId := (g.events.extract startEventIdx g.events.size).filterMap fun e =>
      match e.change with
      | .rules (.zone (.moved _ after _ .battlefield ..)) => after.id
      | _ => none
    let ov : StepOutcome := {
      objects := placedIds
      movedCount := placedIds.size
      succeeded := !placedIds.isEmpty
    }
    let (g2, st') := deliverStepOutcomeOverride g stack ov
    g := g2; stack := st'
  | .afterExileMove fromId cardName mods cause =>
    let env := interpEnv g ctx
    g := finishExileMove g env ctx fromId cardName mods cause
  | .afterExileCastNow origIds gp cause =>
    let env := interpEnv g ctx
    let exiledCards := origIds.foldl (fun acc oid =>
      acc ++ g.followMovedAllToZone oid (· == .exile)) #[]
    g := offerResolutionCastOrPlay g env ctx exiledCards gp cause
  | .afterLibraryTopBottom oid whose topPos verb mods cause chosenIdx? =>
    if let some o := g.findObject? oid then
      if !o.status.phasedOut then
        let env := interpEnv g ctx
        let pos := if chosenIdx?.getD 0 == 0 then topPos else .bottom
        g := g.withBatch (some cause) fun g =>
          match g.findObject? o.id with
          | some cur => finishLibraryPlacement g env cur whose pos verb mods cause
          | none => g
  | .afterMayTransform oid cause answer? =>
    if answer?.getD false then
      if let some o := g.findObject? oid then
        if o.isOnBattlefield then
          g := g.transformPermanent ctx.controller (some o.id) (cause := some cause)
  | .afterAssimilateLoop remainingIds linkToSource cause pendingFrom? =>
    if g.currentBatch.isSome then
      g := execAssimilateObjectsStep g ctx remainingIds linkToSource cause pendingFrom?
    else
      g := g.withBatch (some cause) fun g =>
        execAssimilateObjectsStep g ctx remainingIds linkToSource cause pendingFrom?
  | _ => pure ()
  return (g, { ctx, queue, pc, stack })

@[noinline] private def execRepeatPayLifeTokenBatch (g : Game) (spec : TokenSpec)
    (entries : Array (PlayerId × Nat)) (cause : EventCause) (resetRecent : Bool) :
    Game × Array InterpCont :=
  let (g1, remConts) := g.withBatchCoreReturn (some cause) fun gB => Id.run do
    let mut gCur := if resetRecent then gB.change (.recentTokenIds #[]) else gB
    for i in [0:entries.size] do
      if let some (p, cnt) := entries[i]? then
        if gCur.stillInGame p && cnt > 0 then
          gCur := gCur.createKindTokens p spec cnt (resetRecent := false) (cause := some cause)
          if gCur.sbaPaused || gCur.pending != .none then
            let rem := entries.extract (i + 1) entries.size
            let cs : Array InterpCont :=
              if rem.isEmpty then #[] else #[.afterRepeatPayLifeTokens spec rem cause]
            return (gCur, cs)
    return (gCur, #[])
  (g1.flushQueuedLinkedExile, remConts)

@[noinline] private def stepInterpRepeatPayLife (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState :=
  let addPaid (arr : Array (PlayerId × Nat)) (p : PlayerId) (amt : Nat) : Array (PlayerId × Nat) :=
    if arr.any (·.1 == p) then
      arr.map fun (q, prev) => if q == p then (q, prev + amt) else (q, prev)
    else
      arr.push (p, amt)
  let pushFrame (f : InterpCont) : InterpState := { ctx, queue, pc, stack := stack.push f }
  match cont with
  | .repeatPayLifeTokensRound spec order idx paidThisRound totals cause chosenAmount? =>
    match chosenAmount? with
    | some amt =>
      let (gNext, paidNow, totals') : Game × Bool × Array (PlayerId × Nat) :=
        match order[idx]? with
        | none => (g, paidThisRound, totals)
        | some p =>
          if amt > 0 && g.stillInGame p && g.canPayLife p amt then
            match g.payLifeCost p amt (forObject := ctx.sourceId) (cause := some cause) with
            | .ok g1 => (g1, true, addPaid totals p amt)
            | .error _ => (g, paidThisRound, totals)
          else if g.stillInGame p then
            (g.logMsg s!"{g.playerName p} pays 0 life", paidThisRound, totals)
          else (g, paidThisRound, totals)
      (gNext, pushFrame (.repeatPayLifeTokensRound spec order (idx + 1) paidNow totals' cause none))
    | none =>
      if idx ≥ order.size then
        if paidThisRound then
          (g, pushFrame (.repeatPayLifeTokensRound spec order 0 false totals cause none))
        else
          let nonzero := totals.filter fun (p, cnt) => cnt > 0 && g.stillInGame p
          if nonzero.isEmpty then
            (g, { ctx, queue, pc, stack })
          else
            let (g1, remConts) := execRepeatPayLifeTokenBatch g spec nonzero cause true
            (g1, { ctx, queue, pc, stack := stack ++ remConts })
      else
        match order[idx]? with
        | none =>
          (g, pushFrame (.repeatPayLifeTokensRound spec order (idx + 1) paidThisRound totals cause none))
        | some p =>
          if !g.stillInGame p then
            (g, pushFrame (.repeatPayLifeTokensRound spec order (idx + 1) paidThisRound totals cause none))
          else
            let maxLife : Nat :=
              if g.playerCantLoseLife p then 0
              else
                let life := ((g.findPlayer? p).map (·.life)).getD 0
                if life > 0 then life.toNat else 0
            if maxLife == 0 then
              (g.logMsg s!"{g.playerName p} pays 0 life",
                pushFrame (.repeatPayLifeTokensRound spec order (idx + 1) paidThisRound totals cause none))
            else
              let g1 := g.beginResolutionChoice p
                (.chooseOption (.payLifeAmount maxLife s!"may pay any amount of life (0 to {maxLife})"))
                s!"{g.playerName p} may pay any amount of life"
              (g1, pushFrame (.repeatPayLifeTokensRound spec order idx paidThisRound totals cause none))
  | .afterRepeatPayLifeTokens spec remaining cause =>
    let nonzero := remaining.filter fun (p, cnt) => cnt > 0 && g.stillInGame p
    if nonzero.isEmpty then (g, { ctx, queue, pc, stack })
    else
      let (g1, remConts) := execRepeatPayLifeTokenBatch g spec nonzero cause false
      (g1, { ctx, queue, pc, stack := stack ++ remConts })
  | .temptingOfferTokensStep n spec mods extraCounters copyEnv opps idx accepted cause answer? drawCards =>
    match answer? with
    | some ans =>
      let (gNext, accepted') : Game × Array PlayerId :=
        match opps[idx]? with
        | some opp =>
          if g.stillInGame opp then
            if ans then
              (g.logMsg s!"{g.playerName opp} accepts the tempting offer", accepted.push opp)
            else
              (g.logMsg s!"{g.playerName opp} declines the tempting offer", accepted)
          else (g, accepted)
        | none => (g, accepted)
      (gNext, pushFrame (.temptingOfferTokensStep n spec mods extraCounters copyEnv opps (idx + 1) accepted' cause none drawCards))
    | none =>
      if idx ≥ opps.size then
        let liveAccepted := accepted.filter g.stillInGame
        if liveAccepted.isEmpty then
          (g, { ctx, queue, pc, stack })
        else
          let env := interpEnv g ctx
          if drawCards > 0 then
            -- BLC ruling 9503: each accepting opponent draws & creates simultaneously (tokens in
            -- one batch), then the controller repeats the ENTIRE "(draw, create)" effect once per
            -- accepting opponent as separate draw + create steps (never coalescing into one multi-card draw).
            let bonusConts : Array InterpCont :=
              if !g.stillInGame ctx.controller then #[]
              else Id.run do
                let mut cs : Array InterpCont := #[]
                for _ in [0:liveAccepted.size] do
                  if n > 0 then
                    cs := cs.push (.afterCreateTokensLoop #[ctx.controller] n spec mods extraCounters copyEnv cause)
                  cs := cs.push (.ext (.temptingOfferDrawLoop #[(ctx.controller, drawCards)] cause))
                return cs
            let oppTokConts : Array InterpCont :=
              if n > 0 then
                #[.ext (.temptingOfferOppTokensBatch liveAccepted n spec mods extraCounters copyEnv cause)]
              else #[]
            let oppDrawConts : Array InterpCont :=
              #[.ext (.temptingOfferDrawLoop (liveAccepted.map (·, drawCards)) cause)]
            (g, { ctx, queue, pc, stack := stack ++ bonusConts ++ oppTokConts ++ oppDrawConts })
          else
            let bonusTokConts : Array InterpCont :=
              if n > 0 && g.stillInGame ctx.controller then
                Array.replicate liveAccepted.size
                  (.afterCreateTokensLoop #[ctx.controller] n spec mods extraCounters copyEnv cause)
              else #[]
            let (g1, oppConts) := g.withBatchReturn (some cause) fun gB =>
              execCreateTokensLoop gB env ctx liveAccepted n spec mods extraCounters copyEnv cause
            (g1, { ctx, queue, pc, stack := stack ++ bonusTokConts ++ oppConts })
      else
        match opps[idx]? with
        | none =>
          (g, pushFrame (.temptingOfferTokensStep n spec mods extraCounters copyEnv opps (idx + 1) accepted cause none drawCards))
        | some opp =>
          if !g.stillInGame opp then
            (g, pushFrame (.temptingOfferTokensStep n spec mods extraCounters copyEnv opps (idx + 1) accepted cause none drawCards))
          else
            let promptTxt :=
              if drawCards > 0 then
                s!"may accept the tempting offer to draw {drawCards} card(s) and create {n} token(s), or decline"
              else
                s!"may accept the tempting offer to create {n} token(s), or decline"
            let g1 := g.beginResolutionChoice opp
              (.chooseBool promptTxt (defaultAns := .decline) (kind := .interp))
              s!"{g.playerName opp} may accept the tempting offer"
            (g1, pushFrame (.temptingOfferTokensStep n spec mods extraCounters copyEnv opps idx accepted cause none drawCards))
  | _ => (g, { ctx, queue, pc, stack })

private def stepAfterRandomIndex (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (action : RandomIndexAction) (chosenIdx? : Option Nat) : Game × InterpState :=
  match action with
  | .flipCoin flipper onWin onLose cause remaining headsAcc uncalled =>
    if g.stillInGame flipper then
      let won := chosenIdx?.getD 0 == 0
      let heads' := headsAcc + (if won then 1 else 0)
      let g := g.record (GameEvent.coinFlipped g.turnNumber flipper won cause
        (won? := if uncalled then none else some won))
      let g :=
        if uncalled || remaining > 0 || headsAcc > 0 then
          g.logMsg s!"{g.playerName flipper} flips a coin: {if won then "heads" else "tails"}"
        else
          g.logMsg s!"{g.playerName flipper} flips a coin and {if won then "wins" else "loses"} the flip"
      if remaining > 0 then
        let g := g.changes #[
          .pending (.resolveRandom (.chooseIndex 2)),
          .afterRandom (.continueInterpreter flipper)]
        (g, { ctx, queue, pc, stack := stack.push (.afterRandomIndex (.flipCoin flipper onWin onLose cause (remaining - 1) heads' uncalled)) })
      else
        let ov : StepOutcome := { players := #[flipper], headsCount := heads', succeeded := heads' > 0 }
        let (g2, st') := deliverStepOutcomeOverride g stack ov
        let nextInstr := if heads' > 0 then onWin else onLose
        if nextInstr != .noop then (g2, { ctx, queue := #[nextInstr], pc := 0, stack := st' })
        else (g2, { ctx, queue, pc, stack := st' })
    else (g, { ctx, queue, pc, stack })
  | .flipCoinForEach flipper keepHeads curId rest matchedAcc cause =>
    if g.stillInGame flipper then
      let isHeads := chosenIdx?.getD 0 == 0
      let matched := (isHeads == keepHeads)
      let matched' := if matched then matchedAcc.push curId else matchedAcc
      let objName := (g.findObject? curId).map g.name |>.getD "a creature"
      -- CR 705.2: heads/tails flips without a call have no winner or loser (`won? := none`),
      -- so they count as coin flips for first-flip rules without triggering `winCoinFlip`.
      let g := g.record (GameEvent.coinFlipped g.turnNumber flipper isHeads cause (won? := none))
      let g := g.logMsg s!"{g.playerName flipper} flips a coin for {objName}: {if isHeads then "heads" else "tails"}"
      match rest[0]? with
      | some nextId =>
        let rem := rest.extract 1 rest.size
        let g := g.changes #[
          .pending (.resolveRandom (.chooseIndex 2)),
          .afterRandom (.continueInterpreter flipper)]
        (g, { ctx, queue, pc, stack := stack.push (.afterRandomIndex (.flipCoinForEach flipper keepHeads nextId rem matched' cause)) })
      | none =>
        let ov : StepOutcome := { objects := matched', players := #[flipper], succeeded := !matched'.isEmpty }
        let (g2, st') := deliverStepOutcomeOverride g stack ov
        (g2, { ctx, queue, pc, stack := st' })
    else (g, { ctx, queue, pc, stack })
  | .rollDie roller sides cause remaining oddAcc evenAcc sixAcc =>
    if g.stillInGame roller then
      let res := chosenIdx?.getD 0 + 1
      let odd' := oddAcc + (if res % 2 == 1 then 1 else 0)
      let even' := evenAcc + (if res % 2 == 0 then 1 else 0)
      let six' := sixAcc + (if res == 6 then 1 else 0)
      let g := g.record (GameEvent.dieRolled g.turnNumber roller sides res (cause := cause))
      let g := g.logMsg s!"{g.playerName roller} rolls a {sides}-sided die and gets {res}"
      if remaining > 0 then
        let g := g.changes #[
          .pending (.resolveRandom (.chooseIndex sides)),
          .afterRandom (.continueInterpreter roller)]
        (g, { ctx, queue, pc, stack := stack.push (.afterRandomIndex (.rollDie roller sides cause (remaining - 1) odd' even' six')) })
      else
        let ov : StepOutcome := {
          players := #[roller]
          dieResult := res
          oddCount := odd'
          evenCount := even'
          rolledSixCount := six'
          succeeded := true }
        let (g2, st') := deliverStepOutcomeOverride g stack ov
        (g2, { ctx, queue, pc, stack := st' })
    else (g, { ctx, queue, pc, stack })
  | .attachAuraToRandomPlayer attId legalPlayers restAtts whoExpr cause => Id.run do
    let mut g := g
    let mut stack := stack
    if let some idx := chosenIdx? then
      if let some targetP := legalPlayers[idx]? then
        if let some aura := g.findObject? attId then
          if aura.isOnBattlefield && g.stillInGame targetP && g.auraObjCanEnchantPlayer targetP aura then
            g := g.attachAuraToPlayer aura targetP (cause := some cause)
    if !restAtts.isEmpty then
      let env := interpEnv g ctx
      let candidates :=
        (match whoExpr with
         | .chosenBy _ _ filter => EvalExpr.evalPlayer g env (.matching filter.relation filter.pred)
         | _ => EvalExpr.evalPlayer g env whoExpr).filter g.stillInGame
      let mut paused := false
      for idx in [0:restAtts.size] do
        if !paused then
          if let some aid := restAtts[idx]? then
            if let some liveAtt := (g.findObject? aid).filter (·.isOnBattlefield) then
              let legal := candidates.filter (fun q => g.stillInGame q && g.auraObjCanEnchantPlayer q liveAtt)
              if h1 : legal.size = 1 then
                g := g.attachAuraToPlayer liveAtt (legal[0]'(by omega)) (cause := some cause)
              else if legal.size > 1 then
                let rem := restAtts.extract (idx + 1) restAtts.size
                g := g.changes #[
                  .pending (.resolveRandom (.chooseIndex legal.size)),
                  .afterRandom (.continueInterpreter ctx.controller)]
                stack := stack.push (.afterRandomIndex (.attachAuraToRandomPlayer liveAtt.id legal rem whoExpr cause))
                paused := true
    return (g, { ctx, queue, pc, stack })
  | .chooseRandomPlayer chooser cands =>
    let picked? : Option PlayerId :=
      match chosenIdx?.bind (fun i => cands[i]?) with
      | some pid => if g.stillInGame pid then some pid else (cands.filter g.stillInGame)[0]?
      | none => (cands.filter g.stillInGame)[0]?
    match picked? with
    | none =>
      let (g2, st') := deliverStepOutcomeOverride g stack { players := #[], succeeded := false }
      (g2, { ctx, queue, pc, stack := st' })
    | some pid =>
      let g1 := g.logMsg s!"{g.playerName chooser} chooses {g.playerName pid} at random"
      let (g2, st') := deliverStepOutcomeOverride g1 stack { players := #[pid], succeeded := true }
      (g2, { ctx, queue, pc, stack := st' })
  | .chooseRandomKeyword chooser oid options =>
    match chosenIdx?.bind (fun i => options[i]?) with
    | some kw =>
      let g1 := g.logMsg s!"{g.playerName chooser} chooses {ToOracle.toOracle {} kw} at random"
      let g2 :=
        match g1.findObject? oid with
        | some o => if o.isOnBattlefield then g1.grantKeywordsUntilEot o #[kw] else g1
        | none => g1
      let (g3, st') := deliverStepOutcomeOverride g2 stack { chosenKeywords := #[kw], succeeded := true }
      (g3, { ctx, queue, pc, stack := st' })
    | none => (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContLoopRandomVote (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState :=
  match cont with
  | .afterRandomIndex action chosenIdx? =>
    stepAfterRandomIndex g ctx queue pc stack action chosenIdx?
  | _ => Id.run do
  let mut g := g
  let mut ctx := ctx
  let mut queue := queue
  let mut pc := pc
  let mut stack := stack
  match cont with
  | .afterRandomObject action chosenId? =>
    match action with
    | .discard p =>
      if let some id := chosenId? then
        g := g.discardFromHandRandomly p id
    | .putBattlefieldRestBottom ctrl revealed =>
      let cause := g.stashedCause
      g := g.change (.stashedCause none)
      match chosenId? with
      | some id =>
        g := g.resolveRandomCreatureReveal ctrl revealed id (cause := cause)
      | none =>
        if g.stillInGame ctrl then
          g := g.putRestOnBottomRandom ctrl
            (revealed.filter (fun id => (g.findObject? id).isSome))
            (cause := cause)
  | .repeatWhileCheck v cond step maxIter optional =>
    let env := interpEnv g ctx
    if let some so := env.stepOutcome? v then
      let accumOv : StepOutcome := {
        objects := so.objects
        movedCount := if !so.objects.isEmpty then so.objects.size else so.movedCount
        succeeded := so.succeeded
      }
      let (gAcc, stackAcc) := deliverStepOutcomeOverride g stack accumOv (appendObjects := true)
      g := gAcc; stack := stackAcc
    if maxIter > 0 && EvalExpr.evalCondition g env cond then
      if optional then
        if g.stillInGame ctx.controller then
          stack := stack.push (.onBoolChoice (.repeatWhile cond v step true) .noop)
          g := g.beginResolutionChoice ctx.controller
            (.chooseBool "repeat this process, or decline" (defaultAns := .decline) (kind := .interp))
            s!"{g.playerName ctx.controller} may repeat this process"
      else
        let stepBindsV := match step with | .bind v' _ _ => v' == v | _ => false
        stack := stack.push (.repeatWhileCheck v cond step (maxIter - 1) false)
        if !stepBindsV then
          let id : EffectId := ⟨max 1 g.nextEffectId⟩
          g := g.change (.nextEffectId (id.raw + 1))
          let startIdx := g.events.size
          stack := stack.push (.bindClose v startIdx id .noop none)
          ctx := { ctx with oneShotEffectId := id }
        queue := #[step]; pc := 0
  | .councilsDilemmaVote v optA optB onA onB currentVoter? remainingVoters votesA votesB deliveredChoice? batched isVote majorityChoice secret currentOptional deliverCounts =>
    let mut vA := votesA
    let mut vB := votesB
    let verbPl := if isVote then "votes for" else "chooses"
    let verbImp := if isVote then "vote for" else "choose"
    if let some voter := currentVoter? then
      match deliveredChoice? with
      | some 0 =>
        vA := vA.push voter
        if !secret then
          g := g.logMsg s!"{g.playerName voter} {verbPl} {optA}"
      | some 1 =>
        vB := vB.push voter
        if !secret then
          g := g.logMsg s!"{g.playerName voter} {verbPl} {optB}"
      | some _ =>
        if currentOptional then
          if !secret then
            g := g.logMsg s!"{g.playerName voter} declines to vote an additional time"
        else
          vB := vB.push voter
          if !secret then
            g := g.logMsg s!"{g.playerName voter} {verbPl} {optB}"
      | none => pure ()
    let livingRem := remainingVoters.filter fun (pid, _) => g.stillInGame pid
    if let some (nextVoter, nextOptional) := livingRem[0]? then
      let restVoters := livingRem.extract 1 livingRem.size
      stack := stack.push (.councilsDilemmaVote v optA optB onA onB (some nextVoter) restVoters vA vB none batched isVote majorityChoice secret nextOptional deliverCounts)
      let avail : Array Nat := if nextOptional then #[0, 1, 2] else #[0, 1]
      let promptStr :=
        if nextOptional then
          if secret then s!"may secretly vote an additional time for {optA} (mode 0) or {optB} (mode 1), or decline (mode 2)"
          else s!"may vote an additional time for {optA} (mode 0) or {optB} (mode 1), or decline (mode 2)"
        else if secret then s!"secretly {verbImp} {optA} (mode 0) or {optB} (mode 1)"
        else s!"{verbImp} {optA} (mode 0) or {optB} (mode 1)"
      let logStr :=
        if nextOptional then
          if secret then s!"{g.playerName nextVoter} may secretly vote an additional time for {optA} or {optB}"
          else s!"{g.playerName nextVoter} may vote an additional time for {optA} or {optB}"
        else if secret then s!"{g.playerName nextVoter} secretly {verbPl} {optA} or {optB}"
        else s!"{g.playerName nextVoter} {verbPl} {optA} or {optB}"
      let topLbl := if nextOptional then "optionalExtraVote" else optA
      g := g.beginResolutionChoice nextVoter
        (.chooseOption (.mode (.interp false topLbl none false 0) avail promptStr))
        logStr
    else
      if secret && (!vA.isEmpty || !vB.isEmpty) then
        g := g.logMsg "Secret council votes are revealed"
        for voter in vA do
          g := g.logMsg s!"{g.playerName voter} voted for {optA}"
        for voter in vB do
          g := g.logMsg s!"{g.playerName voter} voted for {optB}"
      if isVote && (!vA.isEmpty || !vB.isEmpty) then
        let allVotes : Array (PlayerId × VoteChoice) :=
          vA.map (·, .label optA) ++ vB.map (·, .label optB)
        g := g.record (GameEvent.finishedVoting g.turnNumber allVotes (cause := some (interpCause g ctx)))
      if deliverCounts then
        let votedPlayers := (vA ++ vB).foldl (fun acc pid => if acc.contains pid then acc else acc.push pid) #[]
        let (g1, st') := deliverStepOutcomeOverride g stack
          { players := votedPlayers, optACount := vA.size, optBCount := vB.size, succeeded := !vA.isEmpty || !vB.isEmpty }
        g := g1; stack := st'
      else if majorityChoice then
        let chosen := if vA.size > vB.size then onA else onB
        if chosen != .noop then
          queue := #[chosen]; pc := 0
      else if batched then
        let sentinelIdx := Nat.pow 2 40
        if !vB.isEmpty && onB != .noop then
          stack := stack.push (.bindClose v sentinelIdx ctx.oneShotEffectId onB
            (some { players := vB, chosenNumber := Int.ofNat vB.size, succeeded := true }))
        if !vA.isEmpty && onA != .noop then
          stack := stack.push (.bindClose v sentinelIdx ctx.oneShotEffectId onA
            (some { players := vA, chosenNumber := Int.ofNat vA.size, succeeded := true }))
      else
        if !vB.isEmpty && onB != .noop then
          stack := stack.push (.forEachPlayerRest v vB onB)
        if !vA.isEmpty && onA != .noop then
          stack := stack.push (.forEachPlayerRest v vA onA)
  | .willOfTheCouncilVote candidates currentVoter? remainingVoters votes cause deliveredChoice? secret upToOne destroyInstead deliveredDeclined currentOptional dest? =>
    let mut votes' := votes
    let isLiveCand (g0 : Game) (id : ObjectId) : Bool :=
      match dest? with
      | none => (g0.findObject? id).any (·.isOnBattlefield)
      | some _ => (g0.findObject? id).any fun o =>
        match o.zone with | .graveyard _ => true | _ => o.isOnBattlefield
    let itemNoun := if dest?.isSome then "card" else "permanent"
    let candZone : ZoneKind := if dest?.isSome then .graveyard else .battlefield
    if let some voter := currentVoter? then
      match deliveredChoice? with
      | some picked =>
        votes' := votes'.push (voter, picked)
        if !secret then
          let nm := ((g.findObject? picked).map g.name).getD s!"a {itemNoun}"
          g := g.logMsg s!"{g.playerName voter} votes for {nm}"
      | none =>
        if deliveredDeclined && !secret then
          if currentOptional then
            g := g.logMsg s!"{g.playerName voter} declines to vote an additional time"
          else
            g := g.logMsg s!"{g.playerName voter} votes for no creature"
    let liveCands := candidates.filter (isLiveCand g)
    let livingRem := remainingVoters.filter fun (pid, _) => g.stillInGame pid
    if let some (nextVoter, nextOptional) := livingRem[0]? then
      if liveCands.isEmpty then
        let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], succeeded := !votes'.isEmpty }
        g := g1; stack := st'
      else
        let restVoters := livingRem.extract 1 livingRem.size
        stack := stack.push (.willOfTheCouncilVote liveCands (some nextVoter) restVoters votes' cause none secret upToOne destroyInstead false nextOptional dest?)
        let allowDecline := upToOne || nextOptional
        let promptStr :=
          if nextOptional then s!"may vote an additional time for a {itemNoun} (choose <id>), or decline"
          else if upToOne then "vote for up to one creature (choose <id>), or decline"
          else s!"vote for a {itemNoun} (choose <id>)"
        g := g.beginResolutionChoice nextVoter
          (.chooseObjects {
            candidates := liveCands
            prompt := promptStr
            policy := if allowDecline then .range 0 1 true else .range 1 1 false
            defaultPick := if upToOne then .decline else .first 1
            action := .resumeInterp
            liveZone? := some candZone
          })
          (if nextOptional then s!"{g.playerName nextVoter} may vote an additional time"
           else if secret then s!"{g.playerName nextVoter} secretly votes"
           else s!"{g.playerName nextVoter} votes for a {itemNoun}")
    else
      if secret && !votes'.isEmpty then
        for (voter, picked) in votes' do
          let nm := ((g.findObject? picked).map g.name).getD s!"a {itemNoun}"
          g := g.logMsg s!"{g.playerName voter} voted for {nm}"
      if !votes'.isEmpty then
        g := g.record (GameEvent.finishedVoting g.turnNumber
          (votes'.map fun (voter, oid) => (voter, .object oid)) (cause := some cause))
        let counts : Array (ObjectId × Nat) :=
          votes'.foldl (fun acc (_, oid) =>
            match acc.findIdx? (·.1 == oid) with
            | some i => acc.modify i fun (x, c) => (x, c + 1)
            | none => acc.push (oid, 1)) #[]
        let maxVotes : Nat := counts.foldl (fun m (_, c) => max m c) 0
        let winners : Array ObjectId :=
          counts.filterMap fun (oid, c) =>
            if c == maxVotes && isLiveCand g oid then some oid else none
        if !winners.isEmpty then
          g := g.withBatch (some cause) fun g0 =>
            winners.foldl (fun acc oid =>
              match acc.findObject? oid with
              | some o =>
                if isLiveCand acc oid then
                  match dest? with
                  | some (.hand toWho) =>
                    let env0 := interpEnv acc ctx
                    let dstP := resolveDestPlayer acc env0 o toWho
                    acc.returnToHand oid dstP (cause := some cause)
                  | some destSpec =>
                    let env0 := interpEnv acc ctx
                    (moveOneObject acc env0 ctx o destSpec .put {} cause).1
                  | none =>
                    if destroyInstead then
                      acc.destroyPermanent o (cause := some cause)
                    else
                      let nm := acc.name o
                      let (acc', _) := acc.move oid .exile none (verb := some .exile)
                        (actor := some ctx.controller) (cause := some cause)
                      acc'.logMsg s!"{nm} is exiled"
                else acc
              | none => acc) g0
        let (g1, st') := deliverStepOutcomeOverride g stack { objects := winners, succeeded := true }
        g := g1; stack := st'
      else
        let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], succeeded := false }
        g := g1; stack := st'
  | .payAnyLifeStep payer onYes onNo cause chosenAmount? =>
    let amt := chosenAmount?.getD 0
    if amt > 0 && g.stillInGame payer && g.canPayLife payer amt then
      match g.payLifeCost payer amt (forObject := ctx.sourceId) (cause := some cause) with
      | .ok g1 =>
        g := g1
        ctx := { ctx with lastKnownPower := some (Int.ofNat amt) }
        if onYes != .noop then
          queue := #[onYes]; pc := 0
      | .error _ =>
        if onNo != .noop then
          queue := #[onNo]; pc := 0
    else
      if g.stillInGame payer then
        g := g.logMsg s!"{g.playerName payer} pays 0 life"
      if onNo != .noop then
        queue := #[onNo]; pc := 0
  | .payPlayerCountersStep payer kind minAmt onYes onNo cause chosenAmount? =>
    let amt := chosenAmount?.getD 0
    if amt == 0 && minAmt == 0 && g.stillInGame payer then
      ctx := { ctx with lastKnownPower := some 0 }
      g := g.logMsg s!"{g.playerName payer} pays 0 {kind.oracleName} counters"
      if onNo != .noop then
        queue := #[onNo]; pc := 0
    else if amt ≥ minAmt && amt > 0 && g.stillInGame payer && g.canPayPlayerCounters payer kind amt then
      match g.payPlayerCountersCost payer kind amt (forObject := ctx.sourceId) (cause := some cause) with
      | .ok g1 =>
        g := g1
        ctx := { ctx with lastKnownPower := some (Int.ofNat amt) }
        if onYes != .noop then
          queue := #[onYes]; pc := 0
      | .error _ =>
        if onNo != .noop then
          queue := #[onNo]; pc := 0
    else
      if g.stillInGame payer then
        g := g.logMsg s!"{g.playerName payer} declines to pay {kind.oracleName} counters"
      if onNo != .noop then
        queue := #[onNo]; pc := 0
  | .payManaXStep payer _ onYes onNo _ chosen? =>
    match chosen? with
    | some (some x) =>
      ctx := { ctx with chosenX := x, lastKnownPower := some (Int.ofNat x) }
      if onYes != .noop then
        queue := #[onYes]; pc := 0
    | _ =>
      if g.stillInGame payer then
        g := g.logMsg s!"{g.playerName payer} declines to pay"
      if onNo != .noop then
        queue := #[onNo]; pc := 0
  | _ => pure ()
  return (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContLoopSoc (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState :=
  let finishExile (g0 : Game) (st0 : Array InterpCont) (ex : Array ObjectId) : Game × InterpState :=
    let ov : StepOutcome := { objects := ex, movedCount := ex.size, succeeded := !ex.isEmpty }
    let (g1, st1) := deliverStepOutcomeOverride g0 st0 ov (appendObjects := false)
    (g1, { ctx, queue, pc, stack := st1 })
  match cont with
  | .afterExileAsManyAsYouChoose p exiled cause pendingTop? deliveredBool? =>
    match pendingTop? with
    | some prevTop =>
      let (g, curExiled) :=
        match g.followMovedToZone? prevTop (· == .exile) with
        | some moved => (g.logMsg s!"{g.playerName p} exiles {g.name moved}", exiled.push moved.id)
        | none => (g, exiled)
      if g.stillInGame p && !((g.findPlayer? p).map (·.library.isEmpty)).getD true then
        let g1 := g.beginResolutionChoice p
          (.chooseBool "may exile the top card of your library, or decline" (defaultAns := .decline) (kind := .interp))
          s!"{g.playerName p} may exile the top card of their library"
        (g1, { ctx, queue, pc, stack := stack.push (.afterExileAsManyAsYouChoose p curExiled cause none none) })
      else
        finishExile g stack curExiled
    | none =>
      match deliveredBool? with
      | some true =>
        if !g.stillInGame p then finishExile g stack exiled
        else
          match (g.findPlayer? p).bind (·.library.back?) with
          | none => finishExile g stack exiled
          | some topId =>
            let (g, _) := g.move topId .exile none (cause := some cause)
            if g.sbaPaused then
              (g, { ctx, queue, pc, stack := stack.push (.afterExileAsManyAsYouChoose p exiled cause (some topId) none) })
            else
              let (g, curExiled) :=
                match g.followMovedToZone? topId (· == .exile) with
                | some moved => (g.logMsg s!"{g.playerName p} exiles {g.name moved}", exiled.push moved.id)
                | none => (g, exiled)
              if g.stillInGame p && !((g.findPlayer? p).map (·.library.isEmpty)).getD true then
                let g1 := g.beginResolutionChoice p
                  (.chooseBool "may exile the top card of your library, or decline" (defaultAns := .decline) (kind := .interp))
                  s!"{g.playerName p} may exile the top card of their library"
                (g1, { ctx, queue, pc, stack := stack.push (.afterExileAsManyAsYouChoose p curExiled cause none none) })
              else
                finishExile g stack curExiled
      | _ => finishExile g stack exiled
  | .afterFaceDownFaceUpPileChoice controller faceDownPile faceUpPile chosenDest otherCastPerm otherRestDest cause chosenPile? =>
    let env := interpEnv g ctx
    let idx := chosenPile?.getD 0
    let (chosenPile, otherPile) := if idx == 0 then (faceDownPile, faceUpPile) else (faceUpPile, faceDownPile)
    let (g, moveCs) :=
      if chosenPile.isEmpty then (g, #[])
      else g.withBatchReturn (some cause) fun g =>
        execMoveLoopStep g env ctx chosenPile chosenDest .put {} cause
    let g := otherPile.foldl (fun g oid =>
      match (g.findObject? oid).filter (fun o => o.zone == .exile && o.status.faceDown) with
      | some o => g.record (GameEvent.turnedFaceUp g.turnNumber (g.snapshot o) (cause := cause))
      | none => g) g
    let liveOther := otherPile.filterMap fun oid => (g.findObject? oid).filter (·.zone == .exile)
    let stack := stack.push (.afterAbstractPerformanceCast otherPile otherRestDest cause)
    let g :=
      if !liveOther.isEmpty && g.stillInGame controller && moveCs.isEmpty && !g.sbaPaused then
        offerResolutionCastOrPlay g env { ctx with controller } liveOther otherCastPerm cause
      else g
    (g, { ctx, queue, pc, stack := stack ++ moveCs })
  | .afterAbstractPerformanceCast otherPile otherRestDest cause =>
    let env := interpEnv g ctx
    let remIds := otherPile.filter fun oid => (g.findObject? oid).any (·.zone == .exile)
    if remIds.isEmpty then (g, { ctx, queue, pc, stack })
    else
      let (g, moveCs) := g.withBatchReturn (some cause) fun g =>
        execMoveLoopStep g env ctx remIds otherRestDest .put {} cause
      (g, { ctx, queue, pc, stack := stack ++ moveCs })
  | .afterInspectAttachEquipment controller movedFromIds attachExpr _cause =>
    let env := interpEnv g ctx
    let enteredEqs := movedFromIds.filterMap fun fid =>
      (g.followMovedToZone? fid (· == .battlefield)).filter (fun o => o.isOnBattlefield && g.isEquipment o)
    match enteredEqs[0]? with
    | some eq =>
      let legalHosts := (resolveLiveObjects g env attachExpr).filter fun h =>
        h.isOnBattlefield && g.canAttachEquipmentTo eq h
      if !legalHosts.isEmpty && g.stillInGame controller then
        let g1 := g.beginResolutionChoice controller
          (.chooseObjects {
            candidates := legalHosts.map (·.id)
            prompt := s!"may attach {g.name eq} to a matching creature, or decline"
            policy := .range 0 1 true
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName controller} may attach {g.name eq} to a creature"
        (g1, { ctx, queue, pc, stack := stack.push (.onObjectsChoice (.attachObjectToChosen eq.id)) })
      else (g, { ctx, queue, pc, stack })
    | none => (g, { ctx, queue, pc, stack })
  | _ => (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContInr (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState :=
  match cont with
  | .afterSoulbondPair aId bId cause answer? =>
    let g :=
      if answer? == some true then
        match g.findObject? aId, g.findObject? bId with
        | some a, some b =>
          if a.isOnBattlefield && b.isOnBattlefield && a.id != b.id &&
              g.isCreature a && g.isCreature b &&
              g.controlledBy a ctx.controller && g.controlledBy b ctx.controller &&
              a.status.pairedWith.isNone && b.status.pairedWith.isNone then
            (g.record (GameEvent.paired g.turnNumber a.id b.id ctx.controller (cause := cause))).logMsg
              s!"{g.name a} is paired with {g.name b} (soulbond)"
          else g
        | _, _ => g
      else g
    (g, { ctx, queue, pc, stack })
  | .afterLilianaChoosePile victim pile1 pile2 cause chosenPile? =>
    let picked := if chosenPile?.getD 0 == 0 then pile1 else pile2
    let pairs := picked.filterMap fun id =>
      match g.findObject? id with
      | some o =>
        if o.isOnBattlefield && g.controlledBy o victim &&
            !g.cantSacrificeObject victim o (causeCtrl? := some ctx.controller) then
          some (victim, id)
        else none
      | none => none
    let g :=
      if pairs.isEmpty then g
      else
        let preBf := g.battlefield
        g.withBatch (some cause) fun g =>
          g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause)
    (g, { ctx, queue, pc, stack })
  | .vexingDevilStep srcId? srcSnap? amount opps idx anyAccepted cause answer? => Id.run do
    let mut g := g
    let mut anyAcc := anyAccepted
    if answer? == some true && idx > 0 then
      if let some prevOpp := opps[idx - 1]? then
        anyAcc := true
        if amount > 0 && g.stillInGame prevOpp then
          let srcObj? := srcId?.bind g.findObject?
          g := g.dealDamageToPlayer prevOpp (Int.ofNat amount)
            (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
          if g.sbaPaused || g.pending != .none then
            let stack' := stack.push (.vexingDevilStep srcId? srcSnap? amount opps idx anyAcc cause none)
            return (g, { ctx, queue, pc, stack := stack' })
    let mut nextIdx := idx
    while nextIdx < opps.size do
      if let some opp := opps[nextIdx]? then
        if g.stillInGame opp then
          let srcName :=
            (srcId?.bind g.findObject? |>.map g.name).orElse (fun _ => srcSnap?.map (·.name)) |>.getD "it"
          let g1 := g.beginResolutionChoice opp
            (.chooseBool s!"have {srcName} deal {amount} damage to you (accept), or decline"
              (defaultAns := .decline) (kind := .interp))
            s!"{g.playerName opp} may have {srcName} deal {amount} damage to them"
          let stack' := stack.push (.vexingDevilStep srcId? srcSnap? amount opps (nextIdx + 1) anyAcc cause none)
          return (g1, { ctx, queue, pc, stack := stack' })
      nextIdx := nextIdx + 1
    let (g', stack') := deliverStepOutcomeOverride g stack { succeeded := anyAcc }
    return (g', { ctx, queue, pc, stack := stack' })
  | .desecrationDemonStep pred opps idx anySacrificed cause chosen? => Id.run do
    let mut g := g
    let mut anySac := anySacrificed
    if let some ids := chosen? then
      if idx > 0 then
        if let some prevOpp := opps[idx - 1]? then
          if let some cid := ids[0]? then
            if g.stillInGame prevOpp then
              if let some o := g.findObject? cid then
                if o.isOnBattlefield && g.controlledBy o prevOpp &&
                    !g.cantSacrificeObject prevOpp o (causeCtrl? := some ctx.controller) then
                  let preBf := g.battlefield
                  g := g.withBatch (some cause) fun g =>
                    g.sacrificePermanentsLoop #[(prevOpp, cid)] (preBattlefield := some preBf) (cause := some cause)
                  anySac := true
                  if g.sbaPaused || g.pending != .none then
                    let stack' := stack.push (.desecrationDemonStep pred opps idx anySac cause none)
                    return (g, { ctx, queue, pc, stack := stack' })
    let env := interpEnv g ctx
    let mut nextIdx := idx
    while nextIdx < opps.size do
      if let some opp := opps[nextIdx]? then
        if g.stillInGame opp then
          let cands := (g.permanentsOf opp).filter fun o =>
            EvalExpr.evalObjectPred g env (.live o) pred &&
              !g.cantSacrificeObject opp o (causeCtrl? := some ctx.controller)
          if !cands.isEmpty then
            let g1 := g.beginResolutionChoice opp
              (.chooseObjects {
                candidates := cands.map (·.id)
                prompt := "you may sacrifice a matching permanent (choose 1, or choose none to decline)"
                policy := .range 0 1 false
                defaultPick := .decline
                action := .resumeInterp
                liveZone? := some .battlefield
              })
              s!"{g.playerName opp} may sacrifice a permanent"
            let stack' := stack.push (.desecrationDemonStep pred opps (nextIdx + 1) anySac cause none)
            return (g1, { ctx, queue, pc, stack := stack' })
      nextIdx := nextIdx + 1
    let (g', stack') := deliverStepOutcomeOverride g stack { succeeded := anySac }
    return (g', { ctx, queue, pc, stack := stack' })
  | .killingWaveStep xLife entries idx paidByPlayer toSac cause answer? => Id.run do
    let mut g := g
    let mut paid := paidByPlayer
    let mut sac := toSac
    if let some didPay := answer? then
      if idx > 0 then
        if let some (prevP, prevCid) := entries[idx - 1]? then
          if didPay then
            let prevTot := (paid.find? (·.1 == prevP)).map Prod.snd |>.getD 0
            let nextTot := prevTot + xLife
            paid :=
              if paid.any (·.1 == prevP) then paid.map (fun (q, n) => if q == prevP then (q, nextTot) else (q, n))
              else paid.push (prevP, nextTot)
          else
            sac := sac.push (prevP, prevCid)
    let mut nextIdx := idx
    while nextIdx < entries.size do
      if let some (p, cid) := entries[nextIdx]? then
        if g.stillInGame p then
          if let some c := g.findObject? cid then
            if c.isOnBattlefield && g.controlledBy c p then
              let committed := (paid.find? (·.1 == p)).map Prod.snd |>.getD 0
              let canPay : Bool :=
                xLife == 0 ||
                  ((g.findPlayer? p).any (fun pl => decide (pl.life ≥ Int.ofNat (committed + xLife))) &&
                    !g.playerCantLoseLife p && !g.playerLifeTotalCantChange p)
              if !canPay then
                sac := sac.push (p, cid)
              else
                let g1 := g.beginResolutionChoice p
                  (.chooseBool s!"pay {xLife} life for {g.name c} (accept), or sacrifice it (decline)"
                    (defaultAns := if xLife == 0 then .accept else .decline) (kind := .interp))
                  s!"{g.playerName p} chooses whether to pay {xLife} life for {g.name c} or sacrifice it"
                let stack' := stack.push (.killingWaveStep xLife entries (nextIdx + 1) paid sac cause none)
                return (g1, { ctx, queue, pc, stack := stack' })
      nextIdx := nextIdx + 1
    let validSac := sac.filterMap fun (p, cid) =>
      match g.findObject? cid with
      | some o =>
        if o.isOnBattlefield && g.controlledBy o p &&
            !g.cantSacrificeObject p o (causeCtrl? := some ctx.controller) then
          some (p, cid)
        else none
      | none => none
    let anyPay := paid.any (fun (p, n) => n > 0 && g.stillInGame p)
    if anyPay || !validSac.isEmpty then
      let preBf := g.battlefield
      g := g.withBatch (some cause) fun g =>
        let g := paid.foldl (fun acc (p, n) =>
          if n > 0 && acc.stillInGame p then acc.loseLife p n (cause := some cause)
          else acc) g
        if validSac.isEmpty then g
        else g.sacrificePermanentsLoop validSac (preBattlefield := some preBf) (cause := some cause)
    return (g, { ctx, queue, pc, stack })
  | .afterMadnessCastDecline cardId owner cause =>
    let g :=
      match g.findObject? cardId with
      | some o =>
        if o.zone == .exile then
          let nm := g.name o
          let (g', _) := g.move cardId (.graveyard owner) none (cause := some cause)
          g'.logMsg s!"{nm} is put into {g'.playerName owner}'s graveyard (madness declined)"
        else g
      | none => g
    (g, { ctx, queue, pc, stack })
  | .afterSiegeProtectorChoice battleId cause chosen? =>
    let g :=
      match chosen?, g.findObject? battleId with
      | some prot, some b =>
        if b.isOnBattlefield && g.stillInGame prot then
          (g.record (GameEvent.protectorChanged g.turnNumber (g.snapshot b) (some prot)
            (cause := cause))).logMsg
            s!"{g.playerName prot} becomes the protector of {g.name b}"
        else g
      | _, _ => g
    (g, { ctx, queue, pc, stack })
  | .limDulsVaultLoop p lookCount lifeCost cause =>
    let (g', _, conts) := stepLimDulsVault g p lookCount lifeCost cause
    (g', { ctx, queue, pc, stack := stack ++ conts })
  | .limDulsVaultTop p topIds _ =>
    if !g.stillInGame p then
      (g, { ctx, queue, pc, stack })
    else
      let liveTop := topIds.filter fun id => (g.findObject? id).any (·.zone == .library p)
      let g' :=
        if liveTop.size > 1 then
          g.beginResolutionChoice p
            (.orderObjects liveTop (.library p)
              "order the cards on top of your library (last listed on top)" (onTop := true))
            s!"{g.playerName p} puts the cards back on top of their library in any order"
        else if liveTop.isEmpty then g
        else g.putIdsOnTop p liveTop
      (g', { ctx, queue, pc, stack })
  | _ => (g, { ctx, queue, pc, stack })

/-- Step one phase of the CR 701.48a Learn continuation (`InterpContExt.learnStep`).
Handles active graveyard learn replacements (CR 614.1a / 614.4 / 614.6, e.g. *Retriever Phoenix*),
optional discard-to-draw with CR 701.9c replacement-redirect tracking, optional outside-the-game
Lesson reveal-to-hand (CR 400.11b / 701.20a / 205.3k / 712.6a), CR 724.5b controlled-player
outside-the-game restriction, and CR 800.4a departed-player skipping. -/
def stepLearnCont (g : Game) (ctx : InterpCtx) (q : Array Instruction) (pc : Nat)
    (stack : Array InterpCont) (learnQueue : Array PlayerId) (idx phase discardsBefore : Nat)
    (didLearn : Bool) (cause : EventCause) (chosenIds? : Option (Array ObjectId)) :
    Game × InterpState :=
  match learnQueue[idx]? with
  | none =>
    let (g1, st1) := deliverStepOutcomeOverride g stack { succeeded := didLearn }
    (g1, { ctx, queue := q, pc, stack := st1 })
  | some p =>
    if !g.stillInGame p then
      let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 didLearn cause none))
      (g, { ctx, queue := q, pc, stack := stack' })
    else
      match phase with
      | 0 =>
        let repls := g.learnReplacementEntries p
        if repls.isEmpty then
          let stack' := stack.push (.ext (.learnStep learnQueue idx 2 0 didLearn cause none))
          (g, { ctx, queue := q, pc, stack := stack' })
        else
          let canDecline := repls.all Prod.snd
          let cands := repls.map Prod.fst
          let policy : ObjectChoicePolicy :=
            if canDecline then .range 0 1 true else .range 1 1 false
          let prompt :=
            if canDecline then
              "may return a card from your graveyard to the battlefield instead of learning, or decline"
            else
              "choose a card from your graveyard to return to the battlefield instead of learning"
          let g1 := g.beginResolutionChoice p
            (.chooseObjects {
              candidates := cands
              prompt := prompt
              policy := policy
              defaultPick := .first 1
              action := .resumeInterp
              liveZone? := some .graveyard
            })
            s!"{g.playerName p} may replace learning with a graveyard replacement effect"
          let stack' := stack.push (.ext (.learnStep learnQueue idx 1 0 didLearn cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })
      | 1 =>
        match chosenIds?.bind (·[0]?) with
        | some cid =>
          match g.findObject? cid with
          | some card =>
            if card.zone == .graveyard p && card.owner == p && isDiscardableCard card then
              let cardName := g.name card
              let isLand := g.isLand card
              let (g1, _) := g.putOntoBattlefield cid p (cause := some cause)
              let g2 :=
                if g1.sbaPaused || (match g1.pending with | .chooseReplacement .. => true | _ => false) then
                  g1.chainWork (.finishPostStep (.enteredBattlefieldSilent cid isLand none))
                else
                  match g1.followMovedToZone? cid (· == .battlefield) with
                  | some entered =>
                    let g1 := g1.logMsg s!"{g1.playerName p} returns {cardName} from their graveyard to the battlefield instead of learning"
                    if isLand then g1.afterLandEnters entered else g1.afterPermanentEnters entered
                  | none => g1
              let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 didLearn cause none))
              (g2, { ctx, queue := q, pc, stack := stack' })
            else
              let stack' := stack.push (.ext (.learnStep learnQueue idx 2 0 didLearn cause none))
              (g, { ctx, queue := q, pc, stack := stack' })
          | none =>
            let stack' := stack.push (.ext (.learnStep learnQueue idx 2 0 didLearn cause none))
            (g, { ctx, queue := q, pc, stack := stack' })
        | none =>
          let g1 := g.logMsg s!"{g.playerName p} declines to replace learning"
          let stack' := stack.push (.ext (.learnStep learnQueue idx 2 0 didLearn cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })
      | 2 =>
        let handIds := g.discardableHandIds p
        if handIds.isEmpty then
          let stack' := stack.push (.ext (.learnStep learnQueue idx 5 0 didLearn cause none))
          (g, { ctx, queue := q, pc, stack := stack' })
        else
          let g1 := g.beginResolutionChoice p
            (.chooseObjects {
              candidates := handIds
              prompt := "may discard a card to draw a card (learn), or decline"
              policy := .range 0 1 true
              defaultPick := .decline
              action := .resumeInterp
              acceptDiscardAlias := true
              liveZone? := some .hand
            })
            s!"{g.playerName p} learns: may discard a card to draw a card, or decline"
          let stack' := stack.push (.ext (.learnStep learnQueue idx 3 0 didLearn cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })
      | 3 =>
        match chosenIds?.bind (·[0]?) with
        | some cid =>
          let before := GameEvent.discards g.events g.turnNumber p
          let g1 := g.discardFromHand p cid (cause := some cause)
          let stack' := stack.push (.ext (.learnStep learnQueue idx 4 before didLearn cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })
        | none =>
          let g1 := g.logMsg s!"{g.playerName p} declines to discard a card (learn)"
          let stack' := stack.push (.ext (.learnStep learnQueue idx 5 0 didLearn cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })
      | 4 =>
        if GameEvent.discards g.events g.turnNumber p > discardsBefore then
          let g1 := g.draw p 1 (cause := some cause)
          let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })
        else
          let stack' := stack.push (.ext (.learnStep learnQueue idx 5 0 didLearn cause none))
          (g, { ctx, queue := q, pc, stack := stack' })
      | 5 =>
        if !g.canLearnOutsideLesson p then
          let g1 := g.logMsg s!"{g.playerName p} cannot choose a Lesson card from outside the game while controlled by another player (CR 724.5b)"
          let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })
        else
          let g1 := g.materializeSideboard p
          let lessonIds := g1.outsideLessonCardIds p
          if lessonIds.isEmpty then
            let g2 := g1.logMsg s!"{g1.playerName p} has no Lesson card outside the game (learn)"
            let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none))
            (g2, { ctx, queue := q, pc, stack := stack' })
          else
            let g2 := g1.beginResolutionChoice p
              (.chooseObjects {
                candidates := lessonIds
                prompt := "may reveal a Lesson card you own from outside the game and put it into your hand (learn), or decline"
                policy := .range 0 1 true
                defaultPick := .first 1
                action := .resumeInterp
                liveZone? := some .outside
              })
              s!"{g1.playerName p} may reveal a Lesson card from outside the game and put it into their hand (learn)"
            let stack' := stack.push (.ext (.learnStep learnQueue idx 6 0 didLearn cause none))
            (g2, { ctx, queue := q, pc, stack := stack' })
      | _ =>
        match chosenIds?.bind (·[0]?) with
        | some cid =>
          match g.findObject? cid with
          | some card =>
            if isOutsideLessonCard p card then
              let cardName := g.name card
              let g1 := g.withBatch (some cause) fun g =>
                let g := g.record (GameEvent.revealed g.turnNumber p #[cid] (cause := some cause))
                let g := g.logMsg s!"{g.playerName p} reveals {cardName} from outside the game"
                let (g, _) := g.move cid (.hand p) none (verb := some .put)
                  (actor := some p) (cause := some cause)
                g
              let g2 :=
                if (g1.followMovedToZone? cid (· == .hand p)).isSome then
                  g1.logMsg s!"{g1.playerName p} puts {cardName} into their hand (learn)"
                else g1
              let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none))
              (g2, { ctx, queue := q, pc, stack := stack' })
            else
              let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none))
              (g, { ctx, queue := q, pc, stack := stack' })
          | none =>
            let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none))
            (g, { ctx, queue := q, pc, stack := stack' })
        | none =>
          let g1 := g.logMsg s!"{g.playerName p} declines to put a Lesson card into their hand (learn)"
          let stack' := stack.push (.ext (.learnStep learnQueue (idx + 1) 0 0 true cause none))
          (g1, { ctx, queue := q, pc, stack := stack' })

@[noinline] def stepInterpContExt (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (sub : InterpContExt) : Game × InterpState :=
  match sub with
  | .manifestDreadStep mQueue manifestedIds cause => Id.run do
    let mut g := g
    let mut rem := mQueue
    let mut mfIds := manifestedIds
    while !rem.isEmpty do
      let some p := rem[0]? | break
      rem := rem.extract 1 rem.size
      if g.stillInGame p then
        let lib := ((g.findPlayer? p).map (·.library)).getD #[]
        if h0 : lib.size = 0 then
          g := (g.record (GameEvent.manifestedDread g.turnNumber p none none (cause := cause))).logMsg
            s!"{g.playerName p} manifests dread (library is empty)"
        else if h1 : lib.size = 1 then
          let c0 := lib[0]'(by omega)
          let (g', _) := g.putOntoBattlefield c0 p (enterMods := #[.manifest]) (cause := some cause)
          g := g'
          if g.sbaPaused then
            let stack' := stack.push (.ext (.manifestDreadFinish p c0 none rem mfIds cause))
            return (g, { ctx, queue, pc, stack := stack' })
          let mfId? := (g.followMovedToZone? c0 (· == .battlefield)).map (·.id)
          g := g.record (GameEvent.manifestedDread g.turnNumber p mfId? none (cause := cause))
          if let some mid := mfId? then
            mfIds := mfIds.push mid
        else
          let cTop := lib[lib.size - 1]'(by omega)
          let cSecond := lib[lib.size - 2]'(by omega)
          let g1 := g.beginResolutionChoice p
            (.chooseObjects {
              candidates := #[cTop, cSecond]
              prompt := "choose a card to manifest (the other goes into your graveyard)"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
            })
            s!"{g.playerName p} looks at the top two cards of their library to manifest dread (CR 701.62)"
          let stack' := stack.push (.onObjectsChoice (.manifestDreadPick p cTop cSecond rem mfIds cause))
          return (g1, { ctx, queue, pc, stack := stack' })
    let (g', stack') := deliverStepOutcomeOverride g stack
      { objects := mfIds, movedCount := mfIds.size, succeeded := true }
    return (g', { ctx, queue, pc, stack := stack' })
  | .manifestDreadAfterManifest p chosenId otherId? restQueue manifestedIds cause =>
    let g1 :=
      match otherId? with
      | some oid =>
        if (g.findObject? oid).isSome then
          (g.move oid (.graveyard p) none (actor := some p) (cause := some cause)).1
        else g
      | none => g
    let stack' := stack.push (.ext (.manifestDreadFinish p chosenId otherId? restQueue manifestedIds cause))
    (g1, { ctx, queue, pc, stack := stack' })
  | .manifestDreadFinish p chosenId otherId? restQueue manifestedIds cause =>
    let mfId? := (g.followMovedToZone? chosenId (· == .battlefield)).map (·.id)
    let gyId? := otherId?.bind fun oid => (g.followMovedToZone? oid (· == .graveyard p)).map (·.id)
    let g1 := g.record (GameEvent.manifestedDread g.turnNumber p mfId? gyId? (cause := cause))
    let nextMf := match mfId? with | some mid => manifestedIds.push mid | none => manifestedIds
    let stack' := stack.push (.ext (.manifestDreadStep restQueue nextMf cause))
    (g1, { ctx, queue, pc, stack := stack' })
  | .eachMayDiscardOrSacrificeStep cardPred permPred opps idx didntAct cause sacCands discCands chosen? => Id.run do
    let mut g := g
    let mut didnt := didntAct
    if let some ids := chosen? then
      if idx > 0 then
        if let some prevOpp := opps[idx - 1]? then
          let mut acted := false
          if let some cid := ids[0]? then
            if g.stillInGame prevOpp then
              if sacCands.contains cid then
                if let some o := g.findObject? cid then
                  if o.isOnBattlefield && g.controlledBy o prevOpp &&
                      !g.cantSacrificeObject prevOpp o (causeCtrl? := some ctx.controller) then
                    let preBf := g.battlefield
                    g := g.withBatch (some cause) fun g =>
                      g.sacrificePermanentsLoop #[(prevOpp, cid)] (preBattlefield := some preBf) (cause := some cause)
                    acted := true
              else if discCands.contains cid then
                if let some o := g.findObject? cid then
                  if o.zone == .hand prevOpp && isDiscardableCard o then
                    g := g.withBatch (some cause) fun g =>
                      g.discardMultiHandIdsLoop #[(prevOpp, cid)] (logEach := true) (cause := some cause)
                    acted := true
          if !acted && g.stillInGame prevOpp then
            didnt := didnt.push prevOpp
          if g.sbaPaused || g.pending != .none then
            let stack' := stack.push (.ext (.eachMayDiscardOrSacrificeStep cardPred permPred opps idx didnt cause #[] #[] none))
            return (g, { ctx, queue, pc, stack := stack' })
    let env := interpEnv g ctx
    let mut nextIdx := idx
    while nextIdx < opps.size do
      if let some opp := opps[nextIdx]? then
        if g.stillInGame opp then
          let envOpp := { env with controller := opp }
          let sCands := ((g.permanentsOf opp).filter fun o =>
            EvalExpr.evalObjectPred g envOpp (.live o) permPred &&
              !g.cantSacrificeObject opp o (causeCtrl? := some ctx.controller)).map (·.id)
          let dCands := ((((g.findPlayer? opp).map (·.hand)).getD #[]).filterMap g.findObject? |>.filter fun o =>
            isDiscardableCard o && EvalExpr.evalObjectPred g envOpp (.live o) cardPred).map (·.id)
          if sCands.isEmpty && dCands.isEmpty then
            didnt := didnt.push opp
          else
            let g1 := g.beginResolutionChoice opp
              (.chooseObjects {
                candidates := sCands ++ dCands
                prompt := "may sacrifice a matching permanent or discard a card, or decline"
                policy := .range 0 1 true
                defaultPick := .decline
                action := .resumeInterp
                acceptSacrificeAlias := !sCands.isEmpty
                acceptDiscardAlias := !dCands.isEmpty
              })
              s!"{g.playerName opp} may sacrifice a permanent or discard a card"
            let stack' := stack.push (.ext (.eachMayDiscardOrSacrificeStep cardPred permPred opps (nextIdx + 1) didnt cause sCands dCands none))
            return (g1, { ctx, queue, pc, stack := stack' })
      nextIdx := nextIdx + 1
    let (g', stack') := deliverStepOutcomeOverride g stack { players := didnt, succeeded := !didnt.isEmpty }
    return (g', { ctx, queue, pc, stack := stack' })
  | .changeRoomDoorChoice options cause chosenIdx? =>
    let g1 :=
      match chosenIdx?.bind (fun i => options[i]?) with
      | some (oid, rightDoor, toUnlock) =>
        if toUnlock then g.unlockPermanentDoor ctx.controller oid rightDoor (cause := cause)
        else g.lockPermanentDoor ctx.controller oid rightDoor (cause := cause)
      | none => g
    (g1, { ctx, queue, pc, stack })
  | .revealAndMayTurnFaceUp objId cause answer? =>
    let g1 :=
      if answer? == some true then
        g.turnPermanentFaceUp ctx.controller objId (cause := cause)
      else g
    (g1, { ctx, queue, pc, stack })
  | .mayEnterFaceDown objId dstP _fromGyOrExile mods cause answer? =>
    let effMods :=
      if answer? == some true then { mods with enterFaceDown := true, mayEnterFaceDown := false }
      else { mods with mayEnterFaceDown := false }
    match g.findObject? objId with
    | some o =>
      let (g2, cont?) := moveOneObjectToBattlefield g (interpEnv g ctx) ctx o dstP effMods cause
      let stack := match cont? with | some c => stack.push c | none => stack
      (g2, { ctx, queue, pc, stack })
    | none => (g, { ctx, queue, pc, stack })
  | .temptingOfferDrawLoop remaining cause =>
    let living := remaining.filter fun (p, k) => k > 0 && g.stillInGame p
    match living[0]? with
    | none => (g, { ctx, queue, pc, stack })
    | some (p, k) =>
      let rem := living.extract 1 living.size
      let stack' := if rem.isEmpty then stack else stack.push (.ext (.temptingOfferDrawLoop rem cause))
      let g1 := g.draw p k (cause := some cause)
      (g1, { ctx, queue, pc, stack := stack' })
  | .temptingOfferOppTokensBatch pids count spec mods extraCounters copyEnv cause =>
    let livePids := pids.filter g.stillInGame
    if livePids.isEmpty || count == 0 then
      (g, { ctx, queue, pc, stack })
    else
      let env := interpEnv g ctx
      let (g1, oppConts) := g.withBatchReturn (some cause) fun gB =>
        execCreateTokensLoop gB env ctx livePids count spec mods extraCounters copyEnv cause
      (g1, { ctx, queue, pc, stack := stack ++ oppConts })
  | .temptingOfferSearchMoveBatch entries oppDest mods cause =>
    let runBatch (g0 : Game) : Game × Array InterpCont := Id.run do
      let mut g := g0
      for i in [0:entries.size] do
        if let some (opp, cid) := entries[i]? then
          if g.stillInGame opp then
            if let some cur := g.findObject? cid then
              let oppCtx := { ctx with controller := opp }
              let (g1, cont?) := moveOneObject g (interpEnv g oppCtx) oppCtx cur oppDest .put mods cause
              g := g1
              let rem := entries.extract (i + 1) entries.size
              if g.sbaPaused || g.pending != .none then
                let mut cs : Array InterpCont := #[]
                if !rem.isEmpty then
                  cs := cs.push (.ext (.temptingOfferSearchMoveBatch rem oppDest mods cause))
                if let some cont := cont? then
                  cs := cs.push cont
                return (g, cs)
      return (g, #[])
    let (g1, cs) :=
      if g.currentBatch.isSome then runBatch g
      else g.withBatchReturn (some cause) runBatch
    (g1, { ctx, queue, pc, stack := stack ++ cs })
  | .temptingOfferSearchStep filter dest mods opps idx accepted searchers phase cause answer? pickedCards chosenIds? ctrlRemaining =>
    let oppDest :=
      match dest with
      | .battlefield _ => DestZoneSpec.battlefield .controller
      | .hand _ => DestZoneSpec.hand .controller
      | other => other
    if phase == 0 then
      -- Phase 0 (BLC rulings 9503 / 9667): collect every opponent's accept/decline decision
      -- in turn order BEFORE any opponent searches or puts a land onto the battlefield.
      match answer? with
      | some ans =>
        let (gNext, accepted') : Game × Array PlayerId :=
          match opps[idx]? with
          | some opp =>
            if g.stillInGame opp then
              if ans then
                (g.logMsg s!"{g.playerName opp} accepts the tempting offer to search", accepted.push opp)
              else
                (g.logMsg s!"{g.playerName opp} declines the tempting offer", accepted)
            else (g, accepted)
          | none => (g, accepted)
        let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted' searchers 0 cause none #[] none 0))
        (gNext, { ctx, queue, pc, stack := stack' })
      | none =>
        if idx ≥ opps.size then
          let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps 0 accepted searchers 1 cause none #[] none 0))
          (g, { ctx, queue, pc, stack := stack' })
        else
          match opps[idx]? with
          | none =>
            let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted searchers 0 cause none #[] none 0))
            (g, { ctx, queue, pc, stack := stack' })
          | some opp =>
            if !g.stillInGame opp then
              let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted searchers 0 cause none #[] none 0))
              (g, { ctx, queue, pc, stack := stack' })
            else
              let g1 := g.beginResolutionChoice opp
                (.chooseBool "may accept the tempting offer to search their library, or decline"
                  (defaultAns := .decline) (kind := .interp))
                s!"{g.playerName opp} may accept the tempting offer"
              let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps idx accepted searchers 0 cause none #[] none 0))
              (g1, { ctx, queue, pc, stack := stack' })
    else if phase == 1 then
      -- Phase 1 (BLC ruling 9503): each living opponent who accepted searches their library
      -- for up to 1 matching card; once all accepting opponents finish choosing, move all
      -- chosen cards onto the battlefield (or `oppDest`) simultaneously in a single batch.
      match chosenIds? with
      | some ids =>
        match accepted[idx]? with
        | some opp =>
          let found := ids.extract 0 1
          let g1 := g.record (GameEvent.searched g.turnNumber opp opp found (cause := some cause))
          let (g2, picked') :=
            match found[0]? with
            | some cid => (g1, pickedCards.push (opp, cid))
            | none => (g1.logMsg s!"{g1.playerName opp} finds no matching card", pickedCards)
          let searchers' := if searchers.contains opp then searchers else searchers.push opp
          let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted searchers' 1 cause none picked' none (ctrlRemaining + 1)))
          (g2, { ctx, queue, pc, stack := stack' })
        | none =>
          let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted searchers 1 cause none pickedCards none ctrlRemaining))
          (g, { ctx, queue, pc, stack := stack' })
      | none =>
        if idx ≥ accepted.size then
          let phase2Frame := InterpCont.ext (.temptingOfferSearchStep filter dest mods opps idx accepted searchers 2 cause none #[] none ctrlRemaining)
          let stack1 := stack.push phase2Frame
          if pickedCards.isEmpty then
            (g, { ctx, queue, pc, stack := stack1 })
          else
            let moveBatchFrame := InterpCont.ext (.temptingOfferSearchMoveBatch pickedCards oppDest mods cause)
            (g, { ctx, queue, pc, stack := stack1.push moveBatchFrame })
        else
          match accepted[idx]? with
          | none =>
            let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted searchers 1 cause none pickedCards none ctrlRemaining))
            (g, { ctx, queue, pc, stack := stack' })
          | some opp =>
            if !g.stillInGame opp then
              let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted searchers 1 cause none pickedCards none ctrlRemaining))
              (g, { ctx, queue, pc, stack := stack' })
            else
              let oppCtx := { ctx with controller := opp }
              let oppEnv := interpEnv g oppCtx
              let eligible : Array ObjectId :=
                match g.findPlayer? opp with
                | none => #[]
                | some pl =>
                  pl.library.filter fun id =>
                    (g.findObject? id).any fun o => isDiscardableCard o && EvalExpr.evalObjectPred g oppEnv (.live o) filter
              if eligible.isEmpty then
                let g1 := g.record (GameEvent.searched g.turnNumber opp opp #[] (cause := some cause))
                let g2 := g1.logMsg s!"{g1.playerName opp} searches their library and finds no matching card"
                let searchers' := if searchers.contains opp then searchers else searchers.push opp
                let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps (idx + 1) accepted searchers' 1 cause none pickedCards none (ctrlRemaining + 1)))
                (g2, { ctx, queue, pc, stack := stack' })
              else
                let chooser := (g.searchControllerOverride? opp).getD opp
                let g1 := g.beginResolutionChoice chooser
                  (.chooseObjects {
                    candidates := eligible
                    prompt := "search library for up to 1 matching card (or decline)"
                    policy := .range 0 1 true
                    defaultPick := .first 1
                    action := .resumeInterp
                    searchDisplay? := some { kind := "matching card", zones := #[.library], shufflesLibrary := false }
                  })
                  s!"{g.playerName chooser} searches {g.playerName opp}'s library"
                let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps idx accepted searchers 1 cause none pickedCards none ctrlRemaining))
                (g1, { ctx, queue, pc, stack := stack' })
    else
      -- Phase 2: controller performs `ctrlRemaining` additional searches, then all searchers shuffle.
      if ctrlRemaining > 0 && g.stillInGame ctx.controller then
        let spec : SearchLibrarySpec := {
          searcher := .you
          zones := .yourLibrary
          filter
          count := .upTo (.const 1)
          dest
          mods
          reveal := false
          shuffle := false
        }
        let g1 := execSearchLibrary g (interpEnv g ctx) ctx spec
        let stack' := stack.push (.ext (.temptingOfferSearchStep filter dest mods opps idx accepted searchers 2 cause none #[] none (ctrlRemaining - 1)))
        (g1, { ctx, queue, pc, stack := stack' })
      else
        let orderedSearchers := g.apnapOrder.filter fun p => searchers.contains p && g.stillInGame p
        let stack' :=
          if orderedSearchers.isEmpty then stack
          else stack.push (.afterMultiPlayerBatch (.shufflePlayers orderedSearchers))
        (g, { ctx, queue, pc, stack := stack' })
  | .eachPlayerMayDrawStep drawCount lifePerDrawer players idx drawers phase drawsBefore cause answer? =>
    if phase == 1 then
      -- Check whether `players[idx]` actually drew at least one card (respecting draw replacements).
      let drawers' :=
        match players[idx]? with
        | some p => if g.loggedDraws p > drawsBefore then drawers.push p else drawers
        | none => drawers
      let stack' := stack.push (.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players (idx + 1) drawers' 0 0 cause none))
      (g, { ctx, queue, pc, stack := stack' })
    else
      match answer? with
      | some ans =>
        match players[idx]? with
        | some p =>
          if ans && g.stillInGame p then
            let before := g.loggedDraws p
            let g1 := g.draw p drawCount (cause := some cause)
            let stack' := stack.push (.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players idx drawers 1 before cause none))
            (g1, { ctx, queue, pc, stack := stack' })
          else
            let stack' := stack.push (.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players (idx + 1) drawers 0 0 cause none))
            (g, { ctx, queue, pc, stack := stack' })
        | none =>
          let stack' := stack.push (.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players (idx + 1) drawers 0 0 cause none))
          (g, { ctx, queue, pc, stack := stack' })
      | none =>
        if idx ≥ players.size then
          let liveDrawers := drawers.filter g.stillInGame
          let g1 :=
            if lifePerDrawer > 0 then
              liveDrawers.foldl (fun acc p => acc.gainLife p lifePerDrawer (cause := some cause)) g
            else g
          let (g2, stack') := deliverStepOutcomeOverride g1 stack { players := liveDrawers, succeeded := !liveDrawers.isEmpty }
          (g2, { ctx, queue, pc, stack := stack' })
        else
          match players[idx]? with
          | none =>
            let stack' := stack.push (.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players (idx + 1) drawers 0 0 cause none))
            (g, { ctx, queue, pc, stack := stack' })
          | some p =>
            if !g.stillInGame p then
              let stack' := stack.push (.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players (idx + 1) drawers 0 0 cause none))
              (g, { ctx, queue, pc, stack := stack' })
            else
              let g1 := g.beginResolutionChoice p
                (.chooseBool s!"may draw {drawCount} card(s), or decline" (defaultAns := .accept) (kind := .interp))
                s!"{g.playerName p} may draw {drawCount} card(s)"
              let stack' := stack.push (.ext (.eachPlayerMayDrawStep drawCount lifePerDrawer players idx drawers 0 0 cause none))
              (g1, { ctx, queue, pc, stack := stack' })
  | .selectiveObliterationStep order idx chosen cause delivered? =>
    let chosen' :=
      match delivered? with
      | some col =>
        if idx > 0 then
          match order[idx - 1]? with
          | some prevP => chosen.push (prevP, col)
          | none => chosen
        else chosen
      | none => chosen
    let nextLiving? : Option (Nat × PlayerId) := Id.run do
      for k in [idx : order.size] do
        if let some pid := order[k]? then
          if g.stillInGame pid then
            return some (k, pid)
      return none
    match nextLiving? with
    | some (k, nextP) =>
      let g1 := g.beginResolutionChoice nextP
        (.chooseOption (.color 0 none "choose a color: 0 white, 1 blue, 2 black, 3 red, 4 green"))
        s!"{g.playerName nextP} chooses a color"
      let stack' := stack.push (.ext (.selectiveObliterationStep order (k + 1) chosen' cause none))
      (g1, { ctx, queue, pc, stack := stack' })
    | none =>
      let toExile : Array ObjectId :=
        g.battlefield.filterMap fun o =>
          let cols := g.colors o
          let keep :=
            cols.isColorless ||
              match chosen'.find? (fun (pid, _) => g.controlledBy o pid) with
              | some (_, c) => cols == ColorSet.singleton c
              | none => false
          if keep then none else some o.id
      if toExile.isEmpty then
        (g, { ctx, queue, pc, stack })
      else
        let env := interpEnv g ctx
        let (g1, cs) := g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx toExile .exile .exile {} cause
        (g1, { ctx, queue, pc, stack := stack ++ cs })
  | .benthicAnomalyStep opps idx picked pickingTemplate cause chosen? =>
    let createAnomalyCopy (g : Game) (allPicked : Array ObjectId) (templateId : ObjectId) : Game :=
      let livePicked := allPicked.filterMap fun oid => (g.findObject? oid).filter (·.isOnBattlefield)
      let sumP : Int := livePicked.foldl (fun acc o => acc + g.power o) 0
      let sumT : Int := livePicked.foldl (fun acc o => acc + g.toughness o) 0
      let copyMods : Array CopyModification := #[
        .setBasePT sumP sumT,
        .setTypes #[.creature],
        .replaceCreatureSubtypes #[.eldrazi],
        .setColors ColorSet.empty
      ]
      match g.resolveCopyTokenForObject? templateId copyMods with
      | some printed => (g.createToken ctx.controller printed (cause := some cause)).1
      | none => g
    if pickingTemplate then
      match chosen?.bind (·[0]?) with
      | some tid => (createAnomalyCopy g picked tid, { ctx, queue, pc, stack })
      | none =>
        match picked[0]? with
        | some tid => (createAnomalyCopy g picked tid, { ctx, queue, pc, stack })
        | none => (g, { ctx, queue, pc, stack })
    else
      let picked' :=
        match chosen?.bind (·[0]?) with
        | some cid => if picked.contains cid then picked else picked.push cid
        | none => picked
      let rec advanceOpps (k : Nat) (acc : Array ObjectId) : Sum (Nat × PlayerId × Array ObjectId × Array ObjectId) (Array ObjectId) :=
        if hk : k < opps.size then
          let opp := opps[k]'hk
          if g.stillInGame opp then
            let cands := (g.creaturesControlledBy opp).map (·.id)
            if cands.isEmpty then
              advanceOpps (k + 1) acc
            else if h1 : cands.size = 1 then
              let cid := cands[0]'(by omega)
              advanceOpps (k + 1) (if acc.contains cid then acc else acc.push cid)
            else
              Sum.inl (k, opp, cands, acc)
          else advanceOpps (k + 1) acc
        else Sum.inr acc
      termination_by opps.size - k
      match advanceOpps idx picked' with
      | Sum.inl (k, opp, cands, acc) =>
        let g1 := g.beginResolutionChoice ctx.controller
          (.chooseObjects {
            candidates := cands
            prompt := s!"choose a creature {g.playerName opp} controls"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName ctx.controller} chooses a creature {g.playerName opp} controls"
        let stack' := stack.push (.ext (.benthicAnomalyStep opps (k + 1) acc false cause none))
        (g1, { ctx, queue, pc, stack := stack' })
      | Sum.inr allPicked =>
        if allPicked.isEmpty || !g.stillInGame ctx.controller then
          (g, { ctx, queue, pc, stack })
        else if h1 : allPicked.size = 1 then
          (createAnomalyCopy g allPicked (allPicked[0]'(by omega)), { ctx, queue, pc, stack })
        else
          let g1 := g.beginResolutionChoice ctx.controller
            (.chooseObjects {
              candidates := allPicked
              prompt := "choose one of the chosen creatures to copy"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              liveZone? := some .battlefield
            })
            s!"{g.playerName ctx.controller} chooses which creature to copy"
          let stack' := stack.push (.ext (.benthicAnomalyStep opps opps.size allPicked true cause none))
          (g1, { ctx, queue, pc, stack := stack' })
  | .temptingOfferCopySpellStep spellId opps idx accepted cause answer? =>
    match (g.findObject? spellId).filter (·.zone == .stack) with
    | none => (g, { ctx, queue, pc, stack })
    | some spell =>
      match answer? with
      | some ans =>
        let (g1, acc') :=
          match opps[idx]? with
          | some opp =>
            if ans && g.stillInGame opp then
              (copySingleStackOrCard g opp spell 1 true cause, accepted + 1)
            else (g, accepted)
          | none => (g, accepted)
        let stack' := stack.push (.ext (.temptingOfferCopySpellStep spellId opps (idx + 1) acc' cause none))
        (g1, { ctx, queue, pc, stack := stack' })
      | none =>
        let nextOpp? : Option (Nat × PlayerId) := Id.run do
          for k in [idx : opps.size] do
            if let some opp := opps[k]? then
              if g.stillInGame opp then
                return some (k, opp)
          return none
        match nextOpp? with
        | some (k, opp) =>
          let g1 := g.beginResolutionChoice opp
            (.chooseBool s!"copy {g.name spell} (tempting offer), or decline"
              (defaultAns := .decline) (kind := .interp))
            s!"{g.playerName opp} may copy {g.name spell}"
          let stack' := stack.push (.ext (.temptingOfferCopySpellStep spellId opps k accepted cause none))
          (g1, { ctx, queue, pc, stack := stack' })
        | none =>
          let totalCopies := 1 + accepted
          let g1 := copySingleStackOrCard g ctx.controller spell totalCopies true cause
          (g1, { ctx, queue, pc, stack })
  | .eachMayExileHandAndDrawStep order idx optIn drawCount cause answer? =>
    match answer? with
    | some ans =>
      let optIn' :=
        match order[idx]? with
        | some p => if ans && g.stillInGame p then optIn.push p else optIn
        | none => optIn
      let stack' := stack.push (.ext (.eachMayExileHandAndDrawStep order (idx + 1) optIn' drawCount cause none))
      (g, { ctx, queue, pc, stack := stack' })
    | none =>
      let nextP? : Option (Nat × PlayerId) := Id.run do
        for k in [idx : order.size] do
          if let some pid := order[k]? then
            if g.stillInGame pid then
              return some (k, pid)
        return none
      match nextP? with
      | some (k, pid) =>
        let g1 := g.beginResolutionChoice pid
          (.chooseBool s!"exile your hand and draw {drawCount} card(s), or decline"
            (defaultAns := .acceptForAgent) (kind := .interp))
          s!"{g.playerName pid} may exile their hand and draw {drawCount} card(s)"
        let stack' := stack.push (.ext (.eachMayExileHandAndDrawStep order k optIn drawCount cause none))
        (g1, { ctx, queue, pc, stack := stack' })
      | none =>
        let optLiving := optIn.filter g.stillInGame
        if optLiving.isEmpty then
          let (g1, stack') := deliverStepOutcomeOverride g stack { objects := #[], players := #[], succeeded := false }
          (g1, { ctx, queue, pc, stack := stack' })
        else
          let (g1, exiledIds) : Game × Array ObjectId := Id.run do
            let mut cur := g
            let mut exIds : Array ObjectId := #[]
            let toExile : Array (PlayerId × Array ObjectId) := optLiving.map fun pid =>
              (pid, cur.discardableHandIds pid)
            let anyCards := toExile.any fun (_, ids) => !ids.isEmpty
            if anyCards then
              let (cur', moved) := cur.withBatchReturn (some cause) fun g0 => Id.run do
                let mut gCur := g0
                let mut accIds : Array ObjectId := #[]
                for (pid, ids) in toExile do
                  for cid in ids do
                    let (gNext, newId) := gCur.move cid .exile none
                      (verb := some .exile) (actor := some pid) (cause := some cause)
                    gCur := gNext
                    for movedObj in gCur.followMovedAllToZone cid (· == .exile) do
                      if !accIds.contains movedObj.id then
                        accIds := accIds.push movedObj.id
                    let _ := newId
                  if !ids.isEmpty then
                    gCur := gCur.logMsg s!"{gCur.playerName pid} exiles their hand"
                return (gCur, accIds)
              cur := cur'
              exIds := moved
            return (cur, exIds)
          let ov : StepOutcome := {
            objects := exiledIds
            players := optLiving
            movedCount := exiledIds.size
            succeeded := true
          }
          let (g2, stack') := deliverStepOutcomeOverride g1 stack ov
          let stack'' :=
            if drawCount > 0 then
              stack'.push (.ext (.temptingOfferDrawLoop (optLiving.map (·, drawCount)) cause))
            else stack'
          (g2, { ctx, queue, pc, stack := stack'' })
  | .revealHandOrTopStep who pred cause fromHand? chosenHandIds? =>
    if !g.stillInGame who then
      let (g1, stack') := deliverStepOutcomeOverride g stack { objects := #[], succeeded := false }
      (g1, { ctx, queue, pc, stack := stack' })
    else
      let env := interpEnv g ctx
      let handIds := g.discardableHandIds who
      let libTop? := (g.findPlayer? who).bind (·.library.back?)
      let putIfMatches (g0 : Game) (cid : ObjectId) (fromDesc : String) : Game × Array InterpCont :=
        match g0.findObject? cid with
        | none =>
          let (g1, st1) := deliverStepOutcomeOverride g0 stack { objects := #[], succeeded := false }
          (g1, st1)
        | some card =>
          let cardName := g0.name card
          let g1 := g0.logMsg s!"{g0.playerName who} reveals {cardName} from {fromDesc}"
          if EvalExpr.evalObjectPred g1 env (.live card) pred then
            let isLand := g1.isLand card
            let (g2, _) := g1.putOntoBattlefield cid who (cause := some cause)
            let g3 :=
              if g2.sbaPaused || (match g2.pending with | .chooseReplacement .. => true | _ => false) then
                g2.chainWork (.finishPostStep (.enteredBattlefieldSilent cid isLand none))
              else
                match g2.followMovedToZone? cid (· == .battlefield) with
                | some entered =>
                  let g2 := g2.logMsg s!"{g2.playerName who} puts {cardName} onto the battlefield"
                  if isLand then g2.afterLandEnters entered else g2.afterPermanentEnters entered
                | none => g2
            let (g4, st1) := deliverStepOutcomeOverride g3 stack { objects := #[cid], movedCount := 1, succeeded := true }
            (g4, st1)
          else
            let (g2, st1) := deliverStepOutcomeOverride g1 stack { objects := #[cid], movedCount := 0, succeeded := false }
            (g2, st1)
      match fromHand?, chosenHandIds? with
      | none, _ =>
        if handIds.isEmpty && libTop?.isNone then
          let (g1, st1) := deliverStepOutcomeOverride g stack { objects := #[], succeeded := false }
          (g1, { ctx, queue, pc, stack := st1 })
        else if handIds.isEmpty then
          let stack' := stack.push (.ext (.revealHandOrTopStep who pred cause (some false) none))
          (g, { ctx, queue, pc, stack := stack' })
        else if libTop?.isNone then
          let stack' := stack.push (.ext (.revealHandOrTopStep who pred cause (some true) none))
          (g, { ctx, queue, pc, stack := stack' })
        else
          let g1 := g.beginResolutionChoice who
            (.chooseBool "reveal a card from your hand (accept) or the top card of your library (decline)"
              (defaultAns := .decline) (kind := .interp))
            s!"{g.playerName who} chooses whether to reveal a card from hand or the top of their library"
          let stack' := stack.push (.ext (.revealHandOrTopStep who pred cause none none))
          (g1, { ctx, queue, pc, stack := stack' })
      | some false, _ =>
        match libTop? with
        | some tid =>
          let (g1, st1) := putIfMatches g tid "the top of their library"
          (g1, { ctx, queue, pc, stack := st1 })
        | none =>
          let (g1, st1) := deliverStepOutcomeOverride g stack { objects := #[], succeeded := false }
          (g1, { ctx, queue, pc, stack := st1 })
      | some true, none =>
        if handIds.isEmpty then
          let (g1, st1) := deliverStepOutcomeOverride g stack { objects := #[], succeeded := false }
          (g1, { ctx, queue, pc, stack := st1 })
        else if h1 : handIds.size = 1 then
          let (g1, st1) := putIfMatches g (handIds[0]'(by omega)) "their hand"
          (g1, { ctx, queue, pc, stack := st1 })
        else
          let g1 := g.beginResolutionChoice who
            (.chooseObjects {
              candidates := handIds
              prompt := "choose a card from your hand to reveal"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              liveZone? := some .hand
            })
            s!"{g.playerName who} chooses a card from their hand to reveal"
          let stack' := stack.push (.ext (.revealHandOrTopStep who pred cause (some true) none))
          (g1, { ctx, queue, pc, stack := stack' })
      | some true, some picked =>
        match picked[0]? with
        | some cid =>
          let (g1, st1) := putIfMatches g cid "their hand"
          (g1, { ctx, queue, pc, stack := st1 })
        | none =>
          let (g1, st1) := deliverStepOutcomeOverride g stack { objects := #[], succeeded := false }
          (g1, { ctx, queue, pc, stack := st1 })
  | .learnStep learnQueue idx phase discardsBefore didLearn cause chosenIds? =>
    stepLearnCont g ctx queue pc stack learnQueue idx phase discardsBefore didLearn cause chosenIds?
  | .secretNumberMatchStep opp lo hi ctrlPick? oppPick? cause =>
    match ctrlPick?, oppPick? with
    | none, _ =>
      if !g.stillInGame ctx.controller then
        let (g1, st') := deliverStepOutcomeOverride g stack { succeeded := false }
        (g1, { ctx, queue, pc, stack := st' })
      else
        let g1 := g.beginResolutionChoice ctx.controller
          (.chooseOption (.numberRange lo hi s!"secretly choose a number between {lo} and {hi}"))
          s!"{g.playerName ctx.controller} secretly chooses a number between {lo} and {hi}"
        (g1, { ctx, queue, pc, stack := stack.push (.ext (.secretNumberMatchStep opp lo hi none none cause)) })
    | some cNum, none =>
      if !g.stillInGame opp then
        let (g1, st') := deliverStepOutcomeOverride g stack { chosenNumber := Int.ofNat cNum, succeeded := false }
        (g1, { ctx, queue, pc, stack := st' })
      else
        let g1 := g.beginResolutionChoice opp
          (.chooseOption (.numberRange lo hi s!"secretly choose a number between {lo} and {hi}"))
          s!"{g.playerName opp} secretly chooses a number between {lo} and {hi}"
        (g1, { ctx, queue, pc, stack := stack.push (.ext (.secretNumberMatchStep opp lo hi (some cNum) none cause)) })
    | some cNum, some oNum =>
      let matched := cNum == oNum
      let g1 := g.logMsg s!"Secret choices revealed: {g.playerName ctx.controller} chose {cNum}, {g.playerName opp} chose {oNum}"
      let (g2, st') := deliverStepOutcomeOverride g1 stack {
        players := #[opp]
        chosenNumber := Int.ofNat cNum
        succeeded := matched
      }
      (g2, { ctx, queue, pc, stack := st' })
  | .drawThenDiscardCompareStep ctrl opp stage ctrlMv? cause deliveredIds? =>
    let ctrlWon (oppMv? : Option Int) : Bool :=
      match ctrlMv? with
      | some (some cmv) => oppMv?.all (cmv ≥ ·)
      | _ => false
    if stage == 0 then
      let g1 := if g.stillInGame ctrl then g.draw ctrl 1 (cause := some cause) else g
      let g2 := if opp != ctrl && g1.stillInGame opp then g1.draw opp 1 (cause := some cause) else g1
      (g2, { ctx, queue, pc, stack := stack.push (.ext (.drawThenDiscardCompareStep ctrl opp 1 none cause none)) })
    else if stage == 1 then
      match deliveredIds? with
      | none =>
        let hand := if g.stillInGame ctrl then g.discardableHandIds ctrl else #[]
        if hand.isEmpty then
          (g, { ctx, queue, pc, stack := stack.push (.ext (.drawThenDiscardCompareStep ctrl opp 2 (some none) cause none)) })
        else if h1 : hand.size = 1 then
          let cid := hand[0]'(by omega)
          let mv := (g.findObject? cid).map (fun o => Int.ofNat (g.objectManaValue o))
          let g1 := g.discardFromHand ctrl cid (cause := some cause)
          (g1, { ctx, queue, pc, stack := stack.push (.ext (.drawThenDiscardCompareStep ctrl opp 2 (some mv) cause none)) })
        else
          let g1 := g.beginResolutionChoice ctrl
            (.chooseObjects {
              candidates := hand
              prompt := "choose a card to discard"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .resumeInterp
              liveZone? := some .hand
            })
            s!"{g.playerName ctrl} chooses a card to discard"
          (g1, { ctx, queue, pc, stack := stack.push (.ext (.drawThenDiscardCompareStep ctrl opp 1 none cause none)) })
      | some ids =>
        match ids[0]? with
        | some cid =>
          let mv := (g.findObject? cid).map (fun o => Int.ofNat (g.objectManaValue o))
          let g1 := g.discardFromHand ctrl cid (cause := some cause)
          (g1, { ctx, queue, pc, stack := stack.push (.ext (.drawThenDiscardCompareStep ctrl opp 2 (some mv) cause none)) })
        | none =>
          (g, { ctx, queue, pc, stack := stack.push (.ext (.drawThenDiscardCompareStep ctrl opp 2 (some none) cause none)) })
    else
      -- stage == 2: opponent discards (if opp != ctrl), then compare mana values (Cait Ruling 2:
      -- controller must have actually discarded a card; tie or greater succeeds).
      if opp == ctrl then
        let (g1, st') := deliverStepOutcomeOverride g stack { players := #[ctrl], succeeded := ctrlWon none }
        (g1, { ctx, queue, pc, stack := st' })
      else
        match deliveredIds? with
        | none =>
          let hand := if g.stillInGame opp then g.discardableHandIds opp else #[]
          if hand.isEmpty then
            let (g1, st') := deliverStepOutcomeOverride g stack { players := #[ctrl, opp], succeeded := ctrlWon none }
            (g1, { ctx, queue, pc, stack := st' })
          else if h1 : hand.size = 1 then
            let cid := hand[0]'(by omega)
            let oppMv := (g.findObject? cid).map (fun o => Int.ofNat (g.objectManaValue o))
            let g1 := g.discardFromHand opp cid (cause := some cause)
            let (g2, st') := deliverStepOutcomeOverride g1 stack { players := #[ctrl, opp], succeeded := ctrlWon oppMv }
            (g2, { ctx, queue, pc, stack := st' })
          else
            let g1 := g.beginResolutionChoice opp
              (.chooseObjects {
                candidates := hand
                prompt := "choose a card to discard"
                policy := .range 1 1 false
                defaultPick := .first 1
                action := .resumeInterp
                liveZone? := some .hand
              })
              s!"{g.playerName opp} chooses a card to discard"
            (g1, { ctx, queue, pc, stack := stack.push (.ext (.drawThenDiscardCompareStep ctrl opp 2 ctrlMv? cause none)) })
        | some ids =>
          match ids[0]? with
          | some cid =>
            let oppMv := (g.findObject? cid).map (fun o => Int.ofNat (g.objectManaValue o))
            let g1 := g.discardFromHand opp cid (cause := some cause)
            let (g2, st') := deliverStepOutcomeOverride g1 stack { players := #[ctrl, opp], succeeded := ctrlWon oppMv }
            (g2, { ctx, queue, pc, stack := st' })
          | none =>
            let (g1, st') := deliverStepOutcomeOverride g stack { players := #[ctrl, opp], succeeded := ctrlWon none }
            (g1, { ctx, queue, pc, stack := st' })
  | .enterAsEnchantStep cardId dstP fromGyOrExile mods cause deliveredIds? =>
    match deliveredIds?.bind (·[0]?) with
    | none =>
      let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
      (g1, { ctx, queue, pc, stack := st' })
    | some hostId =>
      match g.findObject? cardId, g.findObject? hostId with
      | some card, some host =>
        if host.isOnBattlefield && !card.printed.isToken && g.stillInGame dstP then
          let env := interpEnv g ctx
          let enterMods := enterModsOfMoveMods mods
          let (g1, _) := g.putOntoBattlefield cardId dstP
            (tapped := mods.tapped)
            (attachedTo := some hostId)
            (nightBack := mods.enterTransformed)
            (enterMods := enterMods)
            (cause := some cause)
          if g1.sbaPaused then
            (g1, { ctx, queue, pc, stack := stack.push (.afterPutToBattlefield cardId fromGyOrExile mods cause) })
          else
            let (g2, nextCont?) := finishPutToBattlefield g1 env ctx cardId fromGyOrExile mods cause
            let enteredIds :=
              match g2.followMovedToZone? cardId (· == .battlefield) with
              | some ent => #[ent.id]
              | none => #[]
            let (g3, st1) := deliverStepOutcomeOverride g2 stack {
              objects := enteredIds
              movedCount := enteredIds.size
              succeeded := !enteredIds.isEmpty
            }
            let st2 := match nextCont? with | some c => st1.push c | none => st1
            (g3, { ctx, queue, pc, stack := st2 })
        else
          let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
          (g1, { ctx, queue, pc, stack := st' })
      | _, _ =>
        let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
        (g1, { ctx, queue, pc, stack := st' })
  | .optionalSplitDestChoice splitIds mainIds sDest sMods dest mods cause answer? =>
    let env := interpEnv g ctx
    let liveSplit := splitIds.filter fun id => (g.findObject? id).isSome
    let liveMain := mainIds.filter fun id => (g.findObject? id).isSome
    if answer?.getD false then
      let (g1, sCs) :=
        if liveSplit.isEmpty then (g, #[])
        else g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx liveSplit sDest .put sMods cause
      if !liveMain.isEmpty then
        if g1.sbaPaused || !sCs.isEmpty then
          (g1, { ctx, queue, pc, stack := stack ++ #[.afterMoveLoop liveMain dest .put mods cause] ++ sCs })
        else
          let (g2, mCs) := g1.withBatchReturn (some cause) fun g =>
            execMoveLoopStep g env ctx liveMain dest .put mods cause
          (g2, { ctx, queue, pc, stack := stack ++ mCs })
      else
        (g1, { ctx, queue, pc, stack := stack ++ sCs })
    else
      let allIds := liveSplit ++ liveMain
      if allIds.isEmpty then (g, { ctx, queue, pc, stack })
      else
        let (g1, mCs) := g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx allIds dest .put mods cause
        (g1, { ctx, queue, pc, stack := stack ++ mCs })
  | .inspectAltDestChoice chooser ownersLooked allHits filter cnt dest mods altDest altMods
      (f2, cnt2, dest2, mods2) rest cause revealTaken answer? requireAtLeastOne =>
    let env := interpEnv g ctx
    let useAlt := answer?.getD false
    let (d1, m1) := if useAlt then (altDest, altMods) else (dest, mods)
    let (d2, m2) := if useAlt then (altDest, altMods) else (dest2, mods2)
    let (lo, hi) := evalInterpCountRange g env cnt
    let eligible := allHits.filter fun id =>
      (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
    if eligible.isEmpty || hi == 0 || !g.stillInGame chooser then
      let st' := stack.push (.afterInspectSecondTake chooser ownersLooked f2 cnt2 d2 m2 rest cause revealTaken requireAtLeastOne #[])
      (g, { ctx, queue, pc, stack := st' })
    else
      let loEff :=
        if requireAtLeastOne then
          let hasSecondElig := allHits.any fun id =>
            (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) f2
          if hasSecondElig then lo else max lo 1
        else lo
      let (g1, _, conts) := promptInspectTakeMatching g chooser ownersLooked eligible loEff hi d1 m1 rest
        cause revealTaken (some (f2, cnt2, d2, m2)) (requireAtLeastOne := requireAtLeastOne) (pendingFirstPicks := #[])
      (g1, { ctx, queue, pc, stack := stack ++ conts })
  | .chooseSplitPileChooser pile1 pile2 chosenDest otherDest cause chosenOpp? faceDownPile2 =>
    let opp? :=
      chosenOpp?.filter g.stillInGame
        |>.orElse (fun _ => g.firstLivingOpponent? ctx.controller)
    let fmtPile (xs : Array ObjectId) : String :=
      if xs.isEmpty then "(empty)"
      else String.intercalate ", " (xs.filterMap fun id => (g.findObject? id).map g.name).toList
    match opp? with
    | some opp =>
      let p1Desc := fmtPile pile1
      let p2Desc := fmtPile pile2
      let defaultAns : BoolDefault := if pile1.size ≥ pile2.size then .accept else .decline
      let promptStr :=
        if faceDownPile2 then
          s!"choose the face-up pile [{p1Desc}] (accept) or the face-down pile ({pile2.size} card(s)) (decline)"
        else
          s!"choose Pile 1 [{p1Desc}] (accept) or Pile 2 [{p2Desc}] (decline)"
      let g1 := g.beginResolutionChoice opp
        (.chooseBool promptStr
          (defaultAns := defaultAns)
          (guard := { subjectPlayer? := some opp }))
        s!"{g.playerName opp} chooses one of the piles"
      (g1, { ctx, queue, pc, stack := stack.push (.afterSplitPilePick pile1 pile2 chosenDest otherDest cause none (some opp)) })
    | none =>
      let allIds := (pile1 ++ pile2).filter fun id => (g.findObject? id).isSome
      let env := interpEnv g ctx
      let (g1, cs) := g.withBatchReturn (some cause) fun g =>
        execMoveLoopStep g env ctx allIds chosenDest .put {} cause
      (g1, { ctx, queue, pc, stack := stack ++ cs })
  | .hostileNegotiationsTurnUp pileA pileB chooserExpr chosenDest otherDest cause answer? =>
    let turnA := answer?.getD true
    let faceUpPile := (if turnA then pileA else pileB).filter fun id => (g.findObject? id).isSome
    let faceDownPile := (if turnA then pileB else pileA).filter fun id => (g.findObject? id).isSome
    let g := faceUpPile.foldl (fun g oid => g.change (.object oid (.faceDown false))) g
    let fmtPile (xs : Array ObjectId) : String :=
      if xs.isEmpty then "(empty)"
      else String.intercalate ", " (xs.filterMap fun id => (g.findObject? id).map g.name).toList
    let p1Desc := fmtPile faceUpPile
    let g := g.logMsg s!"{g.playerName ctx.controller} turns a pile face up: [{p1Desc}] (other pile has {faceDownPile.size} face-down card(s))"
    let env := interpEnv g ctx
    let liveChooserOpts := (EvalExpr.evalPlayer g env chooserExpr).filter g.stillInGame
    if liveChooserOpts.size > 1 && g.stillInGame ctx.controller then
      let g1 := g.beginResolutionChoice ctx.controller
        (.chooseOption (.player liveChooserOpts none "choose an opponent to choose one of the piles"))
        s!"{g.playerName ctx.controller} chooses an opponent to choose one of the piles"
      (g1, { ctx, queue, pc, stack := stack.push (.ext (.chooseSplitPileChooser faceUpPile faceDownPile chosenDest otherDest cause none true)) })
    else
      match liveChooserOpts[0]?.orElse (fun _ => g.firstLivingOpponent? ctx.controller) with
      | some opp =>
        let defaultAns : BoolDefault := if faceUpPile.size ≥ faceDownPile.size then .accept else .decline
        let promptStr := s!"choose the face-up pile [{p1Desc}] (accept) or the face-down pile ({faceDownPile.size} card(s)) (decline)"
        let g1 := g.beginResolutionChoice opp
          (.chooseBool promptStr
            (defaultAns := defaultAns)
            (guard := { subjectPlayer? := some opp }))
          s!"{g.playerName opp} chooses one of the piles"
        (g1, { ctx, queue, pc, stack := stack.push (.afterSplitPilePick faceUpPile faceDownPile chosenDest otherDest cause none (some opp)) })
      | none =>
        let allIds := faceUpPile ++ faceDownPile
        let (g1, cs) := g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx allIds chosenDest .put {} cause
        (g1, { ctx, queue, pc, stack := stack ++ cs })
  | .overTheTopRest restPairs restDest cause =>
    let liveRest := restPairs.filter fun (_, oid) => (g.findObject? oid).isSome
    if liveRest.isEmpty then
      (g, { ctx, queue, pc, stack })
    else
      let g1 := g.withBatch (some cause) fun g =>
        liveRest.foldl (fun g (p, oid) =>
          match g.findObject? oid with
          | none => g
          | some o =>
            let nm := g.name o
            let dstZ : Zone :=
              match restDest with
              | .graveyard => .graveyard o.owner
              | .exile => .exile
              | .hand _ => .hand o.owner
              | .library _ _ _ _ => .library o.owner
              | .command => .command
              | .battlefield _ => .battlefield
            let (g', _) := g.move oid dstZ none (actor := some p) (cause := some cause)
            g'.logMsg s!"{g'.playerName p} puts {nm} into {dstZ}") g
      (g1, { ctx, queue, pc, stack })
  | .collectEvidenceXStep payer onYes onNo cause chosenX? chosenIds? =>
    match chosenX?, chosenIds? with
    | some (some 0), _ =>
      let g1 := (g.record (GameEvent.collectedEvidence g.turnNumber payer (some cause)))
        |>.logMsg s!"{g.playerName payer} collects evidence 0"
      let (g2, st') := deliverStepOutcomeOverride g1 stack { chosenNumber := 0, succeeded := true }
      let ctx' := { ctx with chosenX := 0, lastKnownPower := some 0 }
      if onYes != .noop then (g2, { ctx := ctx', queue := #[onYes], pc := 0, stack := st' })
      else (g2, { ctx := ctx', queue, pc, stack := st' })
    | some (some x), none =>
      let pick : CostPick :=
        .custom (.exile (.totalManaValueAtLeast (.const (Int.ofNat x)))
          .yourGraveyard (.filter (.isKind .card)) true)
      let cands := g.costPickCandidates payer ctx.sourceId pick
      if !g.costPicksPayable payer ctx.sourceId #[pick] then
        let g1 := g.logMsg s!"{g.playerName payer} can't collect evidence {x}"
        if onNo != .noop then (g1, { ctx, queue := #[onNo], pc := 0, stack })
        else (g1, { ctx, queue, pc, stack })
      else
        let g1 := g.beginResolutionChoice payer
          (.chooseObjects {
            candidates := cands
            prompt := s!"collect evidence {x} (exile cards with total mana value {x} or greater from your graveyard)"
            policy := .costPick pick ctx.sourceId (canDecline := false)
            defaultPick := .first cands.size
            action := .resumeInterp
            liveZone? := some .graveyard
          })
          s!"{g.playerName payer} chooses cards to exile for collect evidence {x}"
        (g1, { ctx, queue, pc, stack := stack.push (.ext (.collectEvidenceXStep payer onYes onNo cause (some (some x)) none)) })
    | some (some x), some ids =>
      if ids.isEmpty then
        if onNo != .noop then (g, { ctx, queue := #[onNo], pc := 0, stack })
        else (g, { ctx, queue, pc, stack })
      else
        let g1 := g.withBatch (some cause) fun g => Id.run do
          let mut g := g
          for oid in ids do
            if (g.findObject? oid).isSome then
              let (g', _) := g.move oid .exile none (verb := some .exile) (actor := some payer) (cause := some cause)
              g := g'
          return g
        let exiledIds := ids.filterMap fun oid => (g1.followMovedToZone? oid (· == .exile)).map (·.id)
        let g2 := (g1.record (GameEvent.collectedEvidence g1.turnNumber payer (some cause)))
          |>.logMsg s!"{g1.playerName payer} collects evidence {x}"
        let (g3, st') := deliverStepOutcomeOverride g2 stack
          { objects := exiledIds, movedCount := exiledIds.size, chosenNumber := Int.ofNat x, succeeded := true }
        let ctx' := { ctx with chosenX := x, lastKnownPower := some (Int.ofNat x), costPaidObjects := exiledIds }
        if onYes != .noop then (g3, { ctx := ctx', queue := #[onYes], pc := 0, stack := st' })
        else (g3, { ctx := ctx', queue, pc, stack := st' })
    | _, _ =>
      let g1 := if g.stillInGame payer then g.logMsg s!"{g.playerName payer} declines to collect evidence" else g
      let (g2, st') := deliverStepOutcomeOverride g1 stack { succeeded := false }
      if onNo != .noop then (g2, { ctx, queue := #[onNo], pc := 0, stack := st' })
      else (g2, { ctx, queue, pc, stack := st' })
  | .afterExploreScry oid lki? scryRem cause =>
    let explorer? := (g.findObject? oid).filter (·.isOnBattlefield)
    let effLki? := if explorer?.isNone then lki?.orElse (fun _ => g.lastKnownBefore? oid) else none
    let explorerCtrl :=
      match explorer? with
      | some o => (g.controllerOf o).getD ctx.controller
      | none =>
        (effLki?.bind (fun eo => eo.controller.orElse (fun _ => some eo.owner))).getD ctx.controller
    if scryRem > 0 && g.stillInGame explorerCtrl then
      let g1 := g.beginScry explorerCtrl 1
      (g1, { ctx, queue, pc, stack := stack.push (.ext (.afterExploreScry oid effLki? (scryRem - 1) cause)) })
    else
      let (g1, cont?) := execExploreOne g ctx explorer? effLki? cause (skipScry := true)
      let stack' := match cont? with | some c => stack.push c | none => stack
      (g1, { ctx, queue, pc, stack := stack' })
  | .gainControlChosenPlayer objIds dur cause chosen? =>
    match chosen?.filter g.stillInGame with
    | none => (g, { ctx, queue, pc, stack })
    | some newCtrl =>
      let live := objIds.filterMap fun oid =>
        (g.findObject? oid).filter fun o => o.isOnBattlefield || o.zone == .stack
      let priorCtrls : Array PlayerId :=
        live.foldl (fun acc o =>
          match g.controllerOf o with
          | some c => if acc.contains c then acc else acc.push c
          | none => acc) #[]
      let g1 := g.withBatch (some cause) fun g =>
        live.foldl (fun g o =>
          match g.findObject? o.id with
          | some cur =>
            if cur.isOnBattlefield || cur.zone == .stack then
              (g.createEffect (.layered (.objects #[cur.id]) (.control newCtrl) dur) (cause := some cause)).logMsg
                s!"{g.playerName newCtrl} gains control of {g.name cur}"
            else g
          | none => g) g
      let (g2, st') := deliverStepOutcomeOverride g1 stack
        { objects := live.map (·.id), players := priorCtrls, succeeded := !live.isEmpty }
      (g2, { ctx, queue, pc, stack := st' })
  | .auraSwapAttachPlayer srcId handCardId cause chosen? =>
    match chosen? with
    | none =>
      let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
      (g1, { ctx, queue, pc, stack := st' })
    | some hostP =>
      let (g1, doneOk?) := g.executeAuraSwap ctx.controller srcId handCardId none (some hostP) cause
      match doneOk? with
      | some ok =>
        let (g2, st') := deliverStepOutcomeOverride g1 stack { succeeded := ok }
        (g2, { ctx, queue, pc, stack := st' })
      | none =>
        (g1, { ctx, queue, pc, stack })
  | .auraSwapAttachAny srcId handCardId objHosts plHosts cause chosenIdx? =>
    match chosenIdx? with
    | none =>
      let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
      (g1, { ctx, queue, pc, stack := st' })
    | some idx =>
      if hObj : idx < objHosts.size then
        let (g1, doneOk?) := g.executeAuraSwap ctx.controller srcId handCardId (some objHosts[idx]) none cause
        match doneOk? with
        | some ok =>
          let (g2, st') := deliverStepOutcomeOverride g1 stack { succeeded := ok }
          (g2, { ctx, queue, pc, stack := st' })
        | none =>
          (g1, { ctx, queue, pc, stack })
      else
        let pIdx := idx - objHosts.size
        if hPl : pIdx < plHosts.size then
          let (g1, doneOk?) := g.executeAuraSwap ctx.controller srcId handCardId none (some plHosts[pIdx]) cause
          match doneOk? with
          | some ok =>
            let (g2, st') := deliverStepOutcomeOverride g1 stack { succeeded := ok }
            (g2, { ctx, queue, pc, stack := st' })
          | none =>
            (g1, { ctx, queue, pc, stack })
        else
          let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], movedCount := 0, succeeded := false }
          (g1, { ctx, queue, pc, stack := st' })
  | .eachPlayerChoosesCreatureTypeStep order idx chosen cause delivered? =>
    let (nextIdx, chosen') :=
      match delivered? with
      | some sub =>
        let acc := if chosen.contains sub then chosen else chosen.push sub
        (idx + 1, acc)
      | none => (idx, chosen)
    let findNext : Option (Nat × PlayerId) := Id.run do
      for h : i in [nextIdx:order.size] do
        let p := order[i]'h.upper
        if g.stillInGame p then return some (i, p)
      return none
    match findNext with
    | some (curIdx, p) =>
      let bfTypes := g.battlefieldCreatureTypes
      let pref := g.chooseCreatureTypeFor p
      let types :=
        if bfTypes.isEmpty then #[pref]
        else if bfTypes.contains pref then #[pref] ++ bfTypes.filter (· != pref)
        else bfTypes
      let g1 := g.beginResolutionChoice p
        (.chooseOption (.subtype types false "choose a creature type"))
        s!"{g.playerName p} chooses a creature type"
      (g1, { ctx, queue, pc, stack := stack.push (.ext (.eachPlayerChoosesCreatureTypeStep order curIdx chosen' cause none)) })
    | none =>
      let (g1, st') := deliverStepOutcomeOverride g stack { chosenSubtypes := chosen', succeeded := !chosen'.isEmpty }
      (g1, { ctx, queue, pc, stack := st' })
  | .joinForcesPayManaStep order idx totalPaid cause chosenX? =>
    let (nextIdx, total') :=
      match chosenX? with
      | some paid? => (idx + 1, totalPaid + paid?.getD 0)
      | none => (idx, totalPaid)
    let findNext : Option (Nat × PlayerId) := Id.run do
      for h : i in [nextIdx:order.size] do
        let p := order[i]'h.upper
        if g.stillInGame p then return some (i, p)
      return none
    match findNext with
    | some (curIdx, p) =>
      let g1 := g.beginResolutionChoice p
        (.chooseOption (.payManaX { symbols := #[.x] } "choose how much mana to pay for Join forces (0 or more), or decline"))
        s!"{g.playerName p} may pay any amount of mana (Join forces)"
      (g1, { ctx, queue, pc, stack := stack.push (.ext (.joinForcesPayManaStep order curIdx total' cause none)) })
    | none =>
      let (g1, st0) := deliverStepOutcomeOverride g stack { chosenNumber := Int.ofNat total', succeeded := true }
      if total' > 0 then
        let drawPairs := (g1.apnapOrder.filter g1.stillInGame).map (·, total')
        (g1, { ctx, queue, pc, stack := st0.push (.afterDiscardHandDrawLoop drawPairs cause) })
      else
        (g1, { ctx, queue, pc, stack := st0 })
  | .eachExileUntilNonlandLoop order idx hits missed cause pendingTop? =>
    Id.run do
      let mut g := g
      let mut curIdx := idx
      let mut curHits := hits
      let mut curMissed := missed
      let mut pend := pendingTop?
      while curIdx < order.size do
        let some p := order[curIdx]? | break
        if !g.stillInGame p then
          curIdx := curIdx + 1
          curMissed := #[]
          pend := none
          continue
        let mut hitFound := false
        if let some top := pend then
          pend := none
          match g.followMovedToZone? top (· == .exile) with
          | some moved =>
            g := g.logMsg s!"{g.playerName p} exiles {g.name moved}"
            if !g.isLand moved then
              curHits := curHits.push (p, moved.id)
              hitFound := true
            else
              curMissed := curMissed.push moved.id
          | none => pure ()
        while !hitFound do
          let lib := ((g.findPlayer? p).map (·.library)).getD #[]
          if hne : 0 < lib.size then
            let top := lib[lib.size - 1]'(by omega)
            let (g', _) := g.move top .exile none (verb := some .exile) (actor := some p) (cause := some cause)
            g := g'
            if g.sbaPaused then
              return (g, { ctx, queue, pc, stack := stack.push (.ext (.eachExileUntilNonlandLoop order curIdx curHits curMissed cause (some top))) })
            match g.followMovedToZone? top (· == .exile) with
            | some moved =>
              g := g.logMsg s!"{g.playerName p} exiles {g.name moved}"
              if !g.isLand moved then
                curHits := curHits.push (p, moved.id)
                hitFound := true
              else
                curMissed := curMissed.push moved.id
            | none => break
          else
            break
        let restIds := curMissed
        curIdx := curIdx + 1
        curMissed := #[]
        if !restIds.isEmpty && g.stillInGame p then
          g := g.finishInspectLibraryRest p .bottomRandom restIds cause
          if g.pending != .none || g.afterRandom != .none || g.sbaPaused then
            return (g, { ctx, queue, pc, stack := stack.push (.ext (.eachExileUntilNonlandLoop order curIdx curHits #[] cause none)) })
      if curHits.isEmpty then
        let (g1, st') := deliverStepOutcomeOverride g stack { objects := #[], succeeded := false }
        return (g1, { ctx, queue, pc, stack := st' })
      else
        let (g1, st') := deliverStepOutcomeOverride g stack { objects := curHits.map Prod.snd, succeeded := true }
        return (g1, { ctx, queue, pc, stack := st'.push (.ext (.eachExileUntilNonlandCastStep curHits cause)) })
  | .eachExileUntilNonlandCastStep remaining cause =>
    Id.run do
      let mut rem := remaining
      while !rem.isEmpty do
        let some (p, hitId) := rem[0]? | break
        rem := rem.extract 1 rem.size
        if g.stillInGame p then
          if let some o := g.findObject? hitId then
            if o.zone == .exile && !g.isLand o then
              let nm := g.name o
              let g1 := g.beginResolutionChoice p
                (.castDuringResolution {
                  eligible := #[hitId]
                  withoutPaying := true
                  acceptSingle := true
                  defaultTryCast := false
                  agentTryCast := true
                  filter := .fromExileNonland
                  prompt := s!"may cast {nm} without paying its mana cost, or decline"
                })
                s!"{g.playerName p} may cast {nm} without paying its mana cost"
              let st' := if rem.isEmpty then stack else stack.push (.ext (.eachExileUntilNonlandCastStep rem cause))
              return (g1, { ctx, queue, pc, stack := st' })
      return (g, { ctx, queue, pc, stack })
  | .chooseSecondPlayerStep first rem cause delivered? =>
    match delivered? with
    | some picked =>
      if picked != first && g.stillInGame picked then
        let (g1, st') := deliverStepOutcomeOverride g stack { players := #[first, picked], succeeded := true }
        (g1, { ctx, queue, pc, stack := st' })
      else
        let cands := rem.filter fun q => q != picked && g.stillInGame q
        if h1 : cands.size = 1 then
          let p2 := cands[0]'(by omega)
          let (g1, st') := deliverStepOutcomeOverride g stack { players := #[picked, p2], succeeded := true }
          (g1, { ctx, queue, pc, stack := st' })
        else if cands.size > 1 then
          let g1 := g.beginResolutionChoice ctx.controller
            (.chooseOption (.player cands none "choose the second of two players"))
            s!"{g.playerName ctx.controller} chooses the second player"
          (g1, { ctx, queue, pc, stack := stack.push (.ext (.chooseSecondPlayerStep picked cands cause none)) })
        else
          let (g1, st') := deliverStepOutcomeOverride g stack { players := #[picked], succeeded := false }
          (g1, { ctx, queue, pc, stack := st' })
    | none =>
      let (g1, st') := deliverStepOutcomeOverride g stack { players := #[], succeeded := false }
      (g1, { ctx, queue, pc, stack := st' })
  | .afterDrawReveal pids startIdx effCause =>
    let (g1, ov) := finishDrawReveal g pids startIdx effCause
    let (g2, st') :=
      if ov == {} then
        Id.run do
          let mut i := stack.size
          while i > 0 do
            i := i - 1
            if h : i < stack.size then
              if let .bindClose v sIdx eid body _ := stack[i]'h then
                return (g1, stack.set i (.bindClose v sIdx eid body (some {})) h)
          return deliverStepOutcomeOverride g1 stack ov
      else
        deliverStepOutcomeOverride g1 stack ov
    (g2, { ctx, queue, pc, stack := st' })
  | .afterMillInspect remainingPlayers count startEventIdx spec cause =>
    let env := interpEnv g ctx
    let (g1, ov?, cs) := execMillInspectStep g env ctx remainingPlayers count startEventIdx spec cause
    let (g2, st') :=
      match ov? with
      | some ov => deliverStepOutcomeOverride g1 stack ov
      | none => (g1, stack)
    (g2, { ctx, queue, pc, stack := st' ++ cs })
  | .sinProdderStep srcId? srcSnap? owner cardId opps idx cause pendingDamage? answer? =>
    match pendingDamage? with
    | some (dmgTarget, mv) =>
      let g1 :=
        if mv > 0 && g.stillInGame dmgTarget then
          let srcObj? := srcId?.bind g.findObject?
          g.dealDamageToPlayer dmgTarget (Int.ofNat mv)
            (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
        else g
      (g1, { ctx, queue, pc, stack })
    | none =>
      if answer? == some true && idx > 0 then
        match opps[idx - 1]? with
        | some prevOpp =>
          let (mv, cName) :=
            match g.findObject? cardId with
            | some card => (g.objectManaValue card, g.name card)
            | none => (0, "the revealed card")
          let g1 := g.logMsg s!"{g.playerName prevOpp} chooses to put {cName} into {g.playerName owner}'s graveyard"
          let (g2, _) :=
            if (g1.findObject? cardId).any (fun o => o.zone == .library owner) then
              g1.move cardId (.graveyard owner) none (verb := some .put) (actor := some owner) (cause := some cause)
            else (g1, cardId)
          if g2.sbaPaused then
            let st' := stack.push (.ext (.sinProdderStep srcId? srcSnap? owner cardId opps idx cause (some (prevOpp, mv)) none))
            (g2, { ctx, queue, pc, stack := st' })
          else
            let g3 :=
              if mv > 0 && g2.stillInGame prevOpp then
                let srcObj? := srcId?.bind g2.findObject?
                g2.dealDamageToPlayer prevOpp (Int.ofNat mv)
                  (source := srcObj?) (sourceSnap := srcSnap?) (cause := some cause)
              else g2
            (g3, { ctx, queue, pc, stack })
        | none => (g, { ctx, queue, pc, stack })
      else
        let nextOpp? : Option (Nat × PlayerId) := Id.run do
          for h : k in [idx : opps.size] do
            let opp := opps[k]'h.upper
            if g.stillInGame opp then return some (k, opp)
          return none
        match nextOpp? with
        | some (k, opp) =>
          let (mv, cName) :=
            match g.findObject? cardId with
            | some card => (g.objectManaValue card, g.name card)
            | none => (0, "the revealed card")
          let srcName :=
            (srcId?.bind g.findObject? |>.map g.name).orElse (fun _ => srcSnap?.map (·.name)) |>.getD "it"
          let g1 := g.beginResolutionChoice opp
            (.chooseBool s!"put {cName} into {g.playerName owner}'s graveyard and have {srcName} deal {mv} damage to you (accept), or decline"
              (defaultAns := .decline) (kind := .interp))
            s!"{g.playerName opp} may have {g.playerName owner} put {cName} into their graveyard"
          let st' := stack.push (.ext (.sinProdderStep srcId? srcSnap? owner cardId opps (k + 1) cause none none))
          (g1, { ctx, queue, pc, stack := st' })
        | none =>
          if g.stillInGame owner then
            match (g.findObject? cardId).filter (fun o => o.zone == .library owner) with
            | some card =>
              let cName := g.name card
              let (g1, _) := g.move cardId (.hand owner) none (cause := some cause)
              (g1.logMsg s!"{g1.playerName owner} puts {cName} into their hand", { ctx, queue, pc, stack })
            | none => (g, { ctx, queue, pc, stack })
          else (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContLoopTail (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState :=
  match cont with
  | .ext sub =>
    stepInterpContExt g ctx queue pc stack sub
  | .afterSoulbondPair .. | .afterLilianaChoosePile .. | .vexingDevilStep ..
  | .desecrationDemonStep .. | .killingWaveStep .. | .afterMadnessCastDecline ..
  | .afterSiegeProtectorChoice .. | .limDulsVaultLoop .. | .limDulsVaultTop .. =>
    stepInterpContInr g ctx queue pc stack cont
  | .afterSheHulkDamage .. | .afterPutToBattlefield .. | .afterExileReturnBriefly ..
  | .afterReturnTappedEndStepExile .. | .logIfCountersIncreased ..
  | .exploreAfterLandMove .. | .exploreOfferGraveyard ..
  | .afterExploreLoop .. | .afterAddManaLoop .. | .afterConniveLoop ..
  | .afterAmassLoop .. | .afterBlightLoop .. | .afterScryLoop .. | .afterSurveilLoop ..
  | .afterFatesealLoop ..
  | .afterProliferateLoop .. | .afterTimeTravelLoop .. | .afterDiscoverPlayersLoop ..
  | .afterFlipCoinLoop .. | .afterRollDieLoop ..
  | .afterCounterStackMatchingLoop .. | .afterConjureLoop .. | .afterPopulateLoop ..
  | .afterCumulativeUpkeepAgeCounter .. | .afterDiscardHandBatch ..
  | .afterDiscardHandDrawLoop .. =>
    stepInterpContLoopSimple g ctx queue pc stack cont
  | .afterRandomObject .. | .afterRandomIndex .. | .repeatWhileCheck ..
  | .councilsDilemmaVote .. | .willOfTheCouncilVote .. | .payAnyLifeStep .. | .payPlayerCountersStep .. | .payManaXStep .. =>
    stepInterpContLoopRandomVote g ctx queue pc stack cont
  | .repeatPayLifeTokensRound .. | .afterRepeatPayLifeTokens .. | .temptingOfferTokensStep .. =>
    stepInterpRepeatPayLife g ctx queue pc stack cont
  | .afterExileAsManyAsYouChoose .. | .afterFaceDownFaceUpPileChoice ..
  | .afterAbstractPerformanceCast .. | .afterInspectAttachEquipment .. =>
    stepInterpContLoopSoc g ctx queue pc stack cont
  | _ =>
    stepInterpContLoopMoveFlicker g ctx queue pc stack cont

@[noinline] private def stepInterpContCoreFlow (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState :=
  match cont with
  | .seqRest rest nextPc bumpEid =>
    let (g, ctx) :=
      if bumpEid && g.currentResolvingContext?.isSome then
        let id : EffectId := ⟨max 1 g.nextEffectId⟩
        (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id })
      else (g, ctx)
    (g, { ctx, queue := rest, pc := nextPc, stack })
  | .afterInspectSecondTake chooser ownersRem filter cnt dest mods rest cause revealTaken requireAtLeastOne pendingFirstPicks =>
    let env := interpEnv g ctx
    let allRem : Array ObjectId := ownersRem.foldl (fun acc (_, ls) => acc ++ ls) #[]
    let (lo0, hi) := evalInterpCountRange g env cnt
    let lo := if requireAtLeastOne && pendingFirstPicks.isEmpty then max lo0 1 else lo0
    let eligible := allRem.filter fun id =>
      (g.findObject? id).any fun o => EvalExpr.evalObjectPred g env (.live o) filter
    let pushRests (st : Array InterpCont) (skipIds : Array ObjectId) : Array InterpCont :=
      if rest == .leaveInPlace then st
      else
        let shuffle := rest == .shuffleIntoLibrary
        ownersRem.reverse.foldl (fun acc (ownerP, ownerLooked) =>
          if !g.stillInGame ownerP then acc
          else
            let pRest := ownerLooked.filter (!skipIds.contains ·)
            if pRest.isEmpty && !shuffle then acc
            else acc.push (.afterRevealUntil ownerP pRest shuffle #[] cause (some rest))) st
    if eligible.isEmpty || hi == 0 || !g.stillInGame chooser then
      if pendingFirstPicks.isEmpty then
        (g, { ctx, queue, pc, stack := pushRests stack #[] })
      else
        let (g1, st1) := stepInterpContPutLookedAndRest g ctx stack #[] chooser ownersRem dest mods rest cause revealTaken none none none false false pendingFirstPicks
        (g1, { ctx, queue, pc, stack := st1 })
    else
      let (g1, _, conts) := promptInspectTakeMatching g chooser ownersRem eligible lo hi dest mods rest cause revealTaken none
        (requireAtLeastOne := false) (pendingFirstPicks := pendingFirstPicks)
      (g1, { ctx, queue, pc, stack := stack ++ conts })
  | .afterExileUntilTotalMv p minMv totalMv exiled action chooser? cause pendingTop? =>
    let (g1, ov?, conts) := execExileUntilTotalMvLoop g ctx p minMv totalMv exiled action chooser? cause pendingTop?
    let (g2, stack) :=
      match ov? with
      | some ov => deliverStepOutcomeOverride g1 stack ov (appendObjects := false)
      | none => (g1, stack)
    (g2, { ctx, queue, pc, stack := stack ++ conts })
  | .afterDiscoverLoop p maxMv missed cause pendingFromId? =>
    let (g1, ov?, conts) := execDiscoverLoop g p maxMv missed cause pendingFromId?
    let (g2, stack) :=
      match ov? with
      | some ov => deliverStepOutcomeOverride g1 stack ov (appendObjects := true)
      | none => (g1, stack)
    let stack :=
      if conts.isEmpty then stack
      else
        let pushAbove := conts.any fun
          | .afterDiscoverLoop .. | .afterDiscoverCast .. => true
          | _ => false
        match stack.back? with
        | some (bc@(.bindClose ..)) =>
          if pushAbove then stack ++ conts else (stack.pop ++ conts).push bc
        | _ => stack ++ conts
    (g2, { ctx, queue, pc, stack })
  | .afterDiscoverCast p hitId missed cause maxMv =>
    let env := interpEnv g ctx
    if (g.findObject? hitId).any (·.zone == .exile) then
      let (g1, (cs, paused)) := g.withBatchReturn (some cause) fun g =>
        let (g', cs) := execMoveLoopStep g env ctx #[hitId] (.hand .owner) .put {} cause
        (g', (cs, g'.sbaPaused))
      let (g2, stack1) :=
        if !missed.isEmpty then
          if paused || !cs.isEmpty then
            (g1, stack.push (.afterRevealUntil p missed false #[] cause))
          else
            (g1.restBottomCards p missed false (cause := some cause), stack)
        else (g1, stack)
      let g3 := g2.record (GameEvent.discovered g2.turnNumber p maxMv cause)
      (g3, { ctx, queue, pc, stack := if cs.isEmpty then stack1 else stack1 ++ cs })
    else if !missed.isEmpty then
      let g1 := g.restBottomCards p missed false (cause := some cause)
      let g2 := g1.record (GameEvent.discovered g1.turnNumber p maxMv cause)
      (g2, { ctx, queue, pc, stack })
    else
      let g1 := g.record (GameEvent.discovered g.turnNumber p maxMv cause)
      (g1, { ctx, queue, pc, stack })
  | .bindClose v startEventIdx stepEffectId body override? =>
    let outcome := g.summarizeStepOutcome startEventIdx stepEffectId override? (controller? := some ctx.controller)
    let g := g.change (.bindStepOutcome v outcome)
    let shareCause : Bool :=
      match body with
      | .installEffect (.createDelayedTrigger ..) => true
      | .life (.lose _ (.aggregate .sum (.stat .manaValue) (.stepObjects _))) => true
      | .player (.drawCards _ (.stepMetric .movedCount _)) => true
      | .ifCond _ (.moveZone (.stepObjects _) ..) _ => true
      | _ => false
    let (g, ctx) :=
      if shareCause then (g, { ctx with oneShotEffectId := stepEffectId })
      else if g.currentResolvingContext?.isSome then
        let id : EffectId := ⟨max 1 g.nextEffectId⟩
        (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id })
      else (g, { ctx with oneShotEffectId := ⟨0⟩ })
    -- CR 603.12: A reflexive "When you do, ..." trigger directly following a bound action
    -- triggers only if that action actually happened (`outcome.succeeded`).
    let skipFailedRefl : Bool :=
      !outcome.succeeded && match body with | .queueReflexiveTrigger _ => true | _ => false
    if skipFailedRefl then
      (g, { ctx, queue, pc, stack })
    else
      (g, { ctx, queue := #[body], pc := 0, stack })
  | .ifStepSucceeded startEventIdx stepEffectId onTrue onFalse bindVar? =>
    let outcome := g.summarizeStepOutcome startEventIdx stepEffectId none (controller? := some ctx.controller)
    let (g, ctx) :=
      if g.currentResolvingContext?.isSome then
        let id : EffectId := ⟨max 1 g.nextEffectId⟩
        (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id })
      else (g, { ctx with oneShotEffectId := ⟨0⟩ })
    if outcome.succeeded then
      let g := match bindVar? with | some v => g.change (.bindStepOutcome v outcome) | none => g
      if onTrue != .noop then (g, { ctx, queue := #[onTrue], pc := 0, stack })
      else (g, { ctx, queue, pc, stack })
    else if onFalse != .noop then
      (g, { ctx, queue := #[onFalse], pc := 0, stack })
    else (g, { ctx, queue, pc, stack })
  | .unlinkExileAfterMove srcIds movedIds =>
    (unlinkExileIds g srcIds movedIds, { ctx, queue, pc, stack })
  | .forEachPlayerRest v players body =>
    let living := players.filter g.stillInGame
    match living[0]? with
    | none => (g, { ctx, queue, pc, stack })
    | some p =>
      let rem := living.extract 1 living.size
      let stack := if !rem.isEmpty then stack.push (.forEachPlayerRest v rem body) else stack
      (g.change (.bindStepOutcome v { players := #[p], succeeded := true }),
        { ctx, queue := #[body], pc := 0, stack })
  | .forEachObjectRest v objects body =>
    match objects[0]? with
    | none => (g, { ctx, queue, pc, stack })
    | some oid =>
      let rem := objects.extract 1 objects.size
      let stack := if !rem.isEmpty then stack.push (.forEachObjectRest v rem body) else stack
      (g.change (.bindStepOutcome v { objects := #[oid], succeeded := true }),
        { ctx, queue := #[body], pc := 0, stack })
  | .repeatRest remaining body =>
    if remaining > 0 then
      let stack := if remaining > 1 then stack.push (.repeatRest (remaining - 1) body) else stack
      (g, { ctx, queue := #[body], pc := 0, stack })
    else (g, { ctx, queue, pc, stack })
  | _ => (g, { ctx, queue, pc, stack })

@[noinline] private def stepInterpContChoiceFlow (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (cont : InterpCont) : Game × InterpState :=
  match cont with
  | .onBoolChoice onYes onNo answer? times thenIf? =>
    if answer?.getD false then
      match thenIf? with
      | some follow =>
        let id : EffectId := ⟨max 1 g.nextEffectId⟩
        (g.change (.nextEffectId (id.raw + 1)),
          { ctx := { ctx with oneShotEffectId := id }
            queue := #[onYes], pc := 0
            stack := stack.push (.ifStepSucceeded g.events.size id follow .noop none) })
      | none =>
        let (ctx, stack) :=
          match onYes with
          | .queueReflexiveTrigger refl =>
            let usesEventAmt :=
              ({ expr := {
                  shortCircuit := id
                  onValueExpr := fun v acc => acc || (v == .eventAmount) }
                : AstFold Bool }).foldEffect false refl.effect
            if usesEventAmt || times > 1 then
              ({ ctx with lastKnownPower := some (Int.ofNat times) }, stack)
            else (ctx, stack)
          | _ =>
            (ctx, if times > 1 then stack.push (.repeatRest (times - 1) onYes) else stack)
        (g, { ctx, queue := #[onYes], pc := 0, stack })
    else match onNo with
      | .noop => (g, { ctx, queue, pc, stack })
      | _ => (g, { ctx, queue := #[onNo], pc := 0, stack })
  | .chooseBranch branches _ chosenIdx? recordUnused? =>
    match chosenIdx? with
    | none => (g, { ctx, queue, pc, stack })
    | some idx =>
      let (g, canRun) :=
        match recordUnused? with
        | some (srcId, lifetime) =>
          let chosen := if lifetime then g.modesChosenEver srcId else g.modesChosenThisTurn srcId
          if chosen.contains idx || chosen.size >= branches.size then
            let allDesc := if branches.size == 3 then "all three modes" else "all modes"
            (g.logMsg s!"{allDesc} have been chosen. The ability is removed from the stack with no effect", false)
          else if (g.findObject? srcId).any GameObject.isOnBattlefield then
            (g.record (GameEvent.triggerModeChosen g.turnNumber srcId idx (lifetime := lifetime)), true)
          else (g, true)
        | none => (g, true)
      if canRun then
        match branches[idx]? with
        | some br => (g, { ctx, queue := #[br], pc := 0, stack })
        | none => (g, { ctx, queue, pc, stack })
      else (g, { ctx, queue, pc, stack })
  | .unlessPays _ ifUnpaid paid? =>
    if !(paid?.getD false) then (g, { ctx, queue := #[ifUnpaid], pc := 0, stack })
    else (g, { ctx, queue, pc, stack })
  | .whirlwindDenialStep cost remaining unpaid current? paid? =>
    let unpaid :=
      match current? with
      | some (_, curOid) =>
        if !(paid?.getD false) && !unpaid.contains curOid then unpaid.push curOid
        else unpaid
      | none => unpaid
    let costTxt : String :=
      match cost.soleGenericMana? with
      | some n => s!"\{{n}}"
      | none => cost.toNotation
    Id.run do
      let mut unpaidAcc := unpaid
      for hi : i in [0 : remaining.size] do
        let (payer, oid) := remaining[i]'hi.upper
        if let some o := g.findObject? oid then
          if o.zone == .stack then
            if !g.stillInGame payer then
              if !unpaidAcc.contains oid then unpaidAcc := unpaidAcc.push oid
            else
              let tail := remaining.extract (i + 1) remaining.size
              let oName := g.name o
              let stack' := stack.push (.whirlwindDenialStep cost tail unpaidAcc (some (payer, oid)) none)
              let g1 := g.beginResolutionChoice payer
                (.chooseBool s!"pay {costTxt} for {oName} (or decline)"
                  (cost? := some cost) (defaultAns := .payManaForAgent)
                  (kind := .interp true (some oid)))
                s!"{g.playerName payer} may pay {costTxt} for {oName}"
              return (g1, { ctx, queue := #[], pc := 0, stack := stack' })
      -- All opponents have chosen; counter every unpaid spell/ability simultaneously in one batch.
      if unpaidAcc.isEmpty then
        return (g, { ctx, queue, pc, stack })
      else
        let cause := interpCause g ctx
        let g1 := g.withBatch (some cause) fun g =>
          unpaidAcc.foldl (fun g oid =>
            if (g.findObject? oid).any (·.zone == .stack) then
              g.counterStackSpell oid (controller := some ctx.controller)
            else g) g
        return (g1, { ctx, queue, pc, stack })
  | .afterOptionalCost who cost onYes onNo startEventIdx maxExtra accepted? paidTimes =>
    if accepted?.getD false then
      let outcome := g.summarizeStepOutcome startEventIdx ⟨0⟩ none (controller? := some ctx.controller)
      let g :=
        if cost.items.any (fun | .forage => true | _ => false) then
          let env := interpEnv g ctx
          let forager := (EvalExpr.evalPlayer g env who)[0]?.getD ctx.controller
          g.record (GameEvent.foraged g.turnNumber forager (cause := some (interpCause g ctx)))
        else g
      let g := match cost.bindVar? with | some bv => g.change (.bindStepOutcome bv outcome) | none => g
      let isSacCost := cost.items.any fun | .sacrifice .. => true | _ => false
      let isPayLifeCost := cost.items.any fun | .payLife _ => true | _ => false
      let isObjCost := cost.items.any fun | .exile .. | .sacrifice .. | .discard .. => true | _ => false
      let ctx :=
        if isSacCost && !outcome.objects.isEmpty then
          { ctx with
            lastKnownPower := some outcome.sumPower
            costPaidObjects := if ctx.costPaidObjects.isEmpty then outcome.objects else ctx.costPaidObjects }
        else if isObjCost && !outcome.objects.isEmpty && ctx.costPaidObjects.isEmpty then
          { ctx with costPaidObjects := outcome.objects }
        else if isPayLifeCost && outcome.lifeChanged > 0 then { ctx with lastKnownPower := some outcome.lifeChanged }
        else ctx
      let ctx :=
        if isObjCost && !outcome.objects.isEmpty && ctx.triggerSubjectId.isNone then
          { ctx with triggerSubjectId := outcome.objects[0]?, triggerSubjectIds := outcome.objects }
        else ctx
      let isOneOrMoreCost := cost.items.any fun
        | .discard .oneOrMore _ | .sacrifice .oneOrMore _ | .exile .oneOrMore .. => true
        | _ => false
      let (ctx, stack) :=
        match onYes with
        | .queueReflexiveTrigger refl =>
          let usesEventAmt :=
            ({ expr := {
                shortCircuit := id
                onValueExpr := fun v acc => acc || (v == .eventAmount) }
              : AstFold Bool }).foldEffect false refl.effect
          let lkp :=
            if isOneOrMoreCost then some (Int.ofNat outcome.objects.size)
            else if isSacCost || isPayLifeCost then ctx.lastKnownPower
            else if usesEventAmt || paidTimes > 1 then some (Int.ofNat paidTimes)
            else ctx.lastKnownPower
          ({ ctx with lastKnownPower := lkp }, stack)
        | _ =>
          let stack :=
            if paidTimes > 1 then stack.push (.repeatRest (paidTimes - 1) onYes)
            else if maxExtra > 0 then stack.push (.repeatOptional who (some cost) onYes maxExtra)
            else stack
          (ctx, stack)
      (g, { ctx, queue := #[onYes], pc := 0, stack })
    else
      match onNo with
      | .noop => (g, { ctx, queue, pc, stack })
      | _ => (g, { ctx, queue := #[onNo], pc := 0, stack })
  | .repeatOptional who cost? onYes remaining =>
    if remaining > 0 then
      (g, { ctx, queue := #[.optional who cost? onYes .noop remaining], pc := 0, stack })
    else (g, { ctx, queue, pc, stack })
  | .afterChoosePileSplitter pileChooser looked chosenDest otherDest cause chosenSplitter? =>
    let liveLooked := looked.filter fun id => (g.findObject? id).isSome
    if liveLooked.isEmpty then (g, { ctx, queue, pc, stack })
    else
      let splitter? :=
        chosenSplitter?.filter g.stillInGame
          |>.orElse (fun _ => g.firstLivingOpponent? ctx.controller)
      match splitter? with
      | some sp =>
        let owner := (liveLooked[0]?.bind g.findObject?).map (·.owner) |>.getD ctx.controller
        let (g1, conts) := promptSplitPiles g owner sp pileChooser liveLooked chosenDest otherDest cause
        (g1, { ctx, queue, pc, stack := stack ++ conts })
      | none =>
        if g.stillInGame pileChooser then
          let env := interpEnv g ctx
          let (g1, cs) := g.withBatchReturn (some cause) fun g =>
            execMoveLoopStep g env ctx liveLooked chosenDest .put {} cause
          (g1, { ctx, queue, pc, stack := if cs.isEmpty then stack else stack ++ cs })
        else (g, { ctx, queue, pc, stack })
  | .afterChooseExtrapolateOpponent rev cardA cardB chosenOpp? =>
    let oppId? :=
      chosenOpp?.filter g.stillInGame
        |>.orElse (fun _ => g.firstLivingOpponent? rev)
    match oppId? with
    | some oppId =>
      let g1 := g.beginResolutionChoice oppId
        (.chooseObjects {
          candidates := #[cardA, cardB]
          prompt := "choose one of the revealed cards"
          policy := .range 1 1 false
          defaultPick := .first 1
          action := .extrapolatePick rev
          subjectPlayer? := some rev
        })
        s!"{g.playerName oppId} chooses one of them"
      (g1, { ctx, queue, pc, stack })
    | none => (g, { ctx, queue, pc, stack })
  | .afterChooseSeqPickOpponent chooser owner remaining picks byOpp rest cause chosenOpp? =>
    let oppId? :=
      chosenOpp?.filter g.stillInGame
        |>.orElse (fun _ => g.firstLivingOpponent? ctx.controller)
    let env := interpEnv g ctx
    let (g1, cs) := stepSequentialPick g env ctx (some chooser) owner remaining picks rest cause byOpp oppId?
    (g1, { ctx, queue, pc, stack := if cs.isEmpty then stack else stack ++ cs })
  | .afterSplitPilePick pile1 pile2 chosenDest otherDest cause choosePile1? chooser? =>
    let pickedPile1 := choosePile1?.getD true
    let chosenPile := (if pickedPile1 then pile1 else pile2).filter fun id => (g.findObject? id).isSome
    let otherPile := (if pickedPile1 then pile2 else pile1).filter fun id => (g.findObject? id).isSome
    if !chosenPile.isEmpty || !otherPile.isEmpty then
      let g := g.logMsg s!"{g.playerName (chooser?.getD ctx.controller)} chooses Pile {if pickedPile1 then 1 else 2}"
      let env := interpEnv g ctx
      let stack := if !otherPile.isEmpty then stack.push (.afterMoveLoop otherPile otherDest .put {} cause) else stack
      if !chosenPile.isEmpty then
        let (g1, cs) := g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx chosenPile chosenDest .put {} cause
        (g1, { ctx, queue, pc, stack := if cs.isEmpty then stack else stack ++ cs })
      else (g, { ctx, queue, pc, stack })
    else (g, { ctx, queue, pc, stack })
  | _ => (g, { ctx, queue, pc, stack })

/-- Execute one popped `InterpCont` continuation frame in the resumable
instruction machine. -/
def stepInterpCont (g : Game) (ctx : InterpCtx) (queue : Array Instruction)
    (pc : Nat) (stack : Array InterpCont) (cont : InterpCont) :
    Game × InterpState :=
  match cont with
  | .seqRest .. | .afterInspectSecondTake .. | .afterDiscoverLoop .. | .afterDiscoverCast .. | .bindClose ..
  | .ifStepSucceeded .. | .unlinkExileAfterMove .. | .forEachPlayerRest ..
  | .forEachObjectRest .. | .repeatRest .. =>
    stepInterpContCoreFlow g ctx queue pc stack cont
  | .onBoolChoice .. | .chooseBranch .. | .unlessPays .. | .whirlwindDenialStep .. | .afterOptionalCost ..
  | .repeatOptional .. | .afterChoosePileSplitter .. | .afterChooseExtrapolateOpponent ..
  | .afterChooseSeqPickOpponent .. | .afterSplitPilePick .. =>
    stepInterpContChoiceFlow g ctx queue pc stack cont
  | .onObjectsChoice action chosen? =>
    stepInterpContObjectsChoice g ctx queue pc stack action chosen?
  | .collectPlayersChoice mode currentPlayer? rest chosen deliveredObjects? deliveredBool? =>
    let (g1, stack1) :=
      match mode with
      | .worldsPutCreatures exiledVar =>
        stepInterpContCollectWorldsPut g ctx stack mode currentPlayer? rest chosen deliveredObjects? exiledVar
      | .putFromHand pred maxPer optional =>
        stepInterpContCollectPutFromHand g ctx stack mode currentPlayer? rest chosen deliveredObjects?
          pred maxPer optional
      | .sacrificeCreatures pred allowEmptyMsg createBeastFor? temptFor? passiveLog count =>
        stepInterpContCollectSacrifice g ctx stack mode currentPlayer? rest chosen deliveredObjects?
          pred allowEmptyMsg createBeastFor? temptFor? passiveLog count
      | .discardCards lo hi afterBatch? objs? filter? extremeMetric? =>
        stepInterpContCollectDiscard g ctx stack mode currentPlayer? rest chosen deliveredObjects?
          lo hi afterBatch? objs? filter? extremeMetric?
      | .mayWheel drawCount =>
        stepInterpContCollectMayWheel g ctx stack mode currentPlayer? rest chosen deliveredBool? drawCount
      | .mayWheelShuffleGy drawCount => Id.run do
        let mut g := g
        let mut stack := stack
        let mut allChosen := chosen
        if let some prevP := currentPlayer? then
          if deliveredBool?.getD false && g.stillInGame prevP then
            allChosen := allChosen.push (prevP, #[])
        let mut rem := rest
        let mut prompted := false
        while !prompted do
          let some pid := rem[0]? | break
          rem := rem.extract 1 rem.size
          if g.stillInGame pid then
            stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
            g := g.beginResolutionChoice pid
              (.chooseBool s!"may shuffle your hand and graveyard into your library and draw {drawCount} cards, or decline"
                (defaultAns := .decline) (kind := .interp))
              s!"{g.playerName pid} may shuffle their hand and graveyard into their library and draw {drawCount} cards"
            prompted := true
        if !prompted then
          let acceptedLiving := (allChosen.map Prod.fst).filter g.stillInGame
          if !acceptedLiving.isEmpty then
            let cause := interpCause g ctx
            let toMove : Array (PlayerId × Array ObjectId) := acceptedLiving.filterMap fun q =>
              match g.findPlayer? q with
              | none => none
              | some pl =>
                let ids := (pl.hand ++ pl.graveyard).filter fun id =>
                  (g.findObject? id).any isDiscardableCard
                if ids.isEmpty then none else some (q, ids)
            if !toMove.isEmpty then
              g := g.withBatch (some cause) fun g =>
                toMove.foldl (fun g (q, ids) =>
                  let g := ids.foldl (fun g id =>
                    (g.move id (.library q) none (verb := some .shuffleIntoLibrary)
                      (actor := some q) (cause := some cause)).1) g
                  g.logMsg s!"{g.playerName q} shuffles their hand and graveyard into their library") g
            stack := stack.push (.afterMultiPlayerBatch (.shuffleThenWheelDraws drawCount acceptedLiving acceptedLiving))
        return (g, stack)
      | .discardHalfHand roundUp => Id.run do
        let mut g := g
        let mut stack := stack
        let mut allChosen := chosen
        if let some prevP := currentPlayer? then
          let picked := deliveredObjects?.getD #[]
          if g.stillInGame prevP then
            allChosen := allChosen.push (prevP, picked)
        let mut rem := rest
        let mut prompted := false
        while !prompted do
          let some pid := rem[0]? | break
          rem := rem.extract 1 rem.size
          if g.stillInGame pid then
            let hand := g.discardableHandIds pid
            let nReq := if roundUp then (hand.size + 1) / 2 else hand.size / 2
            if nReq == 0 then
              allChosen := allChosen.push (pid, #[])
            else if hand.size ≤ nReq then
              allChosen := allChosen.push (pid, hand)
            else
              stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
              g := g.beginResolutionChoice pid
                (.chooseObjects {
                  candidates := hand
                  prompt := s!"discard {nReq} card(s)"
                  policy := .range nReq nReq false
                  defaultPick := .last nReq
                  action := .resumeInterp
                  acceptDiscardAlias := true
                  liveZone? := some .hand
                })
                s!"{g.playerName pid} chooses {nReq} card(s) to discard"
              prompted := true
        if !prompted then
          let livingChosen := allChosen.filter (fun (pid, _) => g.stillInGame pid)
          let pairs := livingChosen.foldl (fun acc (pid, ids) => acc ++ ids.map (fun id => (pid, id))) #[]
          let cause := interpCause g ctx
          if !pairs.isEmpty then
            g := g.withBatch (some cause) fun g =>
              g.discardMultiHandIdsLoop pairs (logEach := true) (cause := some cause)
        return (g, stack)
      | .sacrificeHalfPermanents pred roundUp => Id.run do
        let mut g := g
        let mut stack := stack
        let mut allChosen := chosen
        let env := interpEnv g ctx
        if let some prevP := currentPlayer? then
          let picked := deliveredObjects?.getD #[]
          if g.stillInGame prevP && !picked.isEmpty then
            allChosen := allChosen.push (prevP, picked)
        let mut rem := rest
        let mut prompted := false
        while !prompted do
          let some pid := rem[0]? | break
          rem := rem.extract 1 rem.size
          if g.stillInGame pid then
            let allPerms := (g.permanentsOf pid).filter fun o =>
              pred == .anyObject || EvalExpr.evalObjectPred g env (.live o) pred
            let nTotal := allPerms.size
            let nReqRaw := if roundUp then (nTotal + 1) / 2 else nTotal / 2
            let sacCands := (allPerms.filter fun o =>
              !g.cantSacrificeObject pid o (causeCtrl? := some ctx.controller)).map (·.id)
            let nReq := min nReqRaw sacCands.size
            if nReq == 0 then
              pure ()
            else if sacCands.size ≤ nReq then
              allChosen := allChosen.push (pid, sacCands)
            else
              stack := stack.push (.collectPlayersChoice mode (some pid) rem allChosen)
              g := g.beginResolutionChoice pid
                (.chooseObjects {
                  candidates := sacCands
                  prompt := s!"sacrifice {nReq} permanent(s)"
                  policy := .range nReq nReq false
                  defaultPick := .first nReq
                  action := .resumeInterp
                  acceptSacrificeAlias := true
                  liveZone? := some .battlefield
                })
                s!"{g.playerName pid} chooses {nReq} permanent(s) to sacrifice"
              prompted := true
        if !prompted then
          let allIds := allChosen.foldl (fun acc (_, ids) => acc ++ ids) #[]
          let pairs := allIds.filterMap fun id =>
            match g.findObject? id with
            | some o =>
              let ctrl := (g.controllerOf o).getD o.owner
              if o.isOnBattlefield && !g.cantSacrificeObject ctrl o then some (ctrl, id) else none
            | none => none
          if !pairs.isEmpty then
            let preBf := g.battlefield
            let cause? :=
              if ctx.oneShotEffectId.raw > 0 || ctx.sourceId.isSome then some (interpCause g ctx)
              else none
            g := g.withBatch cause? fun g =>
              g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := cause?)
        return (g, stack)
      | .searchLibraryPerPlayer counts filter tapped shuffle =>
        stepInterpContCollectSearchLibrary g ctx stack mode currentPlayer? rest chosen deliveredObjects?
          counts filter tapped shuffle
      | .returnExtremePerm pred isMax metric =>
        stepInterpContCollectReturnExtreme g ctx stack mode currentPlayer? rest chosen deliveredObjects?
          pred isMax metric
    (g1, { ctx, queue, pc, stack := stack1 })
  | .afterMultiPlayerBatch kind =>
    stepInterpContMultiPlayerBatch g ctx queue pc stack kind
  | other =>
    stepInterpContLoopTail g ctx queue pc stack other

/-- CR 702.182a: Resuming `.bindClose v startEventIdx stepEffectId (.permanent op) override?` in
`stepInterpCont` summarizes the bound step's outcome, stores it under `v`, allocates a fresh
`oneShotEffectId` when resolving, and queues `#[.permanent op]`. -/
theorem stepInterpCont_bindClose_permanent (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (v : VarId) (startEventIdx : Nat) (stepEffectId : EffectId) (op : PermanentOp)
    (override? : Option StepOutcome) :
    stepInterpCont g ctx queue pc stack (.bindClose v startEventIdx stepEffectId (.permanent op) override?) =
      let outcome := g.summarizeStepOutcome startEventIdx stepEffectId override? (controller? := some ctx.controller)
      let g := g.change (.bindStepOutcome v outcome)
      let (g, ctx) :=
        if g.currentResolvingContext?.isSome then
          let id : EffectId := ⟨max 1 g.nextEffectId⟩
          (g.change (.nextEffectId (id.raw + 1)), { ctx with oneShotEffectId := id })
        else (g, { ctx with oneShotEffectId := ⟨0⟩ })
      (g, { ctx, queue := #[.permanent op], pc := 0, stack }) := by
  unfold stepInterpCont stepInterpContCoreFlow
  simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- CR 702.182a / CR 301.5c / CR 701.3a–b: Resuming `.onObjectsChoice (.attachObjectToChosen attId) chosen?`
in `stepInterpCont` resolves the first chosen host ID and `attId`, calling `g.attachSourceToWithExpiry liveAtt liveHost`
when both remain phased-in battlefield permanents and leaving `g` unchanged otherwise. -/
theorem stepInterpCont_onObjectsChoice_attachObjectToChosen (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (attId : ObjectId) (chosen? : Option (Array ObjectId)) :
    stepInterpCont g ctx queue pc stack (.onObjectsChoice (.attachObjectToChosen attId) chosen?) =
      let ids := chosen?.getD #[]
      let g1 :=
        match ids[0]?.bind g.findObject?, g.findObject? attId with
        | some liveHost, some liveAtt =>
          if liveAtt.isOnBattlefield && liveHost.isOnBattlefield then
            g.attachSourceToWithExpiry liveAtt liveHost
          else g
        | _, _ => g
      (g1, { ctx, queue, pc, stack }) := by
  unfold stepInterpCont stepInterpContObjectsChoice stepInterpContObjectsBoardStack
  dsimp only [Id.run, pure]
  cases h1 : (chosen?.getD #[])[0]?.bind g.findObject? with
  | none => rfl
  | some liveHost =>
    cases h2 : g.findObject? attId with
    | none => rfl
    | some liveAtt =>
      dsimp only
      cases hbf : (liveAtt.isOnBattlefield && liveHost.isOnBattlefield) <;>
        simp only [Bool.false_eq_true, ↓reduceIte]

/-- Resuming `.onBoolChoice onYes .noop answer? times thenIf?` when declined (`answer? = some false`
or `answer? = none`) leaves `g`, `queue`, `pc`, and `stack` unchanged. -/
theorem stepInterpCont_onBoolChoice_decline_noop (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (onYes : Instruction) (answer? : Option Bool) (times : Nat) (thenIf? : Option Instruction)
    (hdec : answer?.getD false = false) :
    stepInterpCont g ctx queue pc stack (.onBoolChoice onYes .noop answer? times thenIf?) =
      (g, { ctx, queue, pc, stack }) := by
  unfold stepInterpCont stepInterpContChoiceFlow
  simp [hdec]

/-- Resuming `.afterOptionalCost who cost onYes onNo startIdx 0 (some true) 1` when `onYes` is not a
reflexive trigger queues `#[onYes]` as the next interpreter instruction (CR 118.12 / CR 702.59a). -/
theorem stepInterpCont_afterOptionalCost_accepted_queue (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (who : PlayerExpr) (cost : CostSpec) (onYes onNo : Instruction) (startIdx : Nat) :
    (stepInterpCont g ctx queue pc stack
      (.afterOptionalCost who cost onYes onNo startIdx 0 (some true) 1)).2.queue = #[onYes] := by
  unfold stepInterpCont stepInterpContChoiceFlow
  cases onYes <;> simp

/-- Resuming `.afterOptionalCost who cost onYes onNo startIdx maxExtra accepted? paidTimes` when
declined (`accepted?.getD false = false`) with `onNo ≠ .noop` queues `#[onNo]` (CR 118.12 / CR 702.59a). -/
theorem stepInterpCont_afterOptionalCost_declined (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (who : PlayerExpr) (cost : CostSpec) (onYes onNo : Instruction)
    (startIdx maxExtra : Nat) (accepted? : Option Bool) (paidTimes : Nat)
    (hdec : accepted?.getD false = false) (hne : onNo ≠ .noop) :
    stepInterpCont g ctx queue pc stack
      (.afterOptionalCost who cost onYes onNo startIdx maxExtra accepted? paidTimes) =
      (g, { ctx, queue := #[onNo], pc := 0, stack }) := by
  unfold stepInterpCont stepInterpContChoiceFlow
  cases onNo with
  | noop => exact absurd rfl hne
  | _ => simp [hdec]

/-- CR 118.12 / CR 702.123a: Resuming `.afterOptionalCost who (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self)) .noop onNo startIdx 0 (some true) 1`
leaves `g`, `ctx`, and `stack` completely unchanged and queues `#[.noop]` (skipping `onNo`). -/
theorem stepInterpCont_afterOptionalCost_accepted_putCounters_noop (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (who : PlayerExpr) (n : Nat) (ck : CounterKind) (onNo : Instruction) (startIdx : Nat) :
    stepInterpCont g ctx queue pc stack
      (.afterOptionalCost who
        (CostSpec.ofItem (.putCounters (.const (Int.ofNat n)) ck .self))
        .noop onNo startIdx 0 (some true) 1) =
      (g, { ctx, queue := #[.noop], pc := 0, stack }) := by
  unfold stepInterpCont stepInterpContChoiceFlow CostSpec.ofItem
  have h1 : (#[CostItem.putCounters (.const (Int.ofNat n)) ck .self].any
      fun | .forage => true | _ => false) = false := by
    rw [← Array.any_toList]; rfl
  have h2 : (#[CostItem.putCounters (.const (Int.ofNat n)) ck .self].any
      fun | .sacrifice .. => true | _ => false) = false := by
    rw [← Array.any_toList]; rfl
  have h3 : (#[CostItem.putCounters (.const (Int.ofNat n)) ck .self].any
      fun | .payLife _ => true | _ => false) = false := by
    rw [← Array.any_toList]; rfl
  have h4 : (#[CostItem.putCounters (.const (Int.ofNat n)) ck .self].any
      fun | .exile .. | .sacrifice .. | .discard .. => true | _ => false) = false := by
    rw [← Array.any_toList]; rfl
  simp only [Option.getD_some, h1, h2, h3, h4, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
  rfl

/-- CR 702.86a / CR 701.21a / CR 101.2: Resuming `.onObjectsChoice (.sacrificeObjects chooser cause) chosen?`
in `stepInterpCont` filters `chosen?` to phased-in battlefield permanents that `chooser` is permitted
to sacrifice under `causeCtrl? := some ctx.controller`, and sacrifices them simultaneously via
`sacrificePermanentsLoop` (leaving `g` unchanged when no chosen ID remains valid). -/
theorem stepInterpCont_onObjectsChoice_sacrificeObjects (g : Game) (ctx : InterpCtx)
    (queue : Array Instruction) (pc : Nat) (stack : Array InterpCont)
    (chooser : PlayerId) (cause : EventCause) (chosen? : Option (Array ObjectId)) :
    stepInterpCont g ctx queue pc stack (.onObjectsChoice (.sacrificeObjects chooser cause) chosen?) =
      let ids := chosen?.getD #[]
      let validIds := ids.filter fun id =>
        (g.findObject? id).any fun o =>
          o.isOnBattlefield && !g.cantSacrificeObject chooser o (causeCtrl? := some ctx.controller)
      let g1 :=
        if !validIds.isEmpty then
          let preBf := g.battlefield
          let pairs := validIds.map fun id => (chooser, id)
          g.withBatch (some cause) fun g =>
            g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause)
        else g
      (g1, { ctx, queue, pc, stack }) := by
  unfold stepInterpCont stepInterpContObjectsChoice stepInterpContObjectsBoardStack
  dsimp only [Id.run, pure]
  cases ((chosen?.getD #[]).filter fun id =>
      (g.findObject? id).any fun o =>
        o.isOnBattlefield && !g.cantSacrificeObject chooser o (causeCtrl? := some ctx.controller)).isEmpty <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

end Game
end Mtg.Engine
