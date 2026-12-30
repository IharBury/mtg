import Mtg.Engine.Game.CastExtras
import Mtg.Engine.Game.Interpreter.Common
import Mtg.Engine.Game.ResolutionEffects
import Mtg.Engine.Game.ResolutionHelpers
import Mtg.Engine.Game.SacrificeDiscard

/-!
# Interpreter `moveZone` Post-Move, Flicker & Exile-Cast Helpers (`Game.Interpreter.MoveZoneHelpers`)

Post-move battlefield entry/transform/exile/library placement helpers,
immediate flicker loops, `moveOneObject`/`execMoveLoopStep`, and
`offerResolutionCastOrPlay` / `finishCopyAndCastCopies` /
`execCopyAndCastExileOnly`, allowing `Interpreter.Player`, `Interpreter.Stack`,
`Interpreter.ContStep`, and `Interpreter.MoveZone` to compile in parallel.
-/

namespace Mtg.Engine
namespace Game

def applyEnterModsToMoved (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (enteredId : ObjectId) (mods : MoveMods) (cause : EventCause) : Game :=
  match g.findObject? enteredId with
  | none => g
  | some entered =>
    if !entered.isOnBattlefield then g
    else
      let g :=
        if mods.linkToSource then
          match ctx.sourceId with
          | some sid =>
            if (g.findObject? sid).isSome then g.changeObject sid (.pushLinkedObject enteredId) else g
          | none => g
        else g
      let g :=
        if mods.goaded then
          g.record (GameEvent.designation g.turnNumber (g.snapshot entered)
            (.goaded ctx.controller false) true (cause := cause))
        else g
      -- `enterTypeMod?` (returnedAsArtifact, additionalSubtype, and `.typeMod tm`)
      -- is installed inside `putOntoBattlefield` via `enterMods` before snapshot/ETB triggers.
      let g :=
        match mods.enterColorMod? with
        | some cm =>
          let effColors? : Option ColorSet :=
            match cm.useStepColor? with
            | some vIdx =>
              (g.currentStepEnv.find? (·.1 == ⟨vIdx⟩)).bind (·.2.chosenColor?) |>.map ColorSet.singleton
            | none => some cm.colors
          match effColors? with
          | some cols =>
            g.createEffect (.layered (.objects #[enteredId])
              (.colors cm.mode cols cm.removeColors) .indefinite) (cause := some cause)
          | none => g
        | none => g
      -- `enterAsEnchant?` is installed inside `putOntoBattlefield` via `enterMods`
      -- (`.enchantRestriction`) so it is active during CR 614.12 / 303.4f,i ETB checks.
      let g :=
        match mods.blocking? with
        | some atkExpr =>
          match (g.findObject? enteredId).filter (·.isOnBattlefield) with
          | some curEnt =>
            if !g.isCreature curEnt then g
            else
              let entCtrl := (g.controllerOf curEnt).getD curEnt.owner
              match (resolveLiveObjects g env atkExpr).find? (fun a =>
                a.isOnBattlefield && a.status.attacking &&
                  let defP := g.defendingPlayerOf a
                  defP == entCtrl || g.areTeammates defP entCtrl) with
              | some atk =>
                let g := g.changeObject atk.id (.blocked true)
                let curBlk := (g.findObject? enteredId).map (·.status.blocking) |>.getD #[]
                let nextBlk := if curBlk.contains atk.id then curBlk else curBlk.push atk.id
                (g.changeObject enteredId (.blocking nextBlk)).logMsg
                  s!"{g.name curEnt} enters the battlefield blocking {g.name atk}"
              | none => g
          | none => g
        | none => g
      let g :=
        match mods.attachTo? with
        | some hostExpr =>
          match (resolveLiveObjects g env hostExpr)[0]? with
          | some host =>
            if host.isOnBattlefield then
              match g.findObject? enteredId with
              | some curEnt =>
                if curEnt.attachedTo != some host.id then g.attachSourceTo curEnt host else g
              | none => g
            else g
          | none => g
        | none => g
      let g :=
        match mods.attachToPlayer? with
        | some pExpr =>
          match (EvalExpr.evalPlayer g env pExpr).find? g.stillInGame with
          | some hostP =>
            match g.findObject? enteredId with
            | some curEnt =>
              if curEnt.attachedToPlayer != some hostP then g.attachAuraToPlayer curEnt hostP (cause := some cause) else g
            | none => g
          | none => g
        | none => g
      let g :=
        if !mods.enterKeywordsUntilEot.isEmpty then
          g.createEffect (.layered (.objects #[enteredId])
            (.abilities { keywords := mods.enterKeywordsUntilEot } .none) .untilEndOfTurn)
            (cause := some cause)
        else g
      let g :=
        if mods.exileIfWouldLeaveBattlefield then
          let rspec : ReplacementSpec := {
            id := { kind := .exileIfLeavesBattlefield, object := some enteredId }
            source := ctx.sourceId.orElse (fun _ => some enteredId)
            controller := some ctx.controller
            affectedPlayer := entered.owner
            kind := .exileIfLeavesBattlefield enteredId
          }
          g.createEffect (.replacement rspec (.whileInZone enteredId .battlefield)) (cause := some cause)
        else g
      let g :=
        match mods.delayedReturn? with
        | some (.toZoneAtStep step dest) =>
          let v : VarId := ⟨g.currentStepEnv.size + 1⟩
          let stepEnv : Array (VarId × StepOutcome) := #[(v, { objects := #[enteredId], succeeded := true })]
          let retVerb : ZoneVerb :=
            match dest with
            | .hand _ => .returnToHand
            | .exile => .exile
            | _ => .put
          let eff : Effect := { body := .moveZone (.stepObjects v) dest retVerb {} }
          let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? enteredId)
          g.registerDelayedTrigger {
            controller := ctx.controller, source := src, kind := .atNextStep step eff,
            cause, stepEnv, instruction? := some eff.body
          }
        | _ => g
      g

/-- Prompt `ctx.controller` to optionally transform `enteredId` when `mods.mayTransformOnEnter`
is set and the permanent is a transformable DFC on the battlefield (CR 701.28 / 712). -/
def maybePromptTransformEntered (g : Game) (ctx : InterpCtx)
    (enteredId : ObjectId) (mods : MoveMods) (cause : EventCause) :
    Game × Option InterpCont :=
  if !mods.mayTransformOnEnter || !g.stillInGame ctx.controller then (g, none)
  else
    match g.findObject? enteredId with
    | some o =>
      if o.isOnBattlefield && (g.baseCard o).otherFace.isSome && !g.cantTransformFull o then
        let g := g.beginResolutionChoice ctx.controller
          (.chooseBool "transform it (accept), or decline"
            (defaultAns := .decline) (sourceId := some o.id))
          s!"{g.playerName ctx.controller} may transform {g.name o}"
        (g, some (.afterMayTransform o.id cause))
      else (g, none)
    | none => (g, none)

def finishPutToBattlefield (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (fromId : ObjectId) (fromGyOrExile : Bool) (mods : MoveMods) (cause : EventCause) :
    Game × Option InterpCont :=
  match g.followMovedToZone? fromId (· == .battlefield) with
  | none => (g, none)
  | some entered =>
    let g := applyEnterModsToMoved g env ctx entered.id mods cause
    match g.findObject? entered.id with
    | some ent =>
      if ent.isOnBattlefield then
        let returnedAsArtifact :=
          mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
        let verbTxt := if fromGyOrExile then "returns to" else "enters"
        let tappedTxt := if mods.tapped then " tapped" else ""
        let ownerTxt := if fromGyOrExile then " under its owner's control" else ""
        let ctrTxt :=
          if mods.enterCounters.isEmpty then ""
          else
            let parts := mods.enterCounters.toList.map fun (k, _) => s!"a {k.oracleName} counter"
            s!" and enters with {String.intercalate ", " parts}"
        let loseTxt := if mods.enterLoseAllAbilities then " and loses all abilities" else ""
        let msg :=
          if returnedAsArtifact then s!"{g.name ent} returns as an artifact"
          else s!"{g.name ent} {verbTxt} the battlefield{tappedTxt}{ownerTxt}{ctrTxt}{loseTxt}"
        let g := g.logMsg msg
        let g := g.afterPermanentEnters ent
        if mods.mayTransformOnEnter then
          if g.sbaPaused || g.pending != .none then
            (g, some (.afterPutToBattlefield ent.id fromGyOrExile mods cause true))
          else
            maybePromptTransformEntered g ctx ent.id mods cause
        else (g, none)
      else (g, none)
    | none => (g, none)

/-- Finish post-exile metadata (`linkToSource`, non-`castNow` `grantPlayPerm?`,
and exile logging) once `fromId` has resolved into `.exile` (including after a
CR 616.1 replacement pause). -/
def finishExileMove (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (fromId : ObjectId) (cardName : String) (mods : MoveMods) (cause : EventCause) : Game :=
  let movedAll := g.followMovedAllToZone fromId (· == .exile)
  if movedAll.isEmpty then g
  else
    let g := movedAll.foldl (fun g moved =>
      let g :=
        if mods.linkToSource then
          match ctx.sourceId with
          | some sid =>
            let g := g.changeObject moved.id (.exiledBy (some sid))
            g.changeObject sid (.pushLeaveTriggerExile moved.id)
          | none => g
        else g
      let g :=
        if mods.grantSuspend &&
            !(g.evalLayer6Fast moved).kw.any (fun | .suspend _ _ => true | _ => false) then
          g.createEffect
            (.layered (.objects #[moved.id])
              (.abilities { keywords := #[.suspend 0 {}] } .none)
              (.whileInZone moved.id .exile))
            (cause := some cause)
        else g
      let g :=
        if mods.becomesPlotted && !moved.printed.isToken && !moved.isCopy then
          (g.record (GameEvent.becamePlotted g.turnNumber (g.snapshot moved)
            (actor := some ctx.controller) (cause := cause))).logMsg
            s!"{g.name moved} becomes plotted"
        else g
      let g :=
        if mods.becomesForetold && !moved.printed.isToken && !moved.isCopy then
          let foreteller := moved.owner
          let g := g.changeObject moved.id (.faceDown true)
          let g := g.changeObject moved.id (.foretoldTurn (some g.turnNumber))
          let g := g.changeObject moved.id (.foretoldBy (some foreteller))
          g.logMsg s!"{g.playerName foreteller} foretells a card face down (CR 702.143)"
        else g
      let g :=
        if mods.controllerMayLookAt && moved.status.faceDown then
          (g.record (GameEvent.lookedAt g.turnNumber ctx.controller #[moved.id] (cause := some cause))).logMsg
            s!"{g.playerName ctx.controller} looks at the face-down exiled card"
        else g
      let g :=
        match mods.hauntTarget? with
        | some htExpr =>
          if !moved.printed.isToken && !moved.isCopy then
            match (resolveLiveObjects g env htExpr).find? (·.isOnBattlefield) with
            | some haunted =>
              (g.changeObject moved.id (.hauntingId (some haunted.id))).logMsg
                s!"{g.name moved} haunts {g.name haunted}"
            | none => g
          else g
        | none => g
      if mods.exileUntilOpponentBecomesMonarch && !moved.printed.isToken then
        g.createEffect
          (.gameRule (.returnOnOpponentMonarch moved.id ctx.controller) (.whileInZone moved.id .exile))
          (cause := some cause)
      else g) g
    let g :=
      match ctx.sourceId with
      | some sid =>
        g.expireMatching (fun e => e.duration == .untilAnotherExiledWith sid) (cause := some cause)
      | none => g
    let g :=
      match mods.grantPlayPerm? with
      | some gp =>
        if gp.castNow then g else grantPlayPermToMoved g env fromId gp cause
      | none => g
    let isFaceDown := movedAll.any (·.status.faceDown)
    let impulseNextTurn := mods.grantPlayPerm?.any fun gp =>
      !gp.castNow && match gp.duration with
        | .untilEndOfNextTurnOf _ | .untilEndOfStepOnNextTurnOf _ _ => true
        | _ => false
    -- CR 406.3: Never publish the hidden card name in the public game log for face-down exiles.
    if isFaceDown then
      if impulseNextTurn then
        g.logMsg s!"{g.playerName ctx.controller} exiles a card face down and may play it until the end of their next turn"
      else
        g.logMsg "A card is exiled face down"
    else if impulseNextTurn then
      g.logMsg s!"{g.playerName ctx.controller} exiles {cardName} and may play it until the end of their next turn"
    else
      g.logMsg s!"{cardName} is exiled"

/-- Place a single object `o` into its owner's library (CR 400.3) at `pos` with
optional shuffle and logging. -/
def finishLibraryPlacement (g : Game) (env : EvalEnv) (o : GameObject)
    (whose : DestOwnerSpec) (pos : LibraryPosSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause) (suppressShuffle : Bool := false) : Game :=
  let _ := whose
  let dstP := o.owner
  let oName := g.name o
  if pos == .bottomRandom then
    g.requestOrderInto #[o.id] (.library dstP)
      s!"{g.playerName dstP} puts {oName} on the bottom of their library in a random order"
      (cause := some cause)
  else
    let willShuffle := mods.shuffleAfter || verb == .shuffleIntoLibrary || pos == .shuffledIn
    let lpos :=
      if willShuffle then .shuffledIn
      else EvalExpr.evalLibraryPos g env pos
    let (g, _) := g.move o.id (.library dstP) none (verb := some verb)
      (libraryPosition := some lpos) (cause := some cause)
    if willShuffle || lpos == .shuffledIn then
      let g :=
        if (g.followMovedToZone? o.id (· == .library dstP)).isSome then
          g.logMsg s!"{g.playerName dstP} shuffles {oName} into their library"
        else g
      if suppressShuffle then g else g.shuffleThen dstP .none
    else if (g.followMovedToZone? o.id (· == .library dstP)).isSome then
      let side := match lpos with | .top => "top" | .bottom => "bottom" | _ => "library"
      g.logMsg s!"{g.playerName dstP} puts {oName} on the {side} of their library"
    else g

def enterModsOfMoveMods (mods : MoveMods) : Array EnterMod := Id.run do
  let mut em : Array EnterMod := #[]
  if mods.enterLoseAllAbilities then em := em.push .loseAllAbilities
  if !mods.enterKeywords.isEmpty then em := em.push (.keywords mods.enterKeywords)
  if mods.enterAsManifest then em := em.push .manifest
  if mods.enterAsCloak then em := em.push .cloak
  if mods.enterFaceDown then em := em.push .faceDown
  if mods.enterFaceDownAsForestLand then em := em.push .faceDownForest
  if mods.enterFaceDownAsCyberman then em := em.push .faceDownCyberman
  if mods.assimilateOnEnter then em := em.push .assimilate
  if mods.enterAsPredefined? == some .treasure then em := em.push .onlyTreasureArtifact
  if let some tm := mods.enterTypeMod? then
    if tm.mode == .set && tm.types == #[.artifact] then
      pure ()
    else if tm.mode == .add && tm.types.isEmpty && tm.supertypes.isEmpty &&
        tm.removeTypes.isEmpty && tm.removeSubtypes.isEmpty && tm.removeSupertypes.isEmpty &&
        !tm.removeAllCreatureTypes && !tm.removeAllLandTypes then
      for s in tm.subtypes do
        em := em.push (.additionalSubtype s)
    else
      em := em.push (.typeMod tm)
  if mods.attacking then em := em.push .attacking
  if mods.onlyEnchantCreatures then em := em.push .onlyEnchantCreatures
  if let some slot := mods.enterAsEnchant? then em := em.push (.enchantRestriction slot)
  return em

def moveModsHasExtraEnterMods (mods : MoveMods) : Bool :=
  !mods.enterCounters.isEmpty || !mods.enterCountersIf.isEmpty || !mods.enterKeywords.isEmpty ||
    !mods.enterKeywordsUntilEot.isEmpty ||
    mods.enterLoseAllAbilities || mods.enterTypeMod?.isSome || mods.enterColorMod?.isSome ||
    mods.goaded || mods.attachTo?.isSome || mods.attachToPlayer?.isSome || mods.enterAsEnchant?.isSome || mods.enterAsPredefined?.isSome ||
    mods.enterFaceDown || mods.enterAsManifest || mods.assimilateOnEnter ||
    mods.mayEnterFaceDown || mods.enterFaceDownAsForestLand || mods.enterFaceDownAsCyberman ||
    mods.attacking || mods.blocking?.isSome || mods.enterTappedAndAttackingIf?.isSome ||
    mods.mayTransformOnEnter || mods.enterTransformed || mods.onlyEnchantCreatures

def finishReturnTappedEndStepExile (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (cardName : String) (cause : EventCause)
    (tapped : Bool := true) (mods : MoveMods := {}) : Game :=
  match g.followMovedToZone? fromId (· == .battlefield) with
  | none => g
  | some entered =>
    if entered.isOnBattlefield then
      let env := interpEnv g ctx
      let g := applyEnterModsToMoved g env ctx entered.id mods cause
      let tappedTxt := if tapped then " tapped" else ""
      let g := g.logMsg s!"{cardName} returns to the battlefield{tappedTxt} under {g.playerName dstP}'s control"
      let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? entered.id)
      let g := g.registerDelayedTrigger { controller := dstP, source := src, kind := .endStepExile entered.id, cause }
      match g.findObject? entered.id with
      | some ent => if ent.isOnBattlefield then g.afterPermanentEnters ent else g
      | none => g
    else g

def finishReturnImmediate (g : Game) (ctx : InterpCtx) (fromId : ObjectId)
    (mods : MoveMods) (exileAtEndStep : Bool) (cause : EventCause) : Game :=
  match g.followMovedToZone? fromId (· == .battlefield) with
  | none => g
  | some entered =>
    if entered.isOnBattlefield then
      let env := interpEnv g ctx
      let g := applyEnterModsToMoved g env ctx entered.id mods cause
      let g :=
        if exileAtEndStep then
          let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? entered.id)
          g.registerDelayedTrigger { controller := ctx.controller, source := src, kind := .endStepExile entered.id, cause }
        else g
      match g.findObject? entered.id with
      | some ent => if ent.isOnBattlefield then g.afterPermanentEnters ent else g
      | none => g
    else g

def execImmediateFlickerExileLoop (g : Game) (ctx : InterpCtx)
    (remaining allItems : Array ImmediateFlickerItem) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for i in [0:remaining.size] do
    if let some item := remaining[i]? then
      match g.findObject? item.origId with
      | some o =>
        if o.zone != .exile then
          let (g', _) := g.move item.origId .exile none (cause := some cause)
          g := g'
          if g.sbaPaused then
            let rem := remaining.extract (i + 1) remaining.size
            if !rem.isEmpty then
              g := g.chainTask (.interp {
                ctx, queue := #[],
                stack := #[.afterImmediateFlickerExileLoop rem allItems mods exileAtEndStep briefLog cause] })
            return g
      | none => pure ()
  return g

def execImmediateFlickerReturnLoop (g : Game) (ctx : InterpCtx)
    (remaining allReturn : Array (ImmediateFlickerItem × ObjectId)) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause)
    (preBattlefield : Option (Array GameObject) := none) : Game := Id.run do
  let preBf := preBattlefield.getD g.battlefield
  let env := interpEnv g ctx
  let extraCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
    let n := (EvalExpr.evalValue g env ve).toNat
    if n > 0 then some (k, n) else none
  let returnedAsArtifact :=
    mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
  let enterMods := enterModsOfMoveMods mods
  let onlyFood := mods.enterAsPredefined? == some .food
  let mut g := g
  for i in [0:remaining.size] do
    if let some (item, movedId) := remaining[i]? then
      match g.findObject? movedId with
      | some o =>
        if o.zone == .exile && !o.printed.isToken then
          if item.enterTransformed && (g.baseCard o).otherFace.isNone then
            -- CR 712.11a: A card that isn't a double-faced card can't enter transformed and stays in exile.
            g := g.logMsg s!"{item.cardName} isn't a double-faced card and remains in exile (CR 712.11a)"
          else
            let atkOpts := if mods.attacking then g.legalEnteringAttackTargets item.dstP else #[]
            let (g', _) := g.putOntoBattlefield movedId item.dstP
              (tapped := item.tapped)
              (attacking := mods.attacking && !atkOpts.isEmpty)
              (attackingTarget := atkOpts[0]?)
              (returnedAsArtifact := returnedAsArtifact)
              (extraEntersWith := extraCounters)
              (onlyFoodArtifact := onlyFood)
              (nightBack := item.enterTransformed)
              (enterMods := enterMods)
              (preBattlefield := some preBf)
              (cause := some cause)
            g := g'
            if g.sbaPaused then
              let rem := remaining.extract (i + 1) remaining.size
              if !rem.isEmpty then
                g := g.chainTask (.interp {
                  ctx, queue := #[],
                  stack := #[.afterImmediateFlickerReturnLoop rem allReturn mods exileAtEndStep briefLog cause
                    (some preBf)] })
              return g
      | none => pure ()
  return g

def finishImmediateFlickerPostReturn (g : Game) (ctx : InterpCtx)
    (returned : Array (ImmediateFlickerItem × ObjectId)) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for k in [0:returned.size] do
    if let some (item, movedId) := returned[k]? then
      match g.followMovedToZone? movedId (· == .battlefield) with
      | some entered =>
        if entered.isOnBattlefield then
          let env := interpEnv g ctx
          g := applyEnterModsToMoved g env ctx entered.id mods cause
          if briefLog then
            let tappedTxt := if item.tapped then " tapped" else ""
            g := g.logMsg s!"{item.cardName} returns to the battlefield{tappedTxt} under {g.playerName item.dstP}'s control"
          if exileAtEndStep then
            let trigCtrl := if briefLog then item.dstP else ctx.controller
            let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? entered.id)
            g := g.registerDelayedTrigger { controller := trigCtrl, source := src, kind := .endStepExile entered.id, cause }
          match g.findObject? entered.id with
          | some ent =>
            if ent.isOnBattlefield then
              g := g.afterPermanentEnters ent
          | none => pure ()
          if g.sbaPaused then
            let rem := returned.extract (k + 1) returned.size
            if !rem.isEmpty then
              g := g.chainTask (.interp {
                ctx, queue := #[],
                stack := #[.afterImmediateFlickerPostReturn rem mods exileAtEndStep briefLog cause] })
            return g
      | none => pure ()
  return g

def startImmediateFlickerReturnBatch (g : Game) (ctx : InterpCtx)
    (allItems : Array ImmediateFlickerItem) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause) : Game × Array InterpCont := Id.run do
  let mut g := g
  let mut toReturn : Array (ImmediateFlickerItem × ObjectId) := #[]
  for item in allItems do
    let movedAll := g.followMovedAllToZone item.origId (· == .exile)
    if !movedAll.isEmpty && briefLog then
      g := g.logMsg s!"{item.cardName} is exiled"
    for moved in movedAll do
      if item.returnable && !moved.printed.isToken then
        toReturn := toReturn.push (item, moved.id)
  if toReturn.isEmpty then
    return (g, #[])
  let preBf := g.battlefield
  g := g.withBatch (some cause) fun g =>
    execImmediateFlickerReturnLoop g ctx toReturn toReturn mods exileAtEndStep briefLog cause
      (preBattlefield := some preBf)
  if g.sbaPaused then
    return (g, #[.afterImmediateFlickerPostReturn toReturn mods exileAtEndStep briefLog cause])
  else
    return (finishImmediateFlickerPostReturn g ctx toReturn mods exileAtEndStep briefLog cause, #[])

def finishExileReturnBriefly (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (cardName : String) (returnable : Bool) (cause : EventCause)
    (tapped : Bool := true) (mods : MoveMods := {}) : Game :=
  let movedAll := g.followMovedAllToZone fromId (· == .exile)
  if movedAll.isEmpty then g
  else if movedAll.size > 1 then
    let item : ImmediateFlickerItem := {
      origId := fromId, dstP, cardName, tapped, returnable
      enterTransformed := mods.enterTransformed
    }
    let (g1, conts) := startImmediateFlickerReturnBatch g ctx #[item] mods true true cause
    if conts.isEmpty then g1
    else g1.chainTask (.interp { ctx, queue := #[], stack := conts })
  else
    match movedAll[0]? with
    | none => g
    | some moved =>
      let g := g.logMsg s!"{cardName} is exiled"
      if returnable && !moved.printed.isToken then
        let env := interpEnv g ctx
        let extraCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
          let n := (EvalExpr.evalValue g env ve).toNat
          if n > 0 then some (k, n) else none
        let returnedAsArtifact :=
          mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
        let enterMods := enterModsOfMoveMods mods
        let (g, _) := g.putOntoBattlefield moved.id dstP
          (tapped := tapped) (returnedAsArtifact := returnedAsArtifact)
          (extraEntersWith := extraCounters)
          (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
          (nightBack := mods.enterTransformed)
          (enterMods := enterMods) (cause := some cause)
        if g.sbaPaused then
          g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterReturnTappedEndStepExile dstP moved.id cardName cause tapped mods] })
        else
          finishReturnTappedEndStepExile g ctx dstP moved.id cardName cause tapped mods
      else g

/-- True when `mods` puts (or allows the player to put) the moving card onto the
battlefield face down (CR 708.2 / 701.40 / 701.58), in which case instant and sorcery
cards may legally enter as face-down permanents. -/
def moveModsAllowsFaceDownEntry (mods : MoveMods) : Bool :=
  mods.enterFaceDown || mods.enterAsManifest || mods.enterAsCloak ||
    mods.enterFaceDownAsForestLand || mods.mayEnterFaceDown

/-- CR 304.4 / 307.4 / 400.4a / 712.11b: True when moving `o` onto `.battlefield`
under `dstP` with `mods` is blocked because the entering face (after `mods.enterTransformed`
or any applicable CR 616.1d `.entersBackFaceUp` replacement) is an instant or sorcery and
neither face-down entry nor a CR 616.1c copy replacement can produce a legal permanent face.
Used to avoid opening spurious Aura-host (`enterAsEnchant?`) or attack-target prompts
for cards that will remain in their previous zone. -/
def enteringMoveBlockedAsInstantOrSorcery (g : Game) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) : Bool :=
  if moveModsAllowsFaceDownEntry mods then false
  else if g.hasEnteringCopyReplacement o.printed dstP (some o.id) then false
  else if mods.enterTransformed then
    o.printed.otherFace.any cardFaceIsInstantOrSorcery
  else
    cardFaceIsInstantOrSorcery (g.effectiveEnteringFace o.printed dstP (some o.id))

def finishExileImmediateReturn (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (tapped : Bool) (mods : MoveMods) (exileAtEndStep : Bool)
    (cause : EventCause) : Game :=
  let movedAll := (g.followMovedAllToZone fromId (· == .exile)).filter (!·.printed.isToken)
  if movedAll.isEmpty then g
  else if mods.attacking && (g.legalEnteringAttackTargets dstP).size > 1 then
    let options := g.legalEnteringAttackTargets dstP
    let env := interpEnv g ctx
    let extraCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
      let n := (EvalExpr.evalValue g env ve).toNat
      if n > 0 then some (k, n) else none
    let returnedAsArtifact :=
      mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
    let enterMods := enterModsOfMoveMods mods
    let items := movedAll.map fun moved =>
      let itemOpts :=
        if g.enteringMoveBlockedAsInstantOrSorcery moved dstP mods then #[] else options
      EnteringAttackItem.card moved.id dstP ctx.controller tapped returnedAsArtifact
        extraCounters enterMods.toList .putOntoBattlefield itemOpts
        (nightBack := mods.enterTransformed)
    g.promptEnteringAttackItems items (cause := some cause)
  else if movedAll.size > 1 then
    let cardName := (movedAll[0]?.map g.name).getD ""
    let item : ImmediateFlickerItem := {
      origId := fromId, dstP, cardName, tapped, returnable := true
      enterTransformed := mods.enterTransformed
    }
    let (g1, conts) := startImmediateFlickerReturnBatch g ctx #[item] mods exileAtEndStep false cause
    if conts.isEmpty then g1
    else g1.chainTask (.interp { ctx, queue := #[], stack := conts })
  else
    match movedAll[0]? with
    | none => g
    | some moved =>
      let env := interpEnv g ctx
      let extraCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
        let n := (EvalExpr.evalValue g env ve).toNat
        if n > 0 then some (k, n) else none
      let returnedAsArtifact :=
        mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
      let enterMods := enterModsOfMoveMods mods
      if mods.attacking then
        let options := g.legalEnteringAttackTargets dstP
        let (g, _) := g.putOntoBattlefield moved.id dstP
          (tapped := tapped) (attacking := options.size == 1)
          (attackingTarget := options[0]?)
          (returnedAsArtifact := returnedAsArtifact)
          (extraEntersWith := extraCounters)
          (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
          (nightBack := mods.enterTransformed)
          (enterMods := enterMods) (cause := some cause)
        if g.sbaPaused then
          g.chainTask (.interp {
            ctx, queue := #[], stack := #[.afterReturnImmediate moved.id mods exileAtEndStep cause] })
        else
          finishReturnImmediate g ctx moved.id mods exileAtEndStep cause
      else
        let (g, _) := g.putOntoBattlefield moved.id dstP
          (tapped := tapped) (returnedAsArtifact := returnedAsArtifact)
          (extraEntersWith := extraCounters)
          (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
          (nightBack := mods.enterTransformed)
          (enterMods := enterMods) (cause := some cause)
        if g.sbaPaused then
          g.chainTask (.interp {
            ctx, queue := #[], stack := #[.afterReturnImmediate moved.id mods exileAtEndStep cause] })
        else
          finishReturnImmediate g ctx moved.id mods exileAtEndStep cause

/-- Move `o` onto `.battlefield` under already-resolved controller `dstP`, resolving
optional face-down entry (`mods.mayEnterFaceDown`) before Aura-host (`enterAsEnchant?`)
and entering-attack-target (`effAttacking`) choices so an instant or sorcery with
`mayEnterFaceDown` + `attacking` chooses its orientation first (face down proceeds to
defender choice and enters attacking; face up skips the defender prompt and stays in its
previous zone). -/
def moveOneObjectToBattlefield (g : Game) (env : EvalEnv) (ctx : InterpCtx) (o : GameObject)
    (dstP : PlayerId) (mods : MoveMods) (cause : EventCause)
    (coEnteringIds : Array ObjectId := #[]) :
    Game × Option InterpCont :=
  let oName := g.name o
  if mods.mayEnterFaceDown then
    let fromGyOrExile := match o.zone with | .graveyard _ | .exile => true | _ => false
    let g1 := g.beginResolutionChoice dstP
      (.chooseBool s!"return {oName} face down? (accept = face down, decline = face up)"
        (defaultAns := .decline) (kind := .interp))
      s!"{g.playerName dstP} chooses whether {oName} enters face up or face down"
    (g1, some (.ext (.mayEnterFaceDown o.id dstP fromGyOrExile { mods with mayEnterFaceDown := false } cause)))
  else
  match mods.enterAsEnchant? with
  | some enchantSlot =>
    let blockedInstantSorcery := g.enteringMoveBlockedAsInstantOrSorcery o dstP mods
    if o.printed.isToken || !g.stillInGame dstP || blockedInstantSorcery then
      let g1 :=
        if blockedInstantSorcery then
          g.logMsg s!"{oName} remains in its current zone (an instant or sorcery can't enter the battlefield; CR 304.4 / 307.4 / 400.4a)"
        else g
      ((g1.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g1, none)
    else
      let probeAura : GameObject := {
        o with
        controller := some dstP
        zone := .battlefield
        printed := { o.printed with types := #[.enchantment], subtypes := #[.aura] }
      }
      let legalHosts : Array ObjectId :=
        match enchantSlot.domain with
        | .object _ pred =>
          g.battlefield.filterMap fun h =>
            if h.id != o.id &&
                EvalExpr.evalObjectPred g { env with controller := dstP } (.live h) pred &&
                !g.protectedFrom h probeAura then
              some h.id
            else none
        | _ => #[]
      let fromGyOrExile := match o.zone with | .graveyard _ | .exile => true | _ => false
      if legalHosts.isEmpty then
        let g1 := g.logMsg s!"No legal permanent for {oName} to enchant; it remains in its zone (CR 303.4g)"
        ((g1.deliverStepOutcomeToInterp? { objects := #[], movedCount := 0, succeeded := false }).getD g1, none)
      else if legalHosts.size == 1 then
        (g, some (.ext (.enterAsEnchantStep o.id dstP fromGyOrExile mods cause (some legalHosts))))
      else
        let g1 := g.beginResolutionChoice dstP
          (.chooseObjects {
            candidates := legalHosts
            prompt := s!"choose a permanent for {oName} to enchant"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName dstP} chooses a permanent for {oName} to enchant"
        (g1, some (.ext (.enterAsEnchantStep o.id dstP fromGyOrExile mods cause none)))
  | none =>
  let baseCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
    let n := (EvalExpr.evalValue g env ve).toNat
    if n > 0 then some (k, n) else none
  let condCounters : CounterBag := mods.enterCountersIf.filterMap fun (pred, k, ve) =>
    -- CR 614.12: Evaluate entering-permanent predicates (e.g., Recommission + March of the
    -- Machines) against the hypothetical battlefield permanent so continuous effects apply.
    let curBf : GameObject :=
      { o with zone := .battlefield, controller := some dstP, defaultController := some dstP }
    if EvalExpr.evalObjectPred g env (.live curBf) pred then
      let n := (EvalExpr.evalValue g env ve).toNat
      if n > 0 then some (k, n) else none
    else none
  let extraCounters0 := condCounters.foldl (fun acc (k, n) => acc.add k n) baseCounters
  let extraCounters :=
    if mods.assimilateOnEnter then extraCounters0.add .plusOnePlusOne 1 else extraCounters0
  let returnedAsArtifact :=
    mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
  let condTapAtk :=
    mods.enterTappedAndAttackingIf?.any (fun pred => EvalExpr.evalObjectPred g env (.live o) pred)
  let effTapped := mods.tapped || condTapAtk
  let effAttacking := mods.attacking || condTapAtk
  let enterMods0 := enterModsOfMoveMods mods
  if mods.craftReturn && o.printed.otherFace.isNone then
    -- CR 702.167a / 712.11a: A card that isn't a double-faced card (e.g. a copy of a craft card)
    -- can't enter transformed and remains in exile.
    (g.logMsg s!"{oName} isn't a double-faced card and remains in exile (CR 712.11a)", none)
  else
  let enterMods1 :=
    if mods.craftReturn then
      let craftIds : Array ObjectId := Id.run do
        let mut ids : Array ObjectId := #[]
        if let some aid := g.resolvingAbility then
          for ev in g.events do
            match ev.change with
            | .rules (.zone (.moved before after _ .exile ..)) =>
              match ev.cause?.map EventCause.unreplaced with
              | some (.costPayment .exile _ (some fid)) =>
                if fid == aid && before.id != ctx.sourceId then
                  if let some exId := after.id then
                    if !ids.contains exId then
                      if (g.findObject? exId).any (fun eo => eo.zone == .exile && !eo.printed.isToken) then
                        ids := ids.push exId
              | _ => pure ()
            | _ => pure ()
        return ids
      if craftIds.isEmpty then enterMods0 else enterMods0.push (.craftedWith craftIds)
    else enterMods0
  let enterMods :=
    if condTapAtk && !mods.attacking then enterMods1.push .attacking else enterMods1
  let attachHostId? : Option ObjectId :=
    mods.attachTo?.bind fun hostExpr =>
      match (resolveLiveObjects g env hostExpr)[0]? with
      | some host => if host.isOnBattlefield then some host.id else none
      | none => none
  let attachHostPlayer? : Option PlayerId :=
    mods.attachToPlayer?.bind fun pExpr =>
      (EvalExpr.evalPlayer g env pExpr).find? g.stillInGame
  if effAttacking then
    let logKind : EnteringAttackLog :=
      if extraCounters.any (fun (k, _) => k == .finality) then .grimReaper
      else .putOntoBattlefield
    let options : Array AttackTarget :=
      if mods.sameDefenderAsCostPaid then
        -- CR 702.49a/c (Ninjutsu): enter attacking the same player, planeswalker, or battle
        -- the returned unblocked attacker was attacking; never substitute a free choice of
        -- defender when that original defender is no longer legal (ruling 6074).
        let legal := g.legalEnteringAttackTargets dstP
        let paidTarget? : Option AttackTarget :=
          (EvalExpr.evalObjects g env .costPaidObjects).findSome? fun v =>
            match v with
            | .lki eo => eo.attackingTarget
            | .live o => o.status.attackingTarget
        match paidTarget? with
        | some tgt => if legal.contains tgt then #[tgt] else #[]
        | none => #[]
      else match mods.attackingPlayer? with
      | some atkPExpr =>
        match (EvalExpr.evalPlayer g env atkPExpr)[0]? with
        | some opp =>
          if g.step.phase != .combat || !g.isOnActiveTeam dstP || !g.isLivingOpponentOf dstP opp then #[]
          else
            let permTargets : Array AttackTarget :=
              g.battlefield.filterMap fun b =>
                if !g.controlledBy b opp then none
                else if g.isPlaneswalker b then
                  if g.cantAttackJace dstP b then none
                  else some (.planeswalker b.id)
                else none
            #[.player opp] ++ permTargets
        | none => #[]
      | none => g.legalEnteringAttackTargets dstP
    if options.isEmpty || g.enteringMoveBlockedAsInstantOrSorcery o dstP mods then
      let fromGyOrExile := match o.zone with | .graveyard _ | .exile => true | _ => false
      let (g, _) := g.putOntoBattlefield o.id dstP
        (tapped := effTapped) (attachedTo := attachHostId?) (attachedToPlayer := attachHostPlayer?) (returnedAsArtifact := returnedAsArtifact)
        (extraEntersWith := extraCounters)
        (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
        (nightBack := mods.enterTransformed)
        (enterMods := enterMods.filter (· != .attacking)) (cause := some cause)
        (coEnteringIds := coEnteringIds)
      if g.sbaPaused then
        (g, some (.afterPutToBattlefield o.id fromGyOrExile mods cause))
      else
        finishPutToBattlefield g env ctx o.id fromGyOrExile mods cause
    else
      let fromGyOrExile := match o.zone with | .graveyard _ | .exile => true | _ => false
      let item := EnteringAttackItem.card o.id dstP ctx.controller effTapped returnedAsArtifact
        extraCounters enterMods.toList logKind options (nightBack := mods.enterTransformed)
      let g1 := g.promptEnteringAttackItems #[item] (cause := some cause)
      if g1.sbaPaused || g1.pending != g.pending then
        (g1, some (.afterPutToBattlefield o.id fromGyOrExile mods cause true))
      else
        match g1.followMovedToZone? o.id (· == .battlefield) with
        | some entered =>
          let g2 := applyEnterModsToMoved g1 env ctx entered.id mods cause
          if mods.mayTransformOnEnter then
            maybePromptTransformEntered g2 ctx entered.id mods cause
          else (g2, none)
        | none => (g1, none)
  else
    let fromGyOrExile := match o.zone with | .graveyard _ | .exile => true | _ => false
    let (g, _) := g.putOntoBattlefield o.id dstP
      (tapped := effTapped) (attachedTo := attachHostId?) (attachedToPlayer := attachHostPlayer?) (returnedAsArtifact := returnedAsArtifact)
      (extraEntersWith := extraCounters)
      (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
      (nightBack := mods.enterTransformed)
      (enterMods := enterMods) (cause := some cause)
      (coEnteringIds := coEnteringIds)
    if g.sbaPaused then
      (g, some (.afterPutToBattlefield o.id fromGyOrExile mods cause))
    else
      finishPutToBattlefield g env ctx o.id fromGyOrExile mods cause

def moveOneObject (g : Game) (env : EvalEnv) (ctx : InterpCtx) (o : GameObject)
    (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause)
    (discardChooser? : Option PlayerId := none)
    (coEnteringIds : Array ObjectId := #[])
    (suppressShuffle : Bool := false) :
    Game × Option InterpCont :=
  let oName := g.name o
  match dest, verb with
  | .graveyard, .destroy =>
    (if o.isOnBattlefield then
       g.destroyPermanent o (cause := some cause) (cantBeRegenerated := mods.cantBeRegenerated)
     else g, none)
  | .graveyard, .sacrifice =>
    if o.isOnBattlefield then
      let msg :=
        if some o.id == ctx.sourceId then s!"{oName} is sacrificed"
        else s!"{g.playerName (g.controllerOf o |>.getD ctx.controller)} sacrifices {oName}"
      (g.sacrificeToGraveyard o msg (cause := some cause), none)
    else (g, none)
  | .graveyard, .discard =>
    let p := match o.zone with | .hand q => q | _ => o.owner
    (g.discardFromHand p o.id (chooser := discardChooser?) (cause := some cause), none)
  | .graveyard, _ =>
    let (g, _) := g.move o.id (.graveyard o.owner) none (verb := some verb) (cause := some cause)
    (g, none)
  | .command, _ =>
    let (g, _) := g.move o.id .command none (verb := some verb) (cause := some cause)
    let g :=
      if (g.followMovedToZone? o.id (· == .command)).isSome then
        g.logMsg s!"{oName} returns to the command zone"
      else g
    (g, none)
  | .hand _toWho, _ =>
    if o.zone == .stack then (g.returnStackSpell o.id, none)
    else (g.returnToHand o.id o.owner (cause := some cause), none)
  | .exile, _ =>
    if o.isOnBattlefield && g.cantSacrificeOrExileFromOwnTriggers ((g.controllerOf o).getD o.owner) o then
      (g.logMsg s!"{oName} can't be exiled by that triggered ability", none)
    else if mods.exileUntilSourceLeaves then
      let hasSource := (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield)
      if !hasSource then
        (g.logMsg "The source has left the battlefield. Nothing is exiled.", none)
      else
        let canExile := o.isOnBattlefield || (match o.zone with | .hand _ => true | _ => false)
        (if canExile then
           g.exileUntilSourceLeaves ctx.sourceId o (cause := some cause)
         else g, none)
    else if let some untilObjExpr := mods.exileUntilLeaves? then
      let untilIds := (resolveLiveObjects g env untilObjExpr).filter (·.isOnBattlefield)
      match untilIds[0]? with
      | none =>
        (g.logMsg "The referenced permanent is no longer on the battlefield. Nothing is exiled.", none)
      | some untilPerm =>
        let canExile := o.isOnBattlefield || (match o.zone with | .hand _ => true | _ => false)
        (if canExile then
           g.exileUntilSourceLeaves (some untilPerm.id) o (cause := some cause)
         else g, none)
    else
      match mods.delayedReturn? with
      | some (.immediately tapped under attacking) =>
        let dstP := resolveDestPlayer g env o under
        let mods' := if attacking then { mods with attacking := true } else mods
        if !attacking && dstP == o.owner && !moveModsHasExtraEnterMods mods then
          (g.flickerPermanents #[o.id] (logText := "is exiled, then returned to the battlefield")
            (tapped := tapped) (cause := some cause), none)
        else
          let (g, _) := g.move o.id .exile none (cause := some cause)
          if g.sbaPaused then
            (g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterExileImmediateReturn dstP o.id tapped mods' false cause] }), none)
          else
            (finishExileImmediateReturn g ctx dstP o.id tapped mods' false cause, none)
      | some (.atNextEndStep tapped under tappedIfPred? enterCounters ifEnteredUnderYourControl? enterCountersIf) =>
        let under? :=
          match under with
          | .owner => none
          | _ => some (resolveDestPlayer g env o under)
        let evalCtrs : Array (CounterKind × Nat) := enterCounters.filterMap fun (ck, vExpr) =>
          let n := (EvalExpr.evalValue g env vExpr).toNat
          if n > 0 then some (ck, n) else none
        let ifUnder? : Option (ObjectId × CounterKind × Nat) :=
          ifEnteredUnderYourControl?.bind fun (ck, vExpr) =>
            ctx.sourceId.bind fun sid =>
              let n := (EvalExpr.evalValue g env vExpr).toNat
              if n > 0 then some (sid, ck, n) else none
        (g.exileUntilNextEndStep o (cause := some cause) (tapped := tapped)
          (underController := under?) (tappedIfPred? := tappedIfPred?) (enterCounters := evalCtrs)
          (ifEnteredUnderYourControl? := ifUnder?)
          (triggerController? := if ifUnder?.isSome then some ctx.controller else none)
          (enterTransformed := mods.enterTransformed)
          (enterCountersIf := enterCountersIf), none)
      | some (.atNextEndStepUnlessPays cost tapped under) =>
        let under? :=
          match under with
          | .owner => none
          | _ => some (resolveDestPlayer g env o under)
        (g.exileUntilNextEndStepUnlessPays ctx.controller o cost (cause := some cause)
          (tapped := tapped) (underController := under?), none)
      | some (.atNextUpkeep whose tapped under) =>
        let (g, _) := g.move o.id .exile none (cause := some cause)
        let movedIds := (g.followMovedAllToZone o.id (· == .exile)).map (·.id)
        let g :=
          if movedIds.isEmpty then g
          else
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
            (g.registerDelayedTrigger dt).logMsg
              s!"{g.name o} is exiled until the beginning of the next upkeep"
        (g, none)
      | some (.atOwnersNextDeclareAttackers tapped attacking cantBeBlocked) =>
        let (g, _) := g.move o.id .exile none (cause := some cause)
        let g := (g.followMovedAllToZone o.id (· == .exile)).foldl (fun g moved =>
          let g := g.registerDelayedTrigger {
            controller := ctx.controller
            source := some moved
            kind := .atOwnersNextDeclareAttackers moved.id tapped attacking cantBeBlocked
            cause
          }
          g.logMsg s!"{g.name moved} is exiled until the beginning of its owner's next declare attackers step") g
        (g, none)
      | some (.returnThenExileAtEndStep tapped under) =>
        let dstP := resolveDestPlayer g env o under
        let (g, _) := g.move o.id .exile none (cause := some cause)
        if g.sbaPaused then
          (g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterExileImmediateReturn dstP o.id tapped mods true cause] }), none)
        else
          (finishExileImmediateReturn g ctx dstP o.id tapped mods true cause, none)
      | some (.returnIfThenExileAtEndStep pred tapped under) =>
        let ok := EvalExpr.evalObjectPred g env (.live o) pred
        let dstP := resolveDestPlayer g env o under
        let (g, _) := g.move o.id .exile none (cause := some cause)
        if g.sbaPaused then
          (g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterExileReturnBriefly dstP o.id oName ok cause tapped mods] }), none)
        else
          (finishExileReturnBriefly g ctx dstP o.id oName ok cause tapped mods, none)
      | some (.toZoneAtStep _ _) | none =>
        let exileCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
          let n := (EvalExpr.evalValue g env ve).toNat
          if n > 0 then some (k, n) else none
        if o.zone == .exile then
          let g := exileCounters.foldl (fun acc (k, n) =>
            acc.recordPutCounters o.id k n (byPlayer := some ctx.controller) (cause := some cause)) g
          (finishExileMove g env ctx o.id oName mods cause, none)
        else
          let (g, _) := g.move o.id .exile none
            (verb := some verb)
            (extraEntersWith := exileCounters)
            (faceDown? := if mods.enterFaceDown then some true else none) (cause := some cause)
          if g.sbaPaused then
            (g, some (.afterExileMove o.id oName mods cause))
          else
            (finishExileMove g env ctx o.id oName mods cause, none)
  | .battlefield under, _ =>
    let dstP := resolveDestPlayer g env o under
    moveOneObjectToBattlefield g env ctx o dstP mods cause coEnteringIds
  | .library whose pos ownerChoosesTopBottom ctrlChoosesTopBottom, _ =>
    if (ownerChoosesTopBottom && o.isOnBattlefield) || ctrlChoosesTopBottom then
      let chooser := if ctrlChoosesTopBottom then ctx.controller else o.owner
      let topLabel : String :=
        match pos with
        | .fromTop (.const 1) => "second from the top"
        | .fromTop (.const 2) => "third from the top"
        | _ => "top"
      let defaultIdx : Nat := if topLabel == "top" then 1 else 0
      let g := g.beginResolutionChoice chooser
        (.chooseOption (.mode (.interp true topLabel (some o.id) false defaultIdx (some ctx.controller))
          #[0, 1] s!"choose {topLabel} (mode 1) or bottom (mode 2)"))
        s!"{g.playerName chooser} puts {oName} {topLabel} or on the bottom of its owner's library"
      (g, some (.afterLibraryTopBottom o.id whose pos verb { mods with choice? := none } cause))
    else
      (finishLibraryPlacement g env o whose pos verb mods cause suppressShuffle, none)

def execMoveLoopStep (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (ids : Array ObjectId) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (cause : EventCause) (discardChooser? : Option PlayerId := none)
    (suppressShuffle : Bool := false) :
    Game × Array InterpCont := Id.run do
  if ids.isEmpty then
    return (g, #[])
  let mut g := g
  let prevPending := g.pending
  let prevRandom := g.afterRandom
  for i in [0:ids.size] do
    if let some id := ids[i]? then
      match g.findObject? id with
      | none => pure ()
      | some cur =>
        let (g1, cont?) := moveOneObject g env ctx cur dest verb mods cause discardChooser?
          (coEnteringIds := ids.extract i ids.size) (suppressShuffle := suppressShuffle)
        g := g1
        let rem := ids.extract (i + 1) ids.size
        if g.sbaPaused then
          let mut cs : Array InterpCont := #[]
          if !rem.isEmpty then
            cs := cs.push (.afterMoveLoop rem dest verb mods cause discardChooser? suppressShuffle)
          if let some cont := cont? then
            cs := cs.push cont
          if !cs.isEmpty then
            g := g.chainTask (.interp { ctx, queue := #[], stack := cs })
          return (g, #[])
        let openedPause :=
          (g.pending != prevPending && g.pending != .none) ||
          (g.afterRandom != prevRandom && g.afterRandom != .none)
        if openedPause || cont?.isSome then
          let mut cs : Array InterpCont := #[]
          if !rem.isEmpty then
            cs := cs.push (.afterMoveLoop rem dest verb mods cause discardChooser? suppressShuffle)
          if let some cont := cont? then
            cs := cs.push cont
          return (g, cs)
  return (g, #[])

/-- Offer resolution-time casting or playing (`GrantPlayPermSpec.castNow == true`)
for `cards` under `permSpec` (CR 608.2g / 707.12). Supports arbitrary `maxCasts?`
(including `none` for "any number"), `landsAllowed`, `condition?`, `filter?`
(relaxing `.isKind .spell` for non-stack cards), `maxTotalManaValue?`,
`exileOnResolveInstead`, payment modifiers (`payLifeInsteadOfMana`, `anyMana`,
`extraGenericCost`), and uncast copy cleanup (`ceaseCopiesOnFinish`). -/
private def castFacePromptCmd (fk : CastFaceKind) (isLandBack : Bool := false) : String :=
  match fk with
  | .front | .faceDown => "cast <id>"
  | .splitRight => "cast <id> right"
  | .adventure => "cast <id> adventure"
  | .omen => "cast <id> omen"
  | .backFace => if isLandBack then "play <id> back" else "cast <id> back"
  | .prototyped => "cast <id> prototype"

private def singleCopyCastPrompt (g : Game) (copyId : ObjectId)
    (freeCast landsAllowed : Bool)
    (allowedFaces : Option (Array (ObjectId × CastFaceKind))) : String :=
  let payDesc := if freeCast then " without paying its mana cost" else ""
  let singleFrontAllowed : Bool :=
    match allowedFaces with
    | none => true
    | some fs => fs.contains (copyId, .front) || fs.contains (copyId, .faceDown)
  if singleFrontAllowed then
    s!"may cast the copy{payDesc} (accept/cast or decline)"
  else
    let isLandBack : Bool :=
      landsAllowed && (g.findObject? copyId).any fun o =>
        let bc := g.playBaseCard o
        bc.isModalDfc && bc.otherFace.any (·.isLand)
    let cmds : Array String :=
      match allowedFaces with
      | none => #["cast <id>"]
      | some fs =>
        fs.foldl (fun acc (oid, fk) =>
          if oid == copyId then
            let cmd := castFacePromptCmd fk isLandBack
            if acc.contains cmd then acc else acc.push cmd
          else acc) #[]
    let cmdText :=
      if cmds.isEmpty then "cast <id>" else String.intercalate " / " cmds.toList
    s!"may cast the copy{payDesc} ({cmdText}, or decline)"

def offerResolutionCastOrPlay (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cards : Array GameObject) (permSpec : GrantPlayPermSpec)
    (cause : EventCause) (ceaseCopiesOnFinish : Bool := false)
    (extraPred? : Option ObjectPred := none)
    (lesserRefMv? : Option Nat := none) : Game :=
  let _ := cause
  let cleanupCopies (g : Game) : Game :=
    if ceaseCopiesOnFinish then g.ceaseExiledCopies (cards.map (·.id)) else g
  match resolveLivingPlayerOpt g env permSpec.beneficiary? ctx.controller with
  | none => cleanupCopies g
  | some beneficiary =>
  if permSpec.maxCasts? == some 0 then
    cleanupCopies g
  else if !permSpec.condition?.all (EvalExpr.evalCondition g env) then
    cleanupCopies g
  else
    let maxMv? := permSpec.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
    -- CR 601.2 / 712.8 / 715.3 / 718.3 / 721.3 / WOE *Beseech the Mirror* ruling:
    -- evaluate cast predicates and mana-value caps per castable face so cards with a
    -- matching Adventure, Omen, modal back face, or prototype remain eligible and only
    -- their matching faces can be cast.
    let eligiblePairs : Array (GameObject × Array CastFaceKind) :=
      cards.filterMap fun o =>
        let fs := matchingCastFaces g env o extraPred? permSpec maxMv? lesserRefMv? (allowCopies := true)
        if fs.isEmpty then none else some (o, fs)
    let eligibleObjs := eligiblePairs.map Prod.fst
    let eligible := eligibleObjs.map (·.id)
    let needsFaceRestriction : Bool :=
      extraPred?.isSome || permSpec.filter?.isSome || permSpec.asAdventureOnly ||
        maxMv?.isSome || lesserRefMv?.isSome
    let allowedFaces : Option (Array (ObjectId × CastFaceKind)) :=
      if needsFaceRestriction then
        some (eligiblePairs.foldl (fun acc (o, fs) => fs.foldl (fun a fk => a.push (o.id, fk)) acc) #[])
      else none
    let castsAllowed : Nat :=
      match permSpec.maxCasts? with
      | none => eligible.size
      | some k => min k eligible.size
    if eligible.isEmpty || castsAllowed == 0 then
      cleanupCopies g
    else
      let g :=
        if ceaseCopiesOnFinish then
          let ineligibleCopyIds := (cards.filter fun o => o.isCopy && !eligible.contains o.id).map (·.id)
          if ineligibleCopyIds.isEmpty then g else g.ceaseExiledCopies ineligibleCopyIds
        else g
      let allExile := eligibleObjs.all (·.zone == .exile)
      let anyLandEligible :=
        permSpec.landsAllowed && eligiblePairs.any fun (o, fs) =>
          (fs.contains .front && g.isLand (Game.unmaskExiledForPlay o)) ||
          (fs.contains .backFace && (g.modalLandBackFaceCardDef? o).isSome)
      let effExtraGeneric :=
        if permSpec.extraGenericCostOpponentOnly &&
            (beneficiary == env.controller || g.areTeammates env.controller beneficiary) then 0
        else permSpec.extraGenericCost
      let hasPayMods :=
        permSpec.payLifeInsteadOfMana || permSpec.anyManaColor || permSpec.anyManaType ||
          effExtraGeneric > 0 || permSpec.grantCreatureHasteAndEndStepSacrifice
      let canUseLegacyExileUpTo :=
        permSpec.freeCast && castsAllowed > 1 && !ceaseCopiesOnFinish &&
          !permSpec.landsAllowed && !permSpec.exileOnResolveInstead &&
          !hasPayMods && maxMv?.isNone && allExile &&
          permSpec.maxCasts?.isSome && allowedFaces.isNone
      if canUseLegacyExileUpTo then
        g.offerExileCasts beneficiary eligible castsAllowed
      else
        let useMulti := castsAllowed > 1 || (ceaseCopiesOnFinish && eligible.size > 1)
        let cleanup : ResolutionCastCleanup :=
          if useMulti then .multiExile castsAllowed
          else if ceaseCopiesOnFinish && eligible.size == 1 then .ceaseCopy
          else .none
        let filter : ResolutionCastFilter :=
          if allExile && !permSpec.landsAllowed && !ceaseCopiesOnFinish then .fromExileNonland
          else .any
        let payDesc := if permSpec.freeCast then " without paying its mana cost" else ""
        let payDescPl := if permSpec.freeCast then " without paying their mana costs" else ""
        let verb := if permSpec.landsAllowed && anyLandEligible then "play" else "cast"
        let prompt :=
          if useMulti then
            s!"may {verb} up to {castsAllowed} of {eligible.size} cards{payDescPl}: choose <id>, or decline"
          else if ceaseCopiesOnFinish && eligible.size == 1 then
            match eligible[0]? with
            | some cid => singleCopyCastPrompt g cid permSpec.freeCast permSpec.landsAllowed allowedFaces
            | none =>
              if permSpec.freeCast then "may cast the copy without paying its mana cost (accept/cast or decline)"
              else "may cast the copy (accept/cast or decline)"
          else if permSpec.landsAllowed && anyLandEligible then
            s!"may play a card{payDesc}, or decline"
          else
            s!"may cast a spell{payDesc}, or decline"
        let logMsg :=
          if useMulti then
            s!"{g.playerName beneficiary} may {verb} up to {castsAllowed} cards{payDescPl}"
          else if ceaseCopiesOnFinish && eligible.size == 1 then
            let copyName := (eligibleObjs[0]?.map g.name).getD "the card"
            s!"{g.playerName beneficiary} may cast the copy of {copyName}{payDesc}"
          else if permSpec.landsAllowed && anyLandEligible then
            s!"{g.playerName beneficiary} may play a card{payDesc}"
          else
            s!"{g.playerName beneficiary} may cast a spell{payDesc}"
        let defaultTryCast : Bool :=
          if useMulti || ceaseCopiesOnFinish then false
          else if permSpec.freeCast then true
          else !allExile
        let singleFrontAllowed : Bool :=
          match allowedFaces with
          | none => true
          | some fs =>
            eligible.all fun id => fs.contains (id, .front) || fs.contains (id, .faceDown)
        g.beginResolutionChoice beneficiary
          (.castDuringResolution {
            eligible
            allowedFaces
            withoutPaying := permSpec.freeCast && permSpec.altCost?.isNone
            exileInstantSorceryInstead := permSpec.exileOnResolveInstead
            bottomOfLibraryOnGraveyard := permSpec.bottomOfLibraryOnGraveyard
            maxManaValue? := maxMv?.map Int.ofNat
            acceptSingle :=
              eligible.size == 1 && singleFrontAllowed &&
                (!permSpec.freeCast || ceaseCopiesOnFinish || permSpec.landsAllowed)
            defaultTryCast
            agentTryCast := true
            filter
            cleanup
            landsAllowed := permSpec.landsAllowed
            payLifeInsteadOfMana := permSpec.payLifeInsteadOfMana
            anyMana := permSpec.anyManaColor || permSpec.anyManaType
            extraGenericCost := effExtraGeneric
            extraCostSpec? := permSpec.extraCost?
            altCostSpec? := permSpec.altCost?
            grantCreatureHasteAndEndStepSacrifice := permSpec.grantCreatureHasteAndEndStepSacrifice
            ceaseCopiesOnFinish
            prompt
          })
          logMsg

def finishCopyAndCastCopies (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (exiledIds : Array ObjectId) (gp : GrantPlayPermSpec) (cause : EventCause) : Game :=
  match resolveLivingPlayerOpt g env gp.beneficiary? ctx.controller with
  | none => g
  | some beneficiary =>
  if gp.maxCasts? == some 0 ||
      !gp.condition?.all (EvalExpr.evalCondition g env) then g
  else
  let resolvedPerm := (resolvePlayPerm g env gp (beneficiaryOverride? := some beneficiary)).1
  let reqSub? := resolvedPerm.requireSubtype
  let reqCond? := resolvedPerm.requireCondition?
  let maxMv? := gp.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
  let (g, copyPairs) := g.withBatchReturn (some cause) fun g =>
    exiledIds.foldl (fun (acc : Game × Array (ObjectId × Array CastFaceKind)) id =>
      let (g, cs) := acc
      match g.findObject? id with
      | some card =>
        let faces := matchingCastFaces g env card none { gp with landsAllowed := false } maxMv?
        if card.zone != .exile || card.printed.isToken || !isCastableObject card ||
            faces.isEmpty then (g, cs)
        else
          let base := g.playBaseCard card
          let copyId : ObjectId := ⟨g.nextObjectId⟩
          let copyObj : GameObject := {
            id := copyId
            printed := { base with
              isToken := false
              otherFace := base.otherFace.map (fun f => { f with isToken := false }) }
            owner := beneficiary
            controller := some beneficiary
            zone := .exile
            timestamp := g.timestamp + 1
            isCopy := true
          }
          let g := g.record (GameEvent.created g.turnNumber beneficiary (g.snapshot copyObj) (cause := cause))
          let g := g.createEffect (.playPermission copyId {
            player := beneficiary
            whileExiled := true
            withoutManaCost := gp.freeCast
            payLifeEqualManaValue := gp.payLifeInsteadOfMana
            anyMana := gp.anyManaColor || gp.anyManaType
            requireSubtype := reqSub?
            requireCondition? := reqCond?
            ignoreTiming := true
            landsAllowed := false
            extraGenericCost := resolvedPerm.extraGenericCost }) (cause := some cause)
          (g, cs.push (copyId, faces))
      | none => (g, cs)) (g, #[])
  let copies := copyPairs.map Prod.fst
  let needsFaceRestriction : Bool :=
    gp.filter?.isSome || gp.asAdventureOnly || maxMv?.isSome
  let allowedFaces : Option (Array (ObjectId × CastFaceKind)) :=
    if needsFaceRestriction then
      some (copyPairs.foldl (fun acc (cid, fs) => fs.foldl (fun a fk => a.push (cid, fk)) acc) #[])
    else none
  if copies.isEmpty then g
  else if gp.maxCasts? == some 1 && gp.maxTotalManaValue?.isNone && copies.size == 1 then
    match copies[0]? with
    | none => g
    | some copyId =>
      let copyName := (g.findObject? copyId).map g.name |>.getD "the card"
      let singleFrontAllowed : Bool :=
        match allowedFaces with
        | none => true
        | some fs => fs.contains (copyId, .front) || fs.contains (copyId, .faceDown)
      g.beginResolutionChoice beneficiary
        (.castDuringResolution {
          eligible := #[copyId]
          allowedFaces
          withoutPaying := gp.freeCast
          exileInstantSorceryInstead := gp.exileOnResolveInstead
          bottomOfLibraryOnGraveyard := gp.bottomOfLibraryOnGraveyard
          payLifeInsteadOfMana := gp.payLifeInsteadOfMana
          anyMana := gp.anyManaColor || gp.anyManaType
          extraGenericCost := resolvedPerm.extraGenericCost
          grantCreatureHasteAndEndStepSacrifice := gp.grantCreatureHasteAndEndStepSacrifice
          acceptSingle := singleFrontAllowed
          defaultTryCast := false
          agentTryCast := true
          cleanup := .ceaseCopy
          prompt := singleCopyCastPrompt g copyId gp.freeCast false allowedFaces
        })
        (if gp.freeCast then
          s!"{g.playerName beneficiary} may cast the copy of {copyName} without paying its mana cost"
         else
          s!"{g.playerName beneficiary} may cast the copy of {copyName}")
  else
    let maxMv := maxMv?.getD 1000
    let maxCasts := gp.maxCasts?.getD copies.size
    let baseSpec := ResolutionCastSpec.freeCopies copies maxMv maxCasts
    g.beginResolutionChoice beneficiary
      (.castDuringResolution { baseSpec with
        allowedFaces
        withoutPaying := gp.freeCast
        exileInstantSorceryInstead := gp.exileOnResolveInstead
        bottomOfLibraryOnGraveyard := gp.bottomOfLibraryOnGraveyard
        payLifeInsteadOfMana := gp.payLifeInsteadOfMana
        anyMana := gp.anyManaColor || gp.anyManaType
        extraGenericCost := resolvedPerm.extraGenericCost
        grantCreatureHasteAndEndStepSacrifice := gp.grantCreatureHasteAndEndStepSacrifice })
      (if gp.freeCast then
        s!"{g.playerName beneficiary} may cast copies without paying their mana costs"
       else
        s!"{g.playerName beneficiary} may cast copies")

def execCopyAndCastExileOnly (g : Game) (ctx : InterpCtx)
    (remainingIds : Array ObjectId) (exiledIds : Array ObjectId)
    (gp : GrantPlayPermSpec) (cause : EventCause)
    (pendingFrom? : Option (ObjectId × String) := none) : Game × Array ObjectId := Id.run do
  let mut g := g
  let mut xs := exiledIds
  if let some (fid, fName) := pendingFrom? then
    let movedAll := g.followMovedAllToZone fid (· == .exile)
    if !movedAll.isEmpty then
      g := g.logMsg s!"{fName} is exiled"
      for moved in movedAll do
        xs := xs.push moved.id
  for i in [0:remainingIds.size] do
    if let some id := remainingIds[i]? then
      match g.findObject? id with
      | none => pure ()
      | some cur =>
        let oName := g.name cur
        let (g1, _) := g.move cur.id .exile none (cause := some cause)
        g := g1
        if g.sbaPaused then
          let rem := remainingIds.extract (i + 1) remainingIds.size
          g := g.chainTask (.interp {
            ctx, queue := #[],
            stack := #[.afterCopyAndCastExileLoop rem xs gp cause (some (cur.id, oName))] })
          return (g, xs)
        let movedAll := g.followMovedAllToZone cur.id (· == .exile)
        if !movedAll.isEmpty then
          g := g.logMsg s!"{oName} is exiled"
          for moved in movedAll do
            xs := xs.push moved.id
  return (g, xs)

/-- Step through `onePerType` keep-selection for `Tragic Arrogance`: for each `CardType` in
`remTypes`, choose one matching permanent of `victim` (auto-picking if only 1 exists, skipping if
0 exist), then have `victim` sacrifice every other permanent in `allCands` simultaneously. -/
def stepOnePerTypeKeep (g : Game) (chooser victim : PlayerId) (allCands : Array ObjectId)
    (remTypes : Array CardType) (kept : Array ObjectId) (cause : EventCause) :
    Game × Array InterpCont := Id.run do
  if !g.stillInGame victim then
    return (g, #[])
  let mut kept := kept
  for i in [0 : remTypes.size] do
    if let some ct := remTypes[i]? then
      let typeCands := allCands.filter fun oid =>
        (g.findObject? oid).any fun o =>
          o.isOnBattlefield && g.controlledBy o victim && (g.types o).contains ct
      if h1 : typeCands.size = 1 then
        let pick := typeCands[0]'(by omega)
        if !kept.contains pick then kept := kept.push pick
      else if typeCands.size > 1 && g.stillInGame chooser then
        let rest := remTypes.extract (i + 1) remTypes.size
        let g' := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := typeCands
            prompt := s!"choose {ct.oracleWord} for {g.playerName victim} to keep"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
            autoResolveOnSingle := true
          })
          s!"{g.playerName chooser} chooses {ct.oracleWord} for {g.playerName victim} to keep"
        return (g', #[.onObjectsChoice (.onePerTypeKeep chooser victim allCands rest kept cause)])
  let causeCtrl? : Option PlayerId :=
    match cause.unreplaced with
    | .oneShotEffect _ _ c? => c?
    | _ => none
  let toSac := allCands.filter fun oid =>
    !kept.contains oid &&
      (g.findObject? oid).any fun o =>
        o.isOnBattlefield && g.controlledBy o victim && !g.cantSacrificeObject victim o (causeCtrl? := causeCtrl?)
  if toSac.isEmpty then
    return (g, #[])
  else
    let preBf := g.battlefield
    let pairs := toSac.map fun oid => (victim, oid)
    return (g.withBatch (some cause) fun g =>
      g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[])

/-- Step through `onePerType` selection for `Michelangelo, Improviser`: for each `CardType` in
`remTypes`, allow `chooser` to pick up to one matching card from `allCands` not yet in `picked`,
then move all chosen cards simultaneously to `dest` in a single batch. -/
def stepOnePerTypeMove (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser : PlayerId) (allCands : Array ObjectId) (remTypes : Array CardType)
    (picked : Array ObjectId) (dest : DestZoneSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause) : Game × Array InterpCont := Id.run do
  if !g.stillInGame chooser then
    return (g, #[])
  for i in [0 : remTypes.size] do
    if let some ct := remTypes[i]? then
      let typeCands := allCands.filter fun oid =>
        !picked.contains oid &&
          (g.findObject? oid).any fun o =>
            (match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true) &&
              (g.types o).contains ct
      if !typeCands.isEmpty then
        let rest := remTypes.extract (i + 1) remTypes.size
        let liveObjs := typeCands.filterMap g.findObject?
        let lz? : Option ZoneKind :=
          match liveObjs[0]? with
          | none => none
          | some o0 =>
            let z0 := o0.zone.kind
            if liveObjs.all (·.zone.kind == z0) then some z0 else none
        let g' := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := typeCands
            prompt := s!"may choose up to one {ct.oracleWord} card, or decline"
            policy := .range 0 1 true
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := lz?
          })
          s!"{g.playerName chooser} may choose up to one {ct.oracleWord} card"
        return (g', #[.onObjectsChoice (.onePerTypeMove chooser allCands rest picked dest verb { mods with choice? := none } cause)])
  if picked.isEmpty then
    return (g, #[])
  else if dest == .battlefield .controller && !moveModsHasExtraEnterMods mods then
    let preBf := g.battlefield
    let g1 := g.withBatch (some cause) fun g =>
      g.enterBattlefieldBatch chooser picked (tapped := mods.tapped)
        (entryLog := .playerPuts chooser) (cause := some cause)
        (preBattlefield := some preBf) (pauseOnAnyPending := true)
    return (g1, #[])
  else
    let (g1, cs) := g.withBatchReturn (some cause) fun g =>
      execMoveLoopStep g env ctx picked dest verb { mods with choice? := none } cause
    return (g1, cs)

/-- Step through `onePerManaValue` selection for `Queen Kayla bin-Kroog` (Rulings 16127, 16146):
for each mana value `mv` in `remMvs`, allow `chooser` to pick up to one matching card from
`allCands` not yet in `picked` whose mana value equals `mv` (tracking cards even if a replacement
effect exiled them instead of putting them in a graveyard), then move all chosen cards
simultaneously to `dest` in a single batch. -/
def stepOnePerManaValueMove (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser : PlayerId) (allCands : Array ObjectId) (remMvs : Array Nat)
    (picked : Array ObjectId) (filter? : Option ObjectPred) (dest : DestZoneSpec)
    (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause) : Game × Array InterpCont := Id.run do
  if !g.stillInGame chooser then
    return (g, #[])
  for i in [0 : remMvs.size] do
    if let some mv := remMvs[i]? then
      let mvCands := allCands.filter fun oid =>
        !picked.contains oid &&
          (g.findObject? oid).any fun o =>
            (match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true) &&
              g.objectManaValue o == mv &&
              filter?.all (fun p => EvalExpr.evalObjectPred g env (.live o) p)
      if !mvCands.isEmpty then
        let rest := remMvs.extract (i + 1) remMvs.size
        let liveObjs := mvCands.filterMap g.findObject?
        let lz? : Option ZoneKind :=
          match liveObjs[0]? with
          | none => none
          | some o0 =>
            let z0 := o0.zone.kind
            if liveObjs.all (·.zone.kind == z0) then some z0 else none
        let g' := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := mvCands
            prompt := s!"may choose up to one matching card with mana value {mv}, or decline"
            policy := .range 0 1 true
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := lz?
          })
          s!"{g.playerName chooser} may choose up to one matching card with mana value {mv}"
        return (g', #[.onObjectsChoice (.onePerManaValueMove chooser allCands rest picked filter? dest verb { mods with choice? := none } cause)])
  if picked.isEmpty then
    return (g, #[])
  else if dest == .battlefield .controller && !moveModsHasExtraEnterMods mods then
    let preBf := g.battlefield
    let g1 := g.withBatch (some cause) fun g =>
      g.enterBattlefieldBatch chooser picked (tapped := mods.tapped)
        (entryLog := .playerPuts chooser) (cause := some cause)
        (preBattlefield := some preBf) (pauseOnAnyPending := true)
    return (g1, #[])
  else
    let (g1, cs) := g.withBatchReturn (some cause) fun g =>
      execMoveLoopStep g env ctx picked dest verb { mods with choice? := none } cause
    return (g1, cs)

/-- Unstable Glyphbridge: iterate `remainingPlayers` in APNAP order; for each player who controls
matching creatures in `allPoolIds`, choose one to keep (auto-keeping when exactly 1 matches,
prompting `chooser` when ≥2 match); then destroy all unchosen live creatures in `allPoolIds`
simultaneously in a single batch. -/
def stepOnePerPlayerKeepDestroyRest (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser : PlayerId) (remainingPlayers : Array PlayerId) (allPoolIds : Array ObjectId)
    (kept : Array ObjectId) (filter? : Option ObjectPred) (cause : EventCause)
    (isSacrifice : Bool := false) :
    Game × Array InterpCont := Id.run do
  let mut kept := kept
  for h : i in [0:remainingPlayers.size] do
    let pl := remainingPlayers[i]'h.upper
    if g.stillInGame pl then
      let eligible : Array ObjectId := allPoolIds.filter fun oid =>
        (g.findObject? oid).any fun o =>
          o.isOnBattlefield && g.controlledBy o pl &&
            filter?.all (fun fp => EvalExpr.evalObjectPred g env (.live o) fp)
      if eligible.size == 1 then
        if let some onlyId := eligible[0]? then
          if !kept.contains onlyId then kept := kept.push onlyId
      else if eligible.size > 1 && g.stillInGame chooser then
        let restPlayers := remainingPlayers.extract (i + 1) remainingPlayers.size
        let g1 := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := eligible
            prompt := s!"choose a creature {g.playerName pl} controls to keep"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := some .battlefield
          })
          s!"{g.playerName chooser} chooses a creature {g.playerName pl} controls to keep"
        return (g1, #[.onObjectsChoice (.onePerPlayerKeepDestroyRest chooser restPlayers allPoolIds kept filter? cause isSacrifice)])
  let doomed := allPoolIds.filter fun oid =>
    !kept.contains oid && (g.findObject? oid).any (·.isOnBattlefield)
  if doomed.isEmpty then
    return (g, #[])
  let preBf := g.battlefield
  if isSacrifice then
    let pairs := doomed.filterMap fun oid =>
      (g.findObject? oid).bind fun o =>
        let ctrl := (g.controllerOf o).getD o.owner
        if o.isOnBattlefield && !g.cantSacrificeObject ctrl o (causeCtrl? := some ctx.controller) then
          some (ctrl, oid)
        else none
    if pairs.isEmpty then
      return (g, #[])
    let g1 := g.withBatch (some cause) fun g =>
      g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause)
    return (g1, #[])
  else
    let g1 := g.withBatch (some cause) fun g =>
      g.destroyPermanentsLoop doomed
        (logMsgAfter := some "Chosen creatures are kept; the rest are destroyed")
        (preBattlefield := some preBf) (cause := some cause)
    return (g1, #[])

/-- Breach the Multiverse: iterate `remainingPlayers` in APNAP order; for each player who has
matching cards in `allPoolIds` (grouped by owner for graveyard/hand/exile, or controller for
battlefield), choose one card (auto-picking when 1 matches, prompting `chooser` when ≥2 match);
then move all chosen cards simultaneously in a single batch. -/
def stepOnePerPlayerChooseAndMove (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (chooser : PlayerId) (remainingPlayers : Array PlayerId) (allPoolIds : Array ObjectId)
    (picked : Array ObjectId) (dest : DestZoneSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause) : Game × Array InterpCont := Id.run do
  if !g.stillInGame chooser then
    return (g, #[])
  let mut picked := picked
  for h : i in [0:remainingPlayers.size] do
    let pl := remainingPlayers[i]'h.upper
    if g.stillInGame pl then
      let eligible : Array ObjectId := allPoolIds.filter fun oid =>
        !picked.contains oid &&
          (g.findObject? oid).any fun o =>
            match o.zone with
            | .battlefield => g.controlledBy o pl
            | .graveyard owner | .hand owner | .library owner =>
              owner == pl && isDiscardableCard o
            | _ => o.owner == pl && isDiscardableCard o
      if eligible.size == 1 then
        if let some onlyId := eligible[0]? then
          picked := picked.push onlyId
      else if eligible.size > 1 then
        let restPlayers := remainingPlayers.extract (i + 1) remainingPlayers.size
        let liveObjs := eligible.filterMap g.findObject?
        let lz? : Option ZoneKind :=
          match liveObjs[0]? with
          | none => none
          | some o0 =>
            let z0 := o0.zone.kind
            if liveObjs.all (·.zone.kind == z0) then some z0 else none
        let g1 := g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := eligible
            prompt := s!"choose a card from {g.playerName pl}'s graveyard"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            liveZone? := lz?
          })
          s!"{g.playerName chooser} chooses a card from {g.playerName pl}'s graveyard"
        return (g1, #[.onObjectsChoice (.onePerPlayerChooseAndMove chooser restPlayers allPoolIds picked dest verb { mods with choice? := none } cause)])
  if picked.isEmpty then
    return (g, #[])
  else if dest == .battlefield .controller && !moveModsHasExtraEnterMods mods then
    let preBf := g.battlefield
    let g1 := g.withBatch (some cause) fun g =>
      g.enterBattlefieldBatch chooser picked (tapped := mods.tapped)
        (entryLog := .playerPuts chooser) (cause := some cause)
        (preBattlefield := some preBf) (pauseOnAnyPending := true)
    return (g1, #[])
  else
    let (g1, cs) := g.withBatchReturn (some cause) fun g =>
      execMoveLoopStep g env ctx picked dest verb { mods with choice? := none } cause
    return (g1, cs)

end Game
end Mtg.Engine
