import Mtg.Engine.Game.Interpreter.Common

/-!
# Interpreter Action Family 1: `moveZone`

Pause-safe zone-movement execution, flicker loops, copy-and-cast loops, and
interactive object selection for moves, sacrifices, and linked-exile transfers.
-/

namespace Mtg.Engine
namespace Game

/-! ### Action Family 1: `moveZone` -/

private def applyEnterModsToMoved (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (enteredId : ObjectId) (mods : MoveMods) (cause : EventCause) : Game :=
  match g.findObject? enteredId with
  | none => g
  | some entered =>
    if !entered.isOnBattlefield then g
    else
      let g :=
        if mods.goaded then
          g.record (GameEvent.designation g.turnNumber (g.snapshot entered)
            (.goaded ctx.controller false) true (cause := cause))
        else g
      let g :=
        match mods.enterTypeMod? with
        | some tm =>
          -- `returnedAsArtifact` (`mode == .set && types == #[.artifact]`) and
          -- `additionalSubtype` (`mode == .add && types.isEmpty && !subtypes.isEmpty`)
          -- are already installed by `putOntoBattlefield` via `enterMods`.
          let alreadyHandled :=
            (tm.mode == .set && tm.types == #[.artifact]) ||
              (tm.mode == .add && tm.types.isEmpty && tm.supertypes.isEmpty && tm.removeTypes.isEmpty)
          if alreadyHandled then g
          else
            g.createEffect (.layered (.objects #[enteredId])
              (.types tm.mode tm.types tm.subtypes tm.supertypes tm.removeTypes) .indefinite) (cause := some cause)
        | none => g
      let g :=
        match mods.attachTo? with
        | some hostExpr =>
          match (resolveLiveObjects g env hostExpr)[0]? with
          | some host =>
            if host.isOnBattlefield then g.attachSourceTo (g.object! enteredId) host else g
          | none => g
        | none => g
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
      if o.isOnBattlefield && (g.baseCard o).otherFace.isSome && !g.cantTransform o then
        let g := g.beginResolutionChoice ctx.controller
          (.chooseBool "transform it (accept), or decline"
            (defaultAns := .decline) (sourceId := some o.id))
          s!"{(g.player ctx.controller).name} may transform {g.name o}"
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
  match g.followMovedToZone? fromId (· == .exile) with
  | none => g
  | some moved =>
    let g :=
      if mods.linkToSource then
        match ctx.sourceId with
        | some sid =>
          if (g.findObject? sid).isSome then g.changeObject sid (.pushLinkedExile moved.id) else g
        | none => g
      else g
    let g :=
      match mods.grantPlayPerm? with
      | some gp =>
        if gp.castNow then g else grantPlayPermToMoved g env fromId gp cause
      | none => g
    let impulseNextTurn := mods.grantPlayPerm?.any fun gp =>
      !gp.castNow && match gp.duration with | .untilEndOfNextTurnOf _ => true | _ => false
    if impulseNextTurn then
      g.logMsg s!"{(g.player ctx.controller).name} exiles {cardName} and may play it until the end of their next turn"
    else
      g.logMsg s!"{cardName} is exiled"

/-- Place a single object `o` into a library at `pos` with optional shuffle and logging. -/
def finishLibraryPlacement (g : Game) (env : EvalEnv) (o : GameObject)
    (whose : DestOwnerSpec) (pos : LibraryPosSpec) (verb : ZoneVerb)
    (mods : MoveMods) (cause : EventCause) : Game :=
  let dstP := resolveDestPlayer g env o whose
  let oName := g.name o
  if pos == .bottomRandom then
    g.requestOrderInto #[o.id] (.library dstP)
      s!"{(g.player dstP).name} puts {oName} on the bottom of their library in a random order"
      (cause := some cause)
  else
    let lpos := EvalExpr.evalLibraryPos g env pos
    let (g, _) := g.move o.id (.library dstP) none (verb := some verb)
      (libraryPosition := some lpos) (cause := some cause)
    if mods.shuffleAfter || verb == .shuffleIntoLibrary || lpos == .shuffledIn then
      let g :=
        if (g.followMovedToZone? o.id (· == .library dstP)).isSome then
          g.logMsg s!"{(g.player dstP).name} shuffles {oName} into their library"
        else g
      g.shuffleThen dstP .none
    else if (g.followMovedToZone? o.id (· == .library dstP)).isSome then
      let side := match lpos with | .top => "top" | .bottom => "bottom" | _ => "library"
      g.logMsg s!"{(g.player dstP).name} puts {oName} on the {side} of their library"
    else g

private def enterModsOfMoveMods (mods : MoveMods) : Array EnterMod := Id.run do
  let mut em : Array EnterMod := #[]
  if mods.enterLoseAllAbilities then em := em.push .loseAllAbilities
  if !mods.enterKeywords.isEmpty then em := em.push (.keywords mods.enterKeywords)
  if mods.enterAsManifest then em := em.push .manifest
  if mods.assimilateOnEnter then em := em.push .assimilate
  if let some tm := mods.enterTypeMod? then
    for s in tm.subtypes do
      em := em.push (.additionalSubtype s)
  if mods.attacking then em := em.push .attacking
  return em

def moveModsHasExtraEnterMods (mods : MoveMods) : Bool :=
  !mods.enterCounters.isEmpty || !mods.enterCountersIf.isEmpty || !mods.enterKeywords.isEmpty ||
    mods.enterLoseAllAbilities || mods.enterTypeMod?.isSome ||
    mods.goaded || mods.attachTo?.isSome || mods.enterAsPredefined?.isSome ||
    mods.enterFaceDown || mods.enterAsManifest || mods.assimilateOnEnter ||
    mods.attacking || mods.mayTransformOnEnter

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
      let g := g.logMsg s!"{cardName} returns to the battlefield{tappedTxt} under {(g.player dstP).name}'s control"
      let src := (ctx.sourceId.bind g.findObject?).orElse (fun _ => g.findObject? entered.id)
      let g := g.registerDelayedTrigger { controller := dstP, source := src, kind := .endStepExile entered.id, cause }
      match g.findObject? entered.id with
      | some ent => if ent.isOnBattlefield then g.afterPermanentEnters ent else g
      | none => g
    else g

def finishExileReturnBriefly (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (cardName : String) (returnable : Bool) (cause : EventCause)
    (tapped : Bool := true) (mods : MoveMods := {}) : Game :=
  match g.followMovedToZone? fromId (· == .exile) with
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
        (enterMods := enterMods) (cause := some cause)
      if g.sbaPaused then
        g.chainTask (.interp {
          ctx, queue := #[],
          stack := #[.afterReturnTappedEndStepExile dstP moved.id cardName cause tapped mods] })
      else
        finishReturnTappedEndStepExile g ctx dstP moved.id cardName cause tapped mods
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

def finishExileImmediateReturn (g : Game) (ctx : InterpCtx) (dstP : PlayerId)
    (fromId : ObjectId) (tapped : Bool) (mods : MoveMods) (exileAtEndStep : Bool)
    (cause : EventCause) : Game :=
  match g.followMovedToZone? fromId (· == .exile) with
  | none => g
  | some moved =>
    if moved.printed.isToken then g
    else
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
        (enterMods := enterMods) (cause := some cause)
      if g.sbaPaused then
        g.chainTask (.interp {
          ctx, queue := #[], stack := #[.afterReturnImmediate moved.id mods exileAtEndStep cause] })
      else
        finishReturnImmediate g ctx moved.id mods exileAtEndStep cause

def execImmediateFlickerExileLoop (g : Game) (ctx : InterpCtx)
    (remaining allItems : Array ImmediateFlickerItem) (mods : MoveMods)
    (exileAtEndStep briefLog : Bool) (cause : EventCause) : Game := Id.run do
  let mut g := g
  for i in [0:remaining.size] do
    let item := remaining[i]!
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
    let (item, movedId) := remaining[i]!
    match g.findObject? movedId with
    | some o =>
      if o.zone == .exile && !o.printed.isToken then
        let (g', _) := g.putOntoBattlefield movedId item.dstP
          (tapped := item.tapped) (returnedAsArtifact := returnedAsArtifact)
          (extraEntersWith := extraCounters)
          (onlyFoodArtifact := onlyFood)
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
    let (item, movedId) := returned[k]!
    match g.followMovedToZone? movedId (· == .battlefield) with
    | some entered =>
      if entered.isOnBattlefield then
        let env := interpEnv g ctx
        g := applyEnterModsToMoved g env ctx entered.id mods cause
        if briefLog then
          let tappedTxt := if item.tapped then " tapped" else ""
          g := g.logMsg s!"{item.cardName} returns to the battlefield{tappedTxt} under {(g.player item.dstP).name}'s control"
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
    match g.followMovedToZone? item.origId (· == .exile) with
    | some moved =>
      if briefLog then
        g := g.logMsg s!"{item.cardName} is exiled"
      if item.returnable && !moved.printed.isToken then
        toReturn := toReturn.push (item, moved.id)
    | none => pure ()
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

private def moveOneObject (g : Game) (env : EvalEnv) (ctx : InterpCtx) (o : GameObject)
    (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods) (cause : EventCause)
    (discardChooser? : Option PlayerId := none) :
    Game × Option InterpCont :=
  let oName := g.name o
  match dest, verb with
  | .graveyard, .destroy =>
    (if o.isOnBattlefield then
       g.destroyPermanent o (cause := some cause)
     else g, none)
  | .graveyard, .sacrifice =>
    if o.isOnBattlefield then
      let msg :=
        if some o.id == ctx.sourceId then s!"{oName} is sacrificed"
        else s!"{(g.player (g.controllerOf o |>.getD ctx.controller)).name} sacrifices {oName}"
      (g.sacrificeToGraveyard o msg (cause := some cause), none)
    else (g, none)
  | .graveyard, .discard =>
    let p := match o.zone with | .hand q => q | _ => o.owner
    (g.discardFromHand p o.id (chooser := discardChooser?) (cause := some cause), none)
  | .graveyard, _ =>
    let (g, _) := g.move o.id (.graveyard o.owner) none (verb := some verb) (cause := some cause)
    (g, none)
  | .hand toWho, _ =>
    let dstP := resolveDestPlayer g env o toWho
    if o.zone == .stack then (g.returnStackSpell o.id, none)
    else (g.returnToHand o.id dstP (cause := some cause), none)
  | .exile, _ =>
    if mods.exileUntilSourceLeaves then
      let hasSource := (ctx.sourceId.bind g.findObject?).any (·.isOnBattlefield)
      if !hasSource then
        (g.logMsg "The source has left the battlefield. Nothing is exiled.", none)
      else
        let canExile := o.isOnBattlefield || (match o.zone with | .hand _ => true | _ => false)
        (if canExile then
           g.exileUntilSourceLeaves ctx.sourceId o (cause := some cause)
         else g, none)
    else
      match mods.delayedReturn? with
      | some (.immediately tapped under) =>
        let dstP := resolveDestPlayer g env o under
        if dstP == o.owner && !moveModsHasExtraEnterMods mods then
          (g.flickerPermanents #[o.id] (logText := "is exiled, then returned to the battlefield")
            (tapped := tapped) (cause := some cause), none)
        else
          let (g, _) := g.move o.id .exile none (cause := some cause)
          if g.sbaPaused then
            (g.chainTask (.interp {
              ctx, queue := #[],
              stack := #[.afterExileImmediateReturn dstP o.id tapped mods false cause] }), none)
          else
            (finishExileImmediateReturn g ctx dstP o.id tapped mods false cause, none)
      | some (.atNextEndStep _ _) =>
        (g.exileUntilNextEndStep o (cause := some cause), none)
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
      | none =>
        let exileCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
          let n := (EvalExpr.evalValue g env ve).toNat
          if n > 0 then some (k, n) else none
        let (g, _) := g.move o.id .exile none
          (extraEntersWith := exileCounters)
          (faceDown? := if mods.enterFaceDown then some true else none) (cause := some cause)
        if g.sbaPaused then
          (g, some (.afterExileMove o.id oName mods cause))
        else
          (finishExileMove g env ctx o.id oName mods cause, none)
  | .battlefield under, _ =>
    let dstP := resolveDestPlayer g env o under
    let baseCounters : CounterBag := mods.enterCounters.filterMap fun (k, ve) =>
      let n := (EvalExpr.evalValue g env ve).toNat
      if n > 0 then some (k, n) else none
    let condCounters : CounterBag := mods.enterCountersIf.filterMap fun (pred, k, ve) =>
      if EvalExpr.evalObjectPred g env (.live o) pred then
        let n := (EvalExpr.evalValue g env ve).toNat
        if n > 0 then some (k, n) else none
      else none
    let extraCounters0 := condCounters.foldl (fun acc (k, n) => acc.add k n) baseCounters
    let extraCounters :=
      if mods.assimilateOnEnter then extraCounters0.add .plusOnePlusOne 1 else extraCounters0
    let returnedAsArtifact :=
      mods.enterTypeMod?.any fun tm => tm.mode == .set && tm.types == #[.artifact]
    let enterMods := enterModsOfMoveMods mods
    if mods.attacking then
      let logKind : EnteringAttackLog :=
        if extraCounters.any (fun (k, _) => k == .finality) then .grimReaper
        else .putOntoBattlefield
      let options := g.legalEnteringAttackTargets dstP
      let item := EnteringAttackItem.card o.id dstP ctx.controller mods.tapped returnedAsArtifact
        extraCounters enterMods.toList logKind options
      (g.promptEnteringAttackItems #[item] (cause := some cause), none)
    else
      let fromGyOrExile := match o.zone with | .graveyard _ | .exile => true | _ => false
      let (g, _) := g.putOntoBattlefield o.id dstP
        (tapped := mods.tapped) (returnedAsArtifact := returnedAsArtifact)
        (extraEntersWith := extraCounters)
        (onlyFoodArtifact := mods.enterAsPredefined? == some .food)
        (enterMods := enterMods) (cause := some cause)
      if g.sbaPaused then
        (g, some (.afterPutToBattlefield o.id fromGyOrExile mods cause))
      else
        finishPutToBattlefield g env ctx o.id fromGyOrExile mods cause
  | .library whose pos ownerChoosesTopBottom, _ =>
    if ownerChoosesTopBottom && o.isOnBattlefield then
      let topLabel : String :=
        match pos with
        | .fromTop (.const 1) => "second from the top"
        | .fromTop (.const 2) => "third from the top"
        | _ => "top"
      let defaultIdx : Nat := if topLabel == "top" then 1 else 0
      let g := g.beginResolutionChoice o.owner
        (.chooseOption (.mode (.interp true topLabel (some o.id) false defaultIdx (some ctx.controller))
          #[0, 1] s!"choose {topLabel} (mode 1) or bottom (mode 2)"))
        s!"{(g.player o.owner).name} puts {oName} {topLabel} or on the bottom of their library"
      (g, some (.afterLibraryTopBottom o.id whose pos verb { mods with choice? := none } cause))
    else
      (finishLibraryPlacement g env o whose pos verb mods cause, none)

partial def execMoveLoopStep (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (ids : Array ObjectId) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (cause : EventCause) (discardChooser? : Option PlayerId := none) :
    Game × Array InterpCont := Id.run do
  if ids.isEmpty then
    return (g, #[])
  let mut g := g
  let prevPending := g.pending
  let prevRandom := g.afterRandom
  for i in [0:ids.size] do
    let id := ids[i]!
    match g.findObject? id with
    | none => pure ()
    | some cur =>
      let (g1, cont?) := moveOneObject g env ctx cur dest verb mods cause discardChooser?
      g := g1
      let rem := ids.extract (i + 1) ids.size
      if g.sbaPaused then
        let mut cs : Array InterpCont := #[]
        if !rem.isEmpty then
          cs := cs.push (.afterMoveLoop rem dest verb mods cause discardChooser?)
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
          cs := cs.push (.afterMoveLoop rem dest verb mods cause discardChooser?)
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
def offerResolutionCastOrPlay (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (cards : Array GameObject) (permSpec : GrantPlayPermSpec)
    (cause : EventCause) (ceaseCopiesOnFinish : Bool := false) : Game :=
  let _ := cause
  let beneficiary :=
    (permSpec.beneficiary?.bind fun pe => (EvalExpr.evalPlayer g env pe)[0]?).getD ctx.controller
  let cleanupCopies (g : Game) : Game :=
    if ceaseCopiesOnFinish then g.ceaseExiledCopies (cards.map (·.id)) else g
  if permSpec.maxCasts? == some 0 || !g.stillInGame beneficiary then
    cleanupCopies g
  else if !permSpec.condition?.all (EvalExpr.evalCondition g env) then
    cleanupCopies g
  else
    let maxMv? := permSpec.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
    let forcedPerm := permSpec.freeCast || permSpec.payLifeInsteadOfMana
    let canMorphObj (o : GameObject) : Bool :=
      ({ g.baseCard o with keywords := g.currentKeywords o }).morph.isSome &&
        !forcedPerm && !g.spellNameForbidden ""
    let isEligibleCard (o : GameObject) : Bool :=
      let castableOrCopy :=
        isCastableObject o ||
          (o.isCopy && !o.printed.isToken && o.zone != .stack && o.zone != .battlefield)
      let landOrSpellOk :=
        if g.isLand o then
          (permSpec.landsAllowed && !o.isCopy && !o.printed.isToken) || canMorphObj o
        else
          castableOrCopy
      landOrSpellOk &&
        permSpec.filter?.all (evalCastFilter g env o) &&
        maxMv?.all (fun m => g.objectManaValue o ≤ m)
    let eligibleObjs := cards.filter isEligibleCard
    let eligible := eligibleObjs.map (·.id)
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
      let anyLandEligible := permSpec.landsAllowed && eligibleObjs.any (g.isLand ·)
      let hasPayMods :=
        permSpec.payLifeInsteadOfMana || permSpec.anyManaColor || permSpec.anyManaType ||
          permSpec.extraGenericCost > 0
      let canUseLegacyExileUpTo :=
        permSpec.freeCast && castsAllowed > 1 && !ceaseCopiesOnFinish &&
          !permSpec.landsAllowed && !permSpec.exileOnResolveInstead &&
          !hasPayMods && maxMv?.isNone && allExile &&
          permSpec.maxCasts?.isSome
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
            if permSpec.freeCast then "may cast the copy without paying its mana cost (accept/cast or decline)"
            else "may cast the copy (accept/cast or decline)"
          else if permSpec.landsAllowed && anyLandEligible then
            s!"may play a card{payDesc}, or decline"
          else
            s!"may cast a spell{payDesc}, or decline"
        let logMsg :=
          if useMulti then
            s!"{(g.player beneficiary).name} may {verb} up to {castsAllowed} cards{payDescPl}"
          else if ceaseCopiesOnFinish && eligible.size == 1 then
            let copyName := g.name eligibleObjs[0]!
            s!"{(g.player beneficiary).name} may cast the copy of {copyName}{payDesc}"
          else if permSpec.landsAllowed && anyLandEligible then
            s!"{(g.player beneficiary).name} may play a card{payDesc}"
          else
            s!"{(g.player beneficiary).name} may cast a spell{payDesc}"
        let defaultTryCast : Bool :=
          if useMulti || ceaseCopiesOnFinish then false
          else if permSpec.freeCast then true
          else !allExile
        g.beginResolutionChoice beneficiary
          (.castDuringResolution {
            eligible
            withoutPaying := permSpec.freeCast
            exileInstantSorceryInstead := permSpec.exileOnResolveInstead
            maxManaValue? := maxMv?.map Int.ofNat
            acceptSingle := eligible.size == 1 && (!permSpec.freeCast || ceaseCopiesOnFinish || permSpec.landsAllowed)
            defaultTryCast
            agentTryCast := true
            filter
            cleanup
            landsAllowed := permSpec.landsAllowed
            payLifeInsteadOfMana := permSpec.payLifeInsteadOfMana
            anyMana := permSpec.anyManaColor || permSpec.anyManaType
            extraGenericCost := permSpec.extraGenericCost
            ceaseCopiesOnFinish
            prompt
          })
          logMsg

def finishCopyAndCastCopies (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (exiledIds : Array ObjectId) (gp : GrantPlayPermSpec) (cause : EventCause) : Game :=
  let beneficiary :=
    (gp.beneficiary?.bind fun pe => (EvalExpr.evalPlayer g env pe)[0]?).getD ctx.controller
  if gp.maxCasts? == some 0 || !g.stillInGame beneficiary ||
      !gp.condition?.all (EvalExpr.evalCondition g env) then g
  else
  let resolvedPerm := (resolvePlayPerm g env gp).1
  let reqSub? := resolvedPerm.requireSubtype
  let reqCond? := resolvedPerm.requireCondition?
  let maxMv? := gp.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat)
  let forcedPerm := gp.freeCast || gp.payLifeInsteadOfMana
  let (g, copies) := g.withBatchReturn (some cause) fun g =>
    exiledIds.foldl (fun (acc : Game × Array ObjectId) id =>
      let (g, cs) := acc
      match g.findObject? id with
      | some card =>
        let canMorph :=
          ({ g.baseCard card with keywords := g.currentKeywords card }).morph.isSome &&
            !forcedPerm && !g.spellNameForbidden ""
        if card.zone != .exile || card.printed.isToken || !isCastableObject card ||
            (g.isLand card && !canMorph) ||
            !gp.filter?.all (evalCastFilter g env card) ||
            !maxMv?.all (fun m => g.objectManaValue card ≤ m) then (g, cs)
        else
          let base := g.copiableValues card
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
            extraGenericCost := gp.extraGenericCost }) (cause := some cause)
          (g, cs.push copyId)
      | none => (g, cs)) (g, #[])
  if copies.isEmpty then g
  else if gp.maxCasts? == some 1 && gp.maxTotalManaValue?.isNone && copies.size == 1 then
    let copyId := copies[0]!
    let copyName := (g.findObject? copyId).map g.name |>.getD "the card"
    g.beginResolutionChoice beneficiary
      (.castDuringResolution {
        eligible := #[copyId]
        withoutPaying := gp.freeCast
        exileInstantSorceryInstead := gp.exileOnResolveInstead
        payLifeInsteadOfMana := gp.payLifeInsteadOfMana
        anyMana := gp.anyManaColor || gp.anyManaType
        extraGenericCost := gp.extraGenericCost
        acceptSingle := true
        defaultTryCast := false
        agentTryCast := true
        cleanup := .ceaseCopy
        prompt :=
          if gp.freeCast then "may cast the copy without paying its mana cost (accept/cast or decline)"
          else "may cast the copy (accept/cast or decline)"
      })
      (if gp.freeCast then
        s!"{(g.player beneficiary).name} may cast the copy of {copyName} without paying its mana cost"
       else
        s!"{(g.player beneficiary).name} may cast the copy of {copyName}")
  else
    let maxMv := gp.maxTotalManaValue?.map (fun v => (EvalExpr.evalValue g env v).toNat) |>.getD 1000
    let maxCasts := gp.maxCasts?.getD copies.size
    let baseSpec := ResolutionCastSpec.freeCopies copies maxMv maxCasts
    g.beginResolutionChoice beneficiary
      (.castDuringResolution { baseSpec with
        withoutPaying := gp.freeCast
        exileInstantSorceryInstead := gp.exileOnResolveInstead
        payLifeInsteadOfMana := gp.payLifeInsteadOfMana
        anyMana := gp.anyManaColor || gp.anyManaType
        extraGenericCost := gp.extraGenericCost })
      (if gp.freeCast then
        s!"{(g.player beneficiary).name} may cast copies without paying their mana costs"
       else
        s!"{(g.player beneficiary).name} may cast copies")

def execCopyAndCastExileOnly (g : Game) (ctx : InterpCtx)
    (remainingIds : Array ObjectId) (exiledIds : Array ObjectId)
    (gp : GrantPlayPermSpec) (cause : EventCause)
    (pendingFrom? : Option (ObjectId × String) := none) : Game × Array ObjectId := Id.run do
  let mut g := g
  let mut xs := exiledIds
  if let some (fid, fName) := pendingFrom? then
    if let some moved := g.followMovedToZone? fid (· == .exile) then
      g := g.logMsg s!"{fName} is exiled"
      xs := xs.push moved.id
  for i in [0:remainingIds.size] do
    let id := remainingIds[i]!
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
      if let some moved := g.followMovedToZone? cur.id (· == .exile) then
        g := g.logMsg s!"{oName} is exiled"
        xs := xs.push moved.id
  return (g, xs)

private partial def flattenPredAtoms (pred : ObjectPred) : Array ObjectPred :=
  match pred with
  | .all ps => ps.foldl (fun acc p => acc ++ flattenPredAtoms p) #[]
  | p => #[p]

/-- Recognizes standard nonland (`some false`) and nonland-permanent (`some true`)
revealed-hand predicates (ignoring redundant `.isKind .card` atoms). Any narrower
or broader predicate returns `none` so generalized candidate filtering is used. -/
private def standardRevealedHandPred? (pred : ObjectPred) : Option Bool :=
  let atoms := (flattenPredAtoms pred).filter (· != .isKind .card)
  let nonland := ObjectPred.not (.hasType .land)
  let permCard := ObjectPred.isKind .permanentCard
  if atoms.size == 1 && atoms[0]! == nonland then
    some false
  else if atoms.size == 2 && atoms.contains nonland && atoms.contains permCard then
    some true
  else
    none

private def isTrivialHandCardPred (pred : ObjectPred) : Bool :=
  (flattenPredAtoms pred).all fun
    | .anyObject | .isKind .card => true
    | _ => false

/-- Restrict `cands` to those attaining the maximum (`wantMax = true`) or
minimum (`wantMax = false`) value of `metric`. -/
def filterExtremeMetric (g : Game) (cands : Array GameObject)
    (wantMax : Bool) (metric : ObjectMetric) : Array GameObject :=
  let scored : Array (GameObject × Int) := cands.filterMap fun o =>
    let val? : Option Int :=
      match metric with
      | .one => some 1
      | .name => if (g.name o).isEmpty then none else some 1
      | .stat sk => EvalExpr.viewStat? g (.live o) sk
      | .counterCount k? => some (Int.ofNat (EvalExpr.viewCounterCount (.live o) k?))
      | .colorCount => some (Int.ofNat (g.colors o).count)
    val?.map (o, ·)
  match scored[0]? with
  | none => #[]
  | some (_, v0) =>
    let best := scored.foldl (fun acc (_, v) => if wantMax then max acc v else min acc v) v0
    (scored.filter (·.2 == best)).map Prod.fst

def execMoveZone (g : Game) (ctx : InterpCtx) (objs : ObjectExpr) (dest : DestZoneSpec)
    (verb : ZoneVerb) (mods : MoveMods) : Game × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  -- Fast-path: mill top N of library via `Game.mill` (preserves CR 701.17 & replacement pauses)
  match objs, dest, verb with
  | .topOfLibrary whoExpr countExpr, .graveyard, .mill =>
    let n := (EvalExpr.evalValue g env countExpr).toNat
    let pids := EvalExpr.evalPlayer g env whoExpr
    let g' :=
      if pids.isEmpty then g
      else if pids.size == 1 then g.mill pids[0]! n (cause := some cause)
      else g.millOpponentsOnly pids n (cause := some cause)
    (g', #[])
  | _, _, _ =>
    -- Handle interactive `MoveMods.choice?` (sacrifice/discard/put-from-hand/keep-destroy-rest)
    match mods.choice? with
    | some ch =>
      let chooser? : Option PlayerId :=
        match ch.chooser with
        | .controller => some ctx.controller
        | .owner => some ctx.controller
        | .player pe => (EvalExpr.evalPlayer g env pe)[0]?
      match chooser? with
      | none => (g, #[])
      | some chooser =>
      let cands := resolveLiveObjects g env objs
      let cands :=
        match ch.filter? with
        | some fp => cands.filter (fun o => EvalExpr.evalObjectPred g env (.live o) fp)
        | none => cands
      let cands : Array GameObject :=
        match ch.extremeMetric? with
        | none => cands
        | some (wantMax, metric) => filterExtremeMetric g cands wantMax metric
      let (lo, hi) := evalInterpCountRange g env ch.count
      let hasObjPred : Bool :=
        match objs with
        | .inZones .yourHand p | .inZones (.handOf _) p => !isTrivialHandCardPred p
        | _ => true
      let isFiltered : Bool :=
        ch.filter?.isSome || ch.extremeMetric?.isSome || hasObjPred
      if ch.revealFirst then
        let revealHandVictim? : Option (PlayerId × ObjectPred) :=
          match objs with
          | .inZones (.handOf victimExpr) pred =>
            (EvalExpr.evalPlayer g env victimExpr)[0]?.map (·, pred)
          | .inZones .yourHand pred => some (ctx.controller, pred)
          | _ => none
        match verb, revealHandVictim? with
        | .discard, some (victim, pred) =>
          let stdPerm? :=
            if ch.filter?.isNone && ch.extremeMetric?.isNone && lo == 1 && hi == 1 then
              standardRevealedHandPred? pred
            else none
          if let some permanentOnly := stdPerm? then
            let choices := g.revealedHandChoices victim permanentOnly
            if choices.size == 1 then
              let g := g.revealHand victim
              (g.discardFromHand victim choices[0]! (chooser := some chooser), #[])
            else
              (g.beginRevealDiscard chooser victim permanentOnly, #[])
          else
            let g := g.revealHand victim
            let handCands := cands.filter fun o => o.zone == .hand victim && isDiscardableCard o
            if handCands.isEmpty || hi == 0 then
              (g.logMsg s!"{(g.player victim).name} has no matching card to discard", #[])
            else if handCands.size ≤ lo then
              let discChooser? := if victim == chooser then none else some chooser
              g.withBatchReturn (some cause) fun g =>
                execMoveLoopStep g env ctx (handCands.map (·.id)) dest verb { mods with choice? := none } cause
                  (discardChooser? := discChooser?)
            else
              let hiEff := min hi handCands.size
              let canDecline := lo == 0
              let discChooser? := if victim == chooser then none else some chooser
              let prompt :=
                if canDecline then s!"choose up to {hiEff} revealed card(s) from {(g.player victim).name}'s hand to discard, or decline"
                else if lo == hiEff then s!"choose {lo} revealed card(s) from {(g.player victim).name}'s hand to discard"
                else s!"choose {lo} to {hiEff} revealed card(s) from {(g.player victim).name}'s hand to discard"
              (g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := handCands.map (·.id)
                  prompt
                  policy := .range lo hiEff canDecline
                  defaultPick := if lo > 0 then .first lo else if victim == chooser then .decline else .first hiEff
                  action := .resumeInterp
                  subjectPlayer? := if victim == chooser then none else some victim
                  acceptDiscardAlias := true
                  liveZone? := uniformLiveZone chooser handCands
                  autoResolveOnSingle := lo > 0 && lo == hiEff
                })
                s!"{(g.player chooser).name} chooses from {(g.player victim).name}'s revealed hand",
               #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } #[] cause discChooser?)])
        | .exile, some (victim, pred) =>
          let stdNonland :=
            ch.filter?.isNone && ch.extremeMetric?.isNone && lo == 1 && hi == 1 &&
            standardRevealedHandPred? pred == some false &&
            !mods.exileUntilSourceLeaves && mods.delayedReturn?.isNone &&
            !mods.enterFaceDown && mods.enterCounters.isEmpty &&
            !mods.linkToSource && mods.grantPlayPerm?.isNone
          if stdNonland then
            let g := g.revealHand victim
            let choices := g.revealedHandChoices victim false
            if choices.isEmpty then
              (g.logMsg s!"{(g.player victim).name} has no nonland card", #[])
            else
              (g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := choices
                  prompt := s!"choose a nonland card from {(g.player victim).name}'s hand to exile"
                  policy := .range 1 1 false
                  defaultPick := .first 1
                  action := .resumeInterp
                  subjectPlayer? := some victim
                })
                s!"{(g.player chooser).name} chooses a nonland card to exile",
               #[.onObjectsChoice (.exileRevealedHand chooser victim ctx.sourceId cause)])
          else
            let g := g.revealHand victim
            let handCands := cands.filter fun o => o.zone == .hand victim && isDiscardableCard o
            if handCands.isEmpty || hi == 0 then
              (g.logMsg s!"{(g.player victim).name} has no matching card to exile", #[])
            else if handCands.size ≤ lo then
              g.withBatchReturn (some cause) fun g =>
                execMoveLoopStep g env ctx (handCands.map (·.id)) dest verb { mods with choice? := none } cause
            else
              let hiEff := min hi handCands.size
              let canDecline := lo == 0
              let prompt :=
                if canDecline then s!"choose up to {hiEff} revealed card(s) from {(g.player victim).name}'s hand to exile, or decline"
                else if lo == hiEff then s!"choose {lo} revealed card(s) from {(g.player victim).name}'s hand to exile"
                else s!"choose {lo} to {hiEff} revealed card(s) from {(g.player victim).name}'s hand to exile"
              (g.beginResolutionChoice chooser
                (.chooseObjects {
                  candidates := handCands.map (·.id)
                  prompt
                  policy := .range lo hiEff canDecline
                  defaultPick := if lo > 0 then .first lo else if victim == chooser then .decline else .first hiEff
                  action := .resumeInterp
                  subjectPlayer? := if victim == chooser then none else some victim
                  liveZone? := uniformLiveZone chooser handCands
                  autoResolveOnSingle := lo > 0 && lo == hiEff
                })
                s!"{(g.player chooser).name} chooses from {(g.player victim).name}'s revealed hand",
               #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } #[] cause)])
        | _, _ =>
          let cands := cands.filter fun o =>
            match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
          let owner? : Option PlayerId := cands[0]?.map GameObject.owner
          let g :=
            match owner? with
            | some own =>
              let revNames := String.intercalate ", " (cands.toList.map g.name)
              (g.record (GameEvent.revealed g.turnNumber own (cands.map GameObject.id) (cause := some cause))).logMsg
                s!"{(g.player own).name} reveals {revNames}"
            | none => g
          if cands.isEmpty || hi == 0 then (g, #[])
          else if cands.size ≤ lo then
            g.withBatchReturn (some cause) fun g =>
              execMoveLoopStep g env ctx (cands.map (·.id)) dest verb { mods with choice? := none } cause
          else
            let hiEff := min hi cands.size
            let canDecline := lo == 0
            let prompt :=
              if canDecline then s!"choose up to {hiEff} revealed card(s), or decline"
              else if lo == hiEff then s!"choose {lo} revealed card(s)"
              else s!"choose {lo} to {hiEff} revealed card(s)"
            (g.beginResolutionChoice chooser
              (.chooseObjects {
                candidates := cands.map (·.id)
                prompt
                policy := .range lo hiEff canDecline
                defaultPick := if lo > 0 then .first lo else .first hiEff
                action := .resumeInterp
                subjectPlayer? := if owner? == some chooser then none else owner?
                liveZone? := uniformLiveZone chooser cands
                autoResolveOnSingle := lo > 0 && lo == hiEff
              })
              s!"{(g.player chooser).name} chooses from the revealed cards",
             #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } #[] cause)])
      else if verb == .discard && !ch.invertSelection then
        let cands := cands.filter isDiscardableCard
        let choosers : Array PlayerId :=
          match ch.chooser with
          | .controller | .owner => #[ctx.controller]
          | .player pe => EvalExpr.evalPlayer g env pe
        if ch.atRandom then
          if cands.isEmpty || hi == 0 then
            (g.logMsg s!"{(g.player chooser).name} has no card to discard", #[])
          else if cands.size == 1 then
            (g.discardFromHandRandomly chooser cands[0]!.id, #[])
          else
            (g.changes #[
              .pending (.resolveRandom (.chooseObject (cands.map (·.id)))),
              .afterRandom (.continueInterpreter chooser)],
             #[.afterRandomObject (.discard chooser)])
        else if hi == 0 then
          (g, #[])
        else if let some (.hasType ty) := ch.unlessMatching? then
          let g := g.changes #[.thirstDiscardsLeft lo, .thirstDiscardType ty]
          (g.beginDiscardCards choosers, #[])
        else if !isFiltered && lo == hi then
          (g.beginDiscardCards choosers lo, #[])
        else if choosers.size > 1 then
          let ordered := g.apnapOrder.filter fun p => g.stillInGame p && choosers.contains p
          if ordered.isEmpty then (g, #[])
          else
            (g, #[.collectPlayersChoice
              (.discardCards lo hi none (some objs) ch.filter? ch.extremeMetric?)
              none ordered #[]])
        else if cands.isEmpty then
          (g.logMsg s!"{(g.player chooser).name} has no card to discard", #[])
        else if cands.size ≤ lo then
          let handOwner? : Option PlayerId := cands[0]?.bind fun o =>
            match o.zone with | .hand q => some q | _ => none
          let discChooser? := if handOwner? == some chooser then none else some chooser
          g.withBatchReturn (some cause) fun g =>
            execMoveLoopStep g env ctx (cands.map (·.id)) dest verb { mods with choice? := none } cause
              (discardChooser? := discChooser?)
        else
          let hiEff := min hi cands.size
          let canDecline := lo == 0
          let handOwner? : Option PlayerId := cands[0]?.bind fun o =>
            match o.zone with | .hand q => some q | _ => none
          let discChooser? := if handOwner? == some chooser then none else some chooser
          let prompt :=
            if canDecline then s!"may discard up to {hiEff} card(s), or decline"
            else if lo == 1 && hiEff == 1 then "choose a card to discard"
            else if lo == hiEff then s!"choose {lo} card(s) to discard"
            else s!"choose {lo} to {hiEff} card(s) to discard"
          (g.beginResolutionChoice chooser
            (.chooseObjects {
              candidates := cands.map (·.id)
              prompt
              policy := .range lo hiEff canDecline
              defaultPick := if lo > 0 then .first lo else .decline
              action := .resumeInterp
              subjectPlayer? := if handOwner? == some chooser then none else handOwner?
              acceptDiscardAlias := true
              liveZone? := uniformLiveZone chooser cands
              autoResolveOnSingle := lo > 0 && lo == hiEff
            })
            s!"{(g.player chooser).name} chooses card(s) to discard",
           #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } #[] cause discChooser?)])
      else if verb == .sacrifice && !ch.invertSelection then
        let cands := cands.filter (fun o => !g.cantSacrificeObject chooser o)
        let isCreatureSac :=
          match objs with
          | .inZones .battlefield (.all ps) => ps.contains (.hasType .creature)
          | .inZones .battlefield (.hasType .creature) => true
          | _ => false
        if cands.isEmpty || hi == 0 then
          if isCreatureSac then
            (g.logMsg s!"{(g.player chooser).name} has no creature to sacrifice", #[])
          else
            (g.logMsg s!"{(g.player chooser).name} has no permanent to sacrifice", #[])
        else if ch.extremeMetric?.isNone && lo == 1 && hi == 1 && cands.all (g.isCreature ·) &&
            cands.size == (g.sacrificeCreatureChoices chooser).size then
          (g.beginSacrificeCreature chooser, #[])
        else if cands.size ≤ lo then
          let preBf := g.battlefield
          let pairs := cands.map fun o => (chooser, o.id)
          (g.withBatch (some cause) fun g =>
            g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[])
        else if ch.extremeMetric? == some (false, .stat .power) && lo == 1 && hi == 1 then
          (g.beginResolutionChoice chooser
            (.chooseObjects {
              candidates := cands.map (·.id)
              prompt := "choose a least-power creature to sacrifice"
              policy := .range 1 1 false
              defaultPick := .first 1
              action := .sacrificeOne " (least power)"
              acceptSacrificeAlias := true
              liveZone? := some .battlefield
              autoResolveOnSingle := true
            })
            s!"{(g.player chooser).name} has creatures tied for least power and chooses one to sacrifice", #[])
        else
          let hiEff := min hi cands.size
          let canDecline := lo == 0
          let prompt :=
            if canDecline then s!"may sacrifice up to {hiEff} permanent(s), or decline"
            else if lo == 1 && hiEff == 1 then "choose a permanent to sacrifice"
            else if lo == hiEff then s!"choose {lo} permanent(s) to sacrifice"
            else s!"choose {lo} to {hiEff} permanent(s) to sacrifice"
          (g.beginResolutionChoice chooser
            (.chooseObjects {
              candidates := cands.map (·.id)
              prompt
              policy := .range lo hiEff canDecline
              defaultPick := if canDecline then .decline else .first lo
              action := .resumeInterp
              acceptSacrificeAlias := lo ≤ 1 && hiEff == 1
              liveZone? := some .battlefield
              autoResolveOnSingle := lo > 0 && lo == hiEff
            })
            s!"{(g.player chooser).name} chooses permanent(s) to sacrifice",
           #[.onObjectsChoice (.sacrificeObjects chooser cause)])
      else if ch.invertSelection && verb == .destroy then
        let ids := cands.map (·.id)
        (g.offerCardChoice chooser ids hi .keepDestroyRest
          s!"{(g.player chooser).name} chooses up to {hi} creatures to keep" (cause := some cause), #[])
      else if dest == .battlefield .controller && !cands.isEmpty &&
          chooser == ctx.controller && lo == 0 && !mods.tapped && !moveModsHasExtraEnterMods mods &&
          cands.all (fun o => o.zone == .hand chooser && g.isCreature o) then
        let cardIds := (cands.filter isDiscardableCard).map (·.id)
        if cardIds.isEmpty then (g, #[])
        else
          (g.offerCardChoice chooser cardIds hi .creaturesToBattlefield
            s!"{(g.player chooser).name} may put creature cards from their hand onto the battlefield"
            (cause := some cause), #[])
      else if dest == .library .owner .bottom && verb == .put &&
          !cands.isEmpty && !isFiltered && lo == hi && lo > 0 && !mods.shuffleAfter &&
          cands.all (fun o => o.zone == .hand chooser) then
        let cnt := min hi (g.discardableHandIds chooser).size
        if cnt == 0 then (g, #[])
        else
          ((g.change (.pending (.putOnBottom chooser cnt))).logMsg
            s!"{(g.player chooser).name} puts a card from their hand on the bottom of their library", #[])
      else
        let cands := cands.filter fun o =>
          match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
        let linkedExileSrcIds : Array ObjectId :=
          match objs with
          | .linkedExile srcExpr => (resolveLiveObjects g env srcExpr).map (·.id)
          | _ => #[]
        if cands.isEmpty || hi == 0 then (g, #[])
        else if cands.size ≤ lo then
          let pickIds := cands.map (·.id)
          let (g1, (cs, paused)) := g.withBatchReturn (some cause) fun g =>
            let (g, cs) := execMoveLoopStep g env ctx pickIds dest verb { mods with choice? := none } cause
            (g, (cs, g.sbaPaused))
          let (g1, cs) :=
            if linkedExileSrcIds.isEmpty then (g1, cs)
            else if paused || !cs.isEmpty then (g1, #[.unlinkExileAfterMove linkedExileSrcIds pickIds] ++ cs)
            else (unlinkExileIds g1 linkedExileSrcIds pickIds, cs)
          match dest, mods.grantPlayPerm? with
          | .exile, some gp =>
            if gp.castNow && !gp.copyAndCast then
              if paused || !cs.isEmpty then
                (g1, #[.afterExileCastNow pickIds gp cause] ++ cs)
              else
                let exiledCards := pickIds.filterMap fun oid =>
                  g1.followMovedToZone? oid (· == .exile)
                (offerResolutionCastOrPlay g1 env ctx exiledCards gp cause, #[])
            else (g1, cs)
          | _, _ => (g1, cs)
        else
          let hiEff := min hi cands.size
          let canDecline := lo == 0
          let prompt :=
            if canDecline then s!"choose up to {hiEff} object(s), or decline"
            else if lo == hiEff then s!"choose {lo} object(s)"
            else s!"choose {lo} to {hiEff} object(s)"
          let defPick : ObjectChoiceDefault :=
            if lo > 0 then .first lo
            else if verb == .destroy || verb == .discard || verb == .sacrifice then .decline
            else .first hiEff
          (g.beginResolutionChoice chooser
            (.chooseObjects {
              candidates := cands.map (·.id)
              prompt
              policy := .range lo hiEff canDecline
              defaultPick := defPick
              action := .resumeInterp
              liveZone? := uniformLiveZone chooser cands
              autoResolveOnSingle := lo > 0 && lo == hiEff
            })
            s!"{(g.player chooser).name} chooses object(s)",
           #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } linkedExileSrcIds cause)])
    | none =>
      let targets :=
        let live :=
          let raw := resolveLiveObjects g env objs
          -- CR 400.7: exiling `.this` from a permanent ability only finds the battlefield permanent;
          -- a resolving spell exiling itself (e.g. Chronomantic Escape) moves itself from `.stack`.
          if objs == .this && dest == .exile && verb == .exile && g.resolvingSpell.isNone then
            raw.filter (·.isOnBattlefield)
          else if dest == .battlefield .controller && mods.tapped &&
              (match objs with | .filter (.stepObjects _) (.hasType .land) => true | _ => false) then
            raw.filter (fun o => match o.zone with | .graveyard _ => true | _ => false)
          else raw
        if !live.isEmpty then live
        else
          -- CR 400.7c / 400.7e: Zone-change triggers moving `.triggerSubject` or `.this`
          -- track the card into the public zone (graveyard/exile) it moved to.
          match objs with
          | .triggerSubject =>
            let rawIds :=
              if !ctx.triggerSubjectIds.isEmpty then ctx.triggerSubjectIds
              else match ctx.triggerSubjectId with
                | some id => #[id]
                | none =>
                  if dest == .hand .owner then
                    match g.loggedLastDiedAttacker with | some id => #[id] | none => #[]
                  else #[]
            rawIds.filterMap fun id =>
              g.followMovedToZone? id (fun
                | .graveyard _ | .exile => true
                | _ => false)
          | .filter .triggerSubject pred =>
            let rawIds :=
              if !ctx.triggerSubjectIds.isEmpty then ctx.triggerSubjectIds
              else match ctx.triggerSubjectId with
                | some id => #[id]
                | none =>
                  match ctx.targets[0]? with
                  | some (Target.card id) | some (Target.permanent id) => #[id]
                  | _ => #[]
            (rawIds.filterMap fun id =>
              match g.findObject? id with
              | some o =>
                match o.zone with
                | .graveyard _ | .exile => some o
                | _ => g.followMovedToZone? id (fun | .graveyard _ | .exile => true | _ => false)
              | none =>
                g.followMovedToZone? id (fun | .graveyard _ | .exile => true | _ => false)).filter
              fun o => EvalExpr.evalObjectPred g env (.live o) pred
          | .inZones .anyGraveyard (.sameAs .this) =>
            match ctx.sourceId.bind (fun id =>
              match g.findObject? id with
              | some o =>
                if o.isOnBattlefield then none
                else match o.zone with
                  | .graveyard _ => some o
                  | _ => g.followMovedToZone? id (fun | .graveyard _ => true | _ => false)
              | none =>
                g.followMovedToZone? id (fun | .graveyard _ => true | _ => false)) with
            | some o => #[o]
            | none => #[]
          | .this =>
            if dest == .exile && verb == .exile then #[]
            else
              match ctx.sourceId.bind (fun id =>
                g.followMovedToZone? id (fun | .graveyard _ | .exile => true | _ => false)) with
              | some o => #[o]
              | none => #[]
          | _ => #[]
      if targets.isEmpty then
        let g :=
          match objs, dest with
          | .this, .battlefield .owner
          | .inZones .anyGraveyard (.sameAs .this), .battlefield .owner =>
            if mods.enterLoseAllAbilities then g.logMsg "Hellcat is no longer in the graveyard"
            else g.logMsg "The ability's source is no longer in the graveyard"
          | .this, _ => g.logMsg "The source is no longer in play"
          | .triggerSubject, .hand .owner =>
            g.logMsg "The attacking creature is no longer in the graveyard"
          | .topOfLibrary whoExpr _, .exile =>
            if mods.grantPlayPerm?.isSome then
              (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
                g.logMsg s!"{(g.player p).name} has no cards in their library to exile") g
            else g
          | .target slotIdx, _ =>
            if ctx.targets[slotIdx]?.isSome then
              g.logMsg "The target is an illegal target"
            else g
          | .inZones (.handOf whoExpr) _, .graveyard =>
            if verb == .discard then
              (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
                g.logMsg s!"{(g.player p).name} discards 0 card(s)") g
            else g
          | _, _ => g
        (g, #[])
      else if objs == .triggerSubject && dest == .hand .owner &&
          targets.size == 1 && targets[0]!.printed.isToken then
        (g.logMsg s!"{g.name targets[0]!} ceases to exist", #[])
      else if objs == .linkedExile .this && dest == .battlefield .owner && verb == .put then
        (g.withBatch (some cause) fun g =>
          g.returnLinkedExileLoop (targets.map (·.id)) (cause := some cause), #[])
      else if verb == .destroy && dest == .graveyard && targets.size > 1 then
        let preBf := g.battlefield
        let ids := targets.filterMap fun o => if o.isOnBattlefield then some o.id else none
        (g.withBatch (some cause) fun g =>
          g.destroyPermanentsLoop ids (preBattlefield := some preBf) (cause := some cause), #[])
      else if dest == .exile && mods.exileUntilSourceLeaves && targets.size > 1 then
        g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx (targets.map (·.id)) .exile .exile mods cause
      else if dest == .exile && mods.grantPlayPerm?.any (·.copyAndCast) then
        match mods.grantPlayPerm? with
        | some gp =>
          let origIds := targets.map (·.id)
          let (g, exiledIds) := g.withBatchReturn (some cause) fun g =>
            execCopyAndCastExileOnly g ctx origIds #[] gp cause
          if g.sbaPaused then
            (g.chainTask (.interp {
              ctx, queue := #[], stack := #[.afterCopyAndCastCopies origIds gp cause] }), #[])
          else (finishCopyAndCastCopies g env ctx exiledIds gp cause, #[])
        | none => (g, #[])
      else if dest == .exile && mods.grantPlayPerm?.any (fun gp => gp.castNow && !gp.copyAndCast) then
        match mods.grantPlayPerm? with
        | some gp =>
          let origIds := targets.map (·.id)
          let (g, (cs, paused)) := g.withBatchReturn (some cause) fun g =>
            let (g, cs) := execMoveLoopStep g env ctx origIds .exile .exile mods cause
            (g, (cs, g.sbaPaused))
          if paused || !cs.isEmpty then
            (g, #[.afterExileCastNow origIds gp cause] ++ cs)
          else
            let exiledCards := origIds.filterMap fun oid =>
              g.followMovedToZone? oid (· == .exile)
            (offerResolutionCastOrPlay g env ctx exiledCards gp cause, #[])
        | none => (g, #[])
      else if dest == .exile && !mods.exileUntilSourceLeaves &&
          (match mods.delayedReturn? with
           | some (.immediately _ under) =>
             !moveModsHasExtraEnterMods mods &&
               targets.all (fun o => resolveDestPlayer g env o under == o.owner)
           | _ => false) then
        let tapped := match mods.delayedReturn? with | some (.immediately t _) => t | _ => false
        (g.flickerPermanents (targets.map (·.id))
          (logText := "is exiled, then returned to the battlefield")
          (tapped := tapped) (cause := some cause), #[])
      else if dest == .exile && !mods.exileUntilSourceLeaves &&
          (match mods.delayedReturn? with
           | some (.immediately ..)
           | some (.returnThenExileAtEndStep ..)
           | some (.returnIfThenExileAtEndStep ..) => true
           | _ => false) then
        let (items, exileAtEndStep, briefLog) : Array ImmediateFlickerItem × Bool × Bool :=
          match mods.delayedReturn? with
          | some (.immediately tapped under) =>
            (targets.map fun o =>
              { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
                tapped, returnable := true },
             false, false)
          | some (.returnThenExileAtEndStep tapped under) =>
            (targets.map fun o =>
              { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
                tapped, returnable := true },
             true, false)
          | some (.returnIfThenExileAtEndStep pred tapped under) =>
            (targets.map fun o =>
              { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
                tapped, returnable := EvalExpr.evalObjectPred g env (.live o) pred },
             true, true)
          | _ => (#[], false, false)
        let g := g.withBatch (some cause) fun g =>
          execImmediateFlickerExileLoop g ctx items items mods exileAtEndStep briefLog cause
        if g.sbaPaused then
          (g, #[.afterImmediateFlickerStartReturn items mods exileAtEndStep briefLog cause])
        else
          startImmediateFlickerReturnBatch g ctx items mods exileAtEndStep briefLog cause
      else if targets.size == 1 then
        let o := targets[0]!
        match dest with
        | .library _ _ true =>
          let (g, cont?) := moveOneObject g env ctx o dest verb mods cause
          (g, cont?.toArray)
        | _ =>
          let (g, cont?) := g.withBatchReturn (some cause) fun g =>
            match g.findObject? o.id with
            | some cur => moveOneObject g env ctx cur dest verb mods cause
            | none => (g, none)
          (g, cont?.toArray)
      else
        match dest with
        | .library whose .bottomRandom false =>
          let ids := targets.map (·.id)
          let dstP := resolveDestPlayer g env targets[0]! whose
          (g.requestOrderInto ids (.library dstP)
            s!"{(g.player dstP).name} puts those cards on the bottom of their library in a random order"
            (cause := some cause), #[])
        | _ =>
          g.withBatchReturn (some cause) fun g =>
            execMoveLoopStep g env ctx (targets.map (·.id)) dest verb mods cause

end Game
end Mtg.Engine
