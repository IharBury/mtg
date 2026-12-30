import Mtg.Engine.Game.Interpreter.MoveZoneHelpers

/-!
# Instruction interpreter: `.moveZone` execution (`execMoveZone`)

Re-exports `Interpreter.MoveZoneHelpers` alongside `flattenPredAtoms`,
`standardRevealedHandPred?`, `isTrivialHandCardPred`, and `execMoveZone`.
-/

namespace Mtg.Engine
namespace Game

private def flattenPredAtoms (pred : ObjectPred) : Array ObjectPred :=
  match pred with
  | .all ps => ps.attach.foldl (fun acc ⟨p, _⟩ => acc ++ flattenPredAtoms p) #[]
  | p => #[p]
termination_by sizeOf pred

/-- Recognizes standard nonland (`some false`) and nonland-permanent (`some true`)
revealed-hand predicates (ignoring redundant `.isKind .card` atoms). Any narrower
or broader predicate returns `none` so generalized candidate filtering is used. -/
private def standardRevealedHandPred? (pred : ObjectPred) : Option Bool :=
  let atoms := (flattenPredAtoms pred).filter (· != .isKind .card)
  let nonland := ObjectPred.not (.hasType .land)
  let permCard := ObjectPred.isKind .permanentCard
  if atoms.size == 1 && atoms[0]? == some nonland then
    some false
  else if atoms.size == 2 && atoms.contains nonland && atoms.contains permCard then
    some true
  else
    none

private def isTrivialHandCardPred (pred : ObjectPred) : Bool :=
  (flattenPredAtoms pred).all fun
    | .anyObject | .isKind .card => true
    | _ => false

@[noinline] private def execMoveZoneRevealChoice (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (ch : MoveChoiceSpec) (chooser : PlayerId) (cands : Array GameObject)
    (lo hi : Nat) (cause : EventCause) : Game × Array InterpCont :=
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
      if h1 : choices.size = 1 then
        let g := g.revealHand victim
        (g.discardFromHand victim (choices[0]'(by omega)) (chooser := some chooser), #[])
      else
        (g.beginRevealDiscard chooser victim permanentOnly, #[])
    else
      let g := g.revealHand victim
      let handCands := cands.filter fun o => o.zone == .hand victim && isDiscardableCard o
      if handCands.isEmpty || hi == 0 then
        (g.logMsg s!"{g.playerName victim} has no matching card to discard", #[])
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
          if canDecline then s!"choose up to {hiEff} revealed card(s) from {g.playerName victim}'s hand to discard, or decline"
          else if lo == hiEff then s!"choose {lo} revealed card(s) from {g.playerName victim}'s hand to discard"
          else s!"choose {lo} to {hiEff} revealed card(s) from {g.playerName victim}'s hand to discard"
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
          s!"{g.playerName chooser} chooses from {g.playerName victim}'s revealed hand",
         #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } #[] cause discChooser?)])
  | .exile, some (victim, pred) =>
    let stdNonland :=
      ch.filter?.isNone && ch.extremeMetric?.isNone && lo == 1 && hi == 1 &&
      standardRevealedHandPred? pred == some false &&
      !mods.exileUntilSourceLeaves && mods.delayedReturn?.isNone &&
      !mods.enterFaceDown && mods.enterCounters.isEmpty &&
      !mods.linkToSource && mods.grantPlayPerm?.isNone && !mods.becomesPlotted
    if stdNonland then
      let g := g.revealHand victim
      let choices := g.revealedHandChoices victim false
      if choices.isEmpty then
        (g.logMsg s!"{g.playerName victim} has no nonland card",
         #[.onObjectsChoice (.exileRevealedHand chooser victim ctx.sourceId cause) (some #[])])
      else
        (g.beginResolutionChoice chooser
          (.chooseObjects {
            candidates := choices
            prompt := s!"choose a nonland card from {g.playerName victim}'s hand to exile"
            policy := .range 1 1 false
            defaultPick := .first 1
            action := .resumeInterp
            subjectPlayer? := some victim
          })
          s!"{g.playerName chooser} chooses a nonland card to exile",
         #[.onObjectsChoice (.exileRevealedHand chooser victim ctx.sourceId cause)])
    else
      let g := g.revealHand victim
      let handCands := cands.filter fun o => o.zone == .hand victim && isDiscardableCard o
      if handCands.isEmpty || hi == 0 then
        (g.logMsg s!"{g.playerName victim} has no matching card to exile", #[])
      else if handCands.size ≤ lo then
        g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx (handCands.map (·.id)) dest verb { mods with choice? := none } cause
      else
        let hiEff := min hi handCands.size
        let canDecline := lo == 0
        let prompt :=
          if canDecline then s!"choose up to {hiEff} revealed card(s) from {g.playerName victim}'s hand to exile, or decline"
          else if lo == hiEff then s!"choose {lo} revealed card(s) from {g.playerName victim}'s hand to exile"
          else s!"choose {lo} to {hiEff} revealed card(s) from {g.playerName victim}'s hand to exile"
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
          s!"{g.playerName chooser} chooses from {g.playerName victim}'s revealed hand",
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
          s!"{g.playerName own} reveals {revNames}"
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
        s!"{g.playerName chooser} chooses from the revealed cards",
       #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } #[] cause)])

@[noinline] private def execMoveZoneDiscardChoice (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (ch : MoveChoiceSpec) (chooser : PlayerId) (cands : Array GameObject)
    (lo hi : Nat) (isFiltered : Bool) (cause : EventCause) : Game × Array InterpCont :=
  let cands := cands.filter isDiscardableCard
  let choosers : Array PlayerId :=
    match ch.chooser with
    | .controller | .owner =>
      if g.stillInGame ctx.controller then #[ctx.controller] else #[]
    | .player pe => (EvalExpr.evalPlayer g env pe).filter g.stillInGame
  if ch.atRandom then
    if cands.isEmpty || hi == 0 then
      (g.logMsg s!"{g.playerName chooser} has no card to discard", #[])
    else if h1 : cands.size = 1 then
      (g.discardFromHandRandomly chooser (cands[0]'(by omega)).id, #[])
    else
      let remCont : Array InterpCont :=
        if hi > 1 then
          #[.seqRest #[.moveZone objs .graveyard .discard
              { mods with choice? := some { ch with count := .exact (.const (hi - 1)) } }]]
        else #[]
      (g.changes #[
        .pending (.resolveRandom (.chooseObject (cands.map (·.id)))),
        .afterRandom (.continueInterpreter chooser)],
       remCont.push (.afterRandomObject (.discard chooser)))
  else if hi == 0 then
    (g, #[])
  else if let some (.hasType ty) := ch.unlessMatching? then
    let g := g.changes #[.thirstDiscardsLeft lo, .thirstDiscardType ty]
    (g.beginDiscardCards choosers, #[])
  else if choosers.size > 1 then
    let ordered := g.apnapOrder.filter fun p => g.stillInGame p && choosers.contains p
    if ordered.isEmpty then (g, #[])
    else
      (g, #[.collectPlayersChoice
        (.discardCards lo hi none (if isFiltered then some objs else none) ch.filter? ch.extremeMetric?)
        none ordered #[]])
  else if !isFiltered && lo == hi then
    (g.beginDiscardCards choosers lo, #[])
  else if cands.isEmpty then
    (g.logMsg s!"{g.playerName chooser} has no card to discard", #[])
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
      s!"{g.playerName chooser} chooses card(s) to discard",
     #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } #[] cause discChooser?)])

@[noinline] private def execMoveZoneSacrificeChoice (g : Game)
    (objs : ObjectExpr) (ch : MoveChoiceSpec) (chooser : PlayerId) (cands : Array GameObject)
    (lo hi : Nat) (cause : EventCause) : Game × Array InterpCont :=
  if !ch.onePerType.isEmpty && ch.invertSelection then
    if cands.isEmpty then (g, #[])
    else
      let victim := (cands[0]?.bind g.controllerOf).getD chooser
      stepOnePerTypeKeep g chooser victim (cands.map (·.id)) ch.onePerType #[] cause
  else
  let causeCtrl? : Option PlayerId :=
    match cause.unreplaced with
    | .oneShotEffect _ _ ctrl? => ctrl?
    | _ => none
  let cands := cands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
  let isCreatureSac :=
    match objs with
    | .inZones .battlefield (.all ps) => ps.contains (.hasType .creature)
    | .inZones .battlefield (.hasType .creature) => true
    | _ => false
  if cands.isEmpty || hi == 0 then
    if isCreatureSac then
      (g.logMsg s!"{g.playerName chooser} has no creature to sacrifice", #[])
    else
      (g.logMsg s!"{g.playerName chooser} has no permanent to sacrifice", #[])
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
      s!"{g.playerName chooser} has creatures tied for least power and chooses one to sacrifice", #[])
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
      s!"{g.playerName chooser} chooses permanent(s) to sacrifice",
     #[.onObjectsChoice (.sacrificeObjects chooser cause)])

@[noinline] private def execMoveZoneGeneralChoice (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (ch : MoveChoiceSpec) (chooser : PlayerId) (cands : Array GameObject)
    (lo hi : Nat) (isFiltered : Bool) (cause : EventCause) : Game × Array InterpCont :=
  if !ch.onePerType.isEmpty && !ch.invertSelection then
    let cands := cands.filter fun o =>
      match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
    if cands.isEmpty then (g, #[])
    else
      stepOnePerTypeMove g env ctx chooser (cands.map (·.id)) ch.onePerType #[] dest verb
        { mods with choice? := none } cause
  else if !ch.onePerManaValue.isEmpty && !ch.invertSelection then
    let cands := cands.filter fun o =>
      match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
    if cands.isEmpty then (g, #[])
    else
      stepOnePerManaValueMove g env ctx chooser (cands.map (·.id)) ch.onePerManaValue #[] ch.filter? dest verb
        { mods with choice? := none } cause
  else if ch.onePerPlayer && ch.invertSelection && (verb == .destroy || verb == .sacrifice) then
    let allPool := (resolveLiveObjects g env objs).filter (·.isOnBattlefield)
    stepOnePerPlayerKeepDestroyRest g env ctx chooser g.apnapOrder (allPool.map (·.id)) #[] ch.filter? cause
      (isSacrifice := verb == .sacrifice)
  else if ch.onePerPlayer && !ch.invertSelection then
    let cands := cands.filter fun o =>
      match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
    if cands.isEmpty then (g, #[])
    else
      stepOnePerPlayerChooseAndMove g env ctx chooser g.apnapOrder (cands.map (·.id)) #[] dest verb
        { mods with choice? := none } cause
  else if ch.invertSelection && verb == .destroy then
    let ids := cands.map (·.id)
    (g.offerCardChoice chooser ids hi .keepDestroyRest
      s!"{g.playerName chooser} chooses up to {hi} creatures to keep" (cause := some cause), #[])
  else if dest == .battlefield .controller && !cands.isEmpty &&
      chooser == ctx.controller && lo == 0 && !mods.tapped && !moveModsHasExtraEnterMods mods &&
      cands.all (fun o => o.zone == .hand chooser && g.isCreature o) then
    let cardIds := (cands.filter isDiscardableCard).map (·.id)
    if cardIds.isEmpty then (g, #[])
    else
      (g.offerCardChoice chooser cardIds hi .creaturesToBattlefield
        s!"{g.playerName chooser} may put creature cards from their hand onto the battlefield"
        (cause := some cause), #[])
  else if dest == .library .owner .bottom && verb == .put &&
      !cands.isEmpty && !isFiltered && lo == hi && lo > 0 && !mods.shuffleAfter &&
      cands.all (fun o => o.zone == .hand chooser) then
    let cnt := min hi (g.discardableHandIds chooser).size
    if cnt == 0 then (g, #[])
    else
      ((g.change (.pending (.putOnBottom chooser cnt))).logMsg
        s!"{g.playerName chooser} puts a card from their hand on the bottom of their library", #[])
  else
    let cands := cands.filter fun o =>
      match o.zone with | .hand _ | .graveyard _ => isDiscardableCard o | _ => true
    let linkedExileSrcIds : Array ObjectId :=
      match objs with
      | .linkedExile srcExpr => (resolveLiveObjects g env srcExpr).map (·.id)
      | _ => #[]
    if cands.isEmpty || hi == 0 then (g, #[])
    else if cands.size ≤ lo then
      if ch.invertSelection then (g, #[])
      else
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
              let exiledCards := pickIds.foldl (fun acc oid =>
                acc ++ g1.followMovedAllToZone oid (· == .exile)) #[]
              (offerResolutionCastOrPlay g1 env ctx exiledCards gp cause, #[])
          else (g1, cs)
        | _, _ => (g1, cs)
    else
      let hiEff := min hi cands.size
      let canDecline := lo == 0
      let distinctNames := ch.groupConstraint? == some .distinctNames
      let distinctManaValues := ch.groupConstraint? == some .distinctManaValues
      let minCardTypes? : Option Nat := match ch.groupConstraint? with
        | some (.minCardTypes n) => some n
        | _ => none
      let keepSuffix := if ch.invertSelection then " to keep" else ""
      let prompt :=
        let dnStr :=
          if distinctNames then " with different names"
          else if distinctManaValues then " with different mana values"
          else match minCardTypes? with
            | some n => s!" with {n} or more card types among them"
            | none => ""
        if canDecline then s!"choose up to {hiEff} object(s){dnStr}{keepSuffix}, or decline"
        else if lo == hiEff then s!"choose {lo} object(s){dnStr}{keepSuffix}"
        else s!"choose {lo} to {hiEff} object(s){dnStr}{keepSuffix}"
      let defPick : ObjectChoiceDefault :=
        if distinctNames then .distinctNames hiEff
        else if distinctManaValues then .distinctManaValues
        else match minCardTypes? with
        | some n => .minCardTypes n
        | none =>
          if lo > 0 then .first lo
          else if verb == .destroy || verb == .discard || verb == .sacrifice then .decline
          else .first hiEff
      let candIds := cands.map (·.id)
      let invertPool? := if ch.invertSelection then some candIds else none
      (g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := candIds
          prompt
          policy := .range lo hiEff canDecline distinctNames
          defaultPick := defPick
          action := .resumeInterp
          liveZone? := uniformLiveZone chooser cands
          autoResolveOnSingle := lo > 0 && lo == hiEff && minCardTypes?.isNone
          distinctManaValues
          minCardTypes?
        })
        s!"{g.playerName chooser} chooses object(s)",
       #[.onObjectsChoice (.moveObjects dest verb { mods with choice? := none } linkedExileSrcIds cause none invertPool?)])

@[noinline] private def resolveMoveZoneDirectTargets (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods) :
    Array GameObject :=
  let live :=
    let raw := resolveLiveObjects g env objs
    -- CR 400.7: exiling `.this` from a non-spell ability only finds the object if it is
    -- still in an active zone of the triggering ability (battlefield for permanents,
    -- graveyard for graveyard-active abilities like Bridge from Below); a resolving spell
    -- exiling itself (e.g. Chronomantic Escape) moves itself from `.stack`.
    if (match objs with | .this => true | _ => false) &&
        dest == .exile && verb == .exile && g.resolvingSpell.isNone then
      match g.resolvingAbilityObject?.bind (·.triggeredAbility) with
      | some ta => raw.filter (fun o => ta.activeZones.contains o.zone.kind)
      | none => raw.filter (·.isOnBattlefield)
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
      rawIds.foldl (fun acc id =>
        acc ++ g.followMovedAllToZone id (fun
          | .graveyard _ | .exile => true
          | _ => false)) #[]
    | .filter .triggerSubject pred =>
      let rawIds :=
        if !ctx.triggerSubjectIds.isEmpty then ctx.triggerSubjectIds
        else match ctx.triggerSubjectId with
          | some id => #[id]
          | none =>
            match ctx.targets[0]? with
            | some (Target.card id) | some (Target.permanent id) => #[id]
            | _ => #[]
      (rawIds.foldl (fun acc id =>
        match g.findObject? id with
        | some o =>
          match o.zone with
          | .graveyard _ | .exile => acc.push o
          | _ => acc ++ g.followMovedAllToZone id (fun | .graveyard _ | .exile => true | _ => false)
        | none =>
          acc ++ g.followMovedAllToZone id (fun | .graveyard _ | .exile => true | _ => false)) #[]).filter
        fun o => EvalExpr.evalObjectPred g env (.live o) pred
    | .inZones .anyGraveyard (.sameAs .this) =>
      match ctx.sourceId with
      | none => #[]
      | some id =>
        match g.findObject? id with
        | some o =>
          if o.isOnBattlefield then #[]
          else match o.zone with
            | .graveyard _ => #[o]
            | _ => g.followMovedAllToZone id (fun | .graveyard _ => true | _ => false)
        | none =>
          g.followMovedAllToZone id (fun | .graveyard _ => true | _ => false)
    | .this =>
      let fromHand := ctx.sourceSnapshot.any (fun s => match s.zone with | .hand _ => true | _ => false)
      let selfDied :=
        ctx.sourceId.isSome && ctx.triggerSubjectId == ctx.sourceId &&
          ctx.triggerSubjectSnapshot.any (·.zone == .battlefield)
      let selfResolvedToGraveyard :=
        ctx.sourceId.isSome && ctx.triggerSubjectId == ctx.sourceId &&
          ctx.triggerSubjectSnapshot.any (·.zone == .stack)
      if (dest == .exile && verb == .exile && !(selfDied || selfResolvedToGraveyard)) || fromHand then #[]
      else
        match ctx.sourceId with
        | some id =>
          let directMoved :=
            if (selfDied || selfResolvedToGraveyard || mods.hauntTarget?.isSome) && dest == .exile && verb == .exile then
              g.followMovedAllToZone id (fun | .graveyard _ => true | _ => false)
            else
              g.followMovedAllToZone id (fun | .graveyard _ | .exile => true | _ => false)
          if !directMoved.isEmpty then directMoved
          else if !ctx.costPaidObjects.isEmpty then
            -- CR 400.7h (Lamplight Phoenix): dies trigger (bf → gy) whose optional cost exiled the card (gy → exile).
            match g.events.reverse.findSome? (fun e =>
                match e.change with
                | .rules (.zone (.moved before after _ toZone _ _ _ _)) =>
                  if before.id == some id then
                    match toZone with
                    | .graveyard _ => after.id.filter (· != id)
                    | _ => none
                  else none
                | _ => none) with
            | some gyId =>
              (g.followMovedAllToZone gyId (· == .exile)).filter (fun o => ctx.costPaidObjects.contains o.id)
            | none => #[]
          else #[]
        | none => #[]
    | _ => #[]

/-- Whether executing a direct `.moveZone objs dest verb mods` currently resolves to at least
one live object under the exact same CR 400.7 target resolution as `execMoveZoneDirect`. -/
def hasDirectMoveZoneTargets (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods) : Bool :=
  !(resolveMoveZoneDirectTargets g env ctx objs dest verb mods).isEmpty

@[noinline] private def execMoveZoneDirect (g : Game) (env : EvalEnv) (ctx : InterpCtx)
    (objs : ObjectExpr) (dest : DestZoneSpec) (verb : ZoneVerb) (mods : MoveMods)
    (cause : EventCause) : Game × Array InterpCont :=
  let targets0 := resolveMoveZoneDirectTargets g env ctx objs dest verb mods
  -- CR 701.17a / ONC ruling 15446 (Grafted Exoskeleton): a player can only sacrifice a
  -- permanent they control. Imperative `"sacrifice it"` / `"sacrifice that permanent"` on
  -- `.this` / `.triggerSubject` does nothing if the ability's controller no longer controls it.
  let targets :=
    if verb == .sacrifice && dest == .graveyard &&
        (match objs with | .this | .triggerSubject => true | _ => false) then
      targets0.filter (fun o => g.controlledBy o ctx.controller)
    else targets0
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
            g.logMsg s!"{g.playerName p} has no cards in their library to exile") g
        else g
      | .target slotIdx, _ =>
        if ctx.targets[slotIdx]?.isSome then
          g.logMsg "The target is an illegal target"
        else g
      | .inZones (.handOf whoExpr) _, .graveyard =>
        if verb == .discard then
          (EvalExpr.evalPlayer g env whoExpr).foldl (fun g p =>
            g.logMsg s!"{g.playerName p} discards 0 card(s)") g
        else g
      | .filter .this (.inZone .graveyard), .library _ _ _ _ =>
        -- CR 701.24 / Yidaro, Wandering Monster ruling: even if Yidaro left the graveyard
        -- before the cycling trigger resolves, you still shuffle your library.
        if verb == .shuffleIntoLibrary && g.stillInGame ctx.controller then
          g.shuffleThen ctx.controller .none
        else g
      | _, _ => g
    (g, #[])
  else if h1tok : (match objs with | .triggerSubject => true | _ => false) && dest == .hand .owner &&
      targets.size == 1 && (targets[0]?.any (·.printed.isToken)) then
    match targets[0]? with
    | some t0 => (g.logMsg s!"{g.name t0} ceases to exist", #[])
    | none => (g, #[])
  else if (match objs with | .linkedExile .this => true | _ => false) &&
      dest == .battlefield .owner && verb == .put then
    (g.withBatch (some cause) fun g =>
      g.returnLinkedExileLoop (targets.map (·.id)) (cause := some cause), #[])
  else if verb == .destroy && dest == .graveyard && targets.size > 1 then
    let preBf := g.battlefield
    let ids := targets.filterMap fun o => if o.isOnBattlefield then some o.id else none
    (g.withBatch (some cause) fun g =>
      g.destroyPermanentsLoop ids (preBattlefield := some preBf) (cause := some cause)
        (cantBeRegenerated := mods.cantBeRegenerated), #[])
  else if verb == .sacrifice && dest == .graveyard && targets.size > 1 then
    let preBf := g.battlefield
    let pairs := targets.filterMap fun o =>
      if !o.isOnBattlefield then none
      else
        let ctrl := (g.controllerOf o).getD o.owner
        let causeCtrl? : Option PlayerId :=
          match cause.unreplaced with
          | .oneShotEffect _ _ c? => c?
          | _ => none
        if g.cantSacrificeObject ctrl o (causeCtrl? := causeCtrl?) then none else some (ctrl, o.id)
    (g.withBatch (some cause) fun g =>
      g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[])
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
        let exiledCards := origIds.foldl (fun acc oid =>
          acc ++ g.followMovedAllToZone oid (· == .exile)) #[]
        (offerResolutionCastOrPlay g env ctx exiledCards gp cause, #[])
    | none => (g, #[])
  else if dest == .exile && !mods.exileUntilSourceLeaves &&
      (match mods.delayedReturn? with
       | some (.immediately _ under attacking) =>
         !attacking && !moveModsHasExtraEnterMods mods &&
           targets.all (fun o => resolveDestPlayer g env o under == o.owner)
       | _ => false) then
    let tapped := match mods.delayedReturn? with | some (.immediately t _ _) => t | _ => false
    (g.flickerPermanents (targets.map (·.id))
      (logText := "is exiled, then returned to the battlefield")
      (tapped := tapped) (cause := some cause), #[])
  else if dest == .exile && !mods.exileUntilSourceLeaves &&
      (match mods.delayedReturn? with
       | some (.immediately ..)
       | some (.returnThenExileAtEndStep ..)
       | some (.returnIfThenExileAtEndStep ..) => true
       | _ => false) then
    let (items, exileAtEndStep, briefLog, effMods) : Array ImmediateFlickerItem × Bool × Bool × MoveMods :=
      match mods.delayedReturn? with
      | some (.immediately tapped under attacking) =>
        (targets.map fun o =>
          { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
            tapped, returnable := true, enterTransformed := mods.enterTransformed },
         false, false, if attacking then { mods with attacking := true } else mods)
      | some (.returnThenExileAtEndStep tapped under) =>
        (targets.map fun o =>
          { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
            tapped, returnable := true, enterTransformed := mods.enterTransformed },
         true, false, mods)
      | some (.returnIfThenExileAtEndStep pred tapped under) =>
        (targets.map fun o =>
          { origId := o.id, dstP := resolveDestPlayer g env o under, cardName := g.name o,
            tapped, returnable := EvalExpr.evalObjectPred g env (.live o) pred,
            enterTransformed := mods.enterTransformed },
         true, true, mods)
      | _ => (#[], false, false, mods)
    let g := g.withBatch (some cause) fun g =>
      execImmediateFlickerExileLoop g ctx items items effMods exileAtEndStep briefLog cause
    if g.sbaPaused then
      (g, #[.afterImmediateFlickerStartReturn items effMods exileAtEndStep briefLog cause])
    else
      startImmediateFlickerReturnBatch g ctx items effMods exileAtEndStep briefLog cause
  else if h1 : targets.size = 1 then
    let o := targets[0]'(by omega)
    match dest with
    | .library _ _ true _ | .library _ _ _ true =>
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
    | .library _whose .bottomRandom false false =>
      -- CR 400.3: each object goes to its owner's library in a random order per owner (CR 101.4 APNAP).
      let ownerOrder : Array PlayerId :=
        targets.foldl (fun acc o => if acc.contains o.owner then acc else acc.push o.owner)
          (g.apnapPlayers.filter fun p => targets.any (·.owner == p))
      let groups : Array (PlayerId × Array ObjectId) :=
        ownerOrder.filterMap fun owner =>
          let oids := (targets.filter (·.owner == owner)).map (·.id)
          if oids.isEmpty then none else some (owner, oids)
      let g' := Id.run do
        let mut g := g
        for h : idx in [0:groups.size] do
          let (owner, oids) := groups[idx]'h.upper
          let msg :=
            if oids.size == 1 then
              let nm := (oids[0]?.bind g.findObject?).map g.name |>.getD "a card"
              s!"{g.playerName owner} puts {nm} on the bottom of their library in a random order"
            else
              s!"{g.playerName owner} puts those cards on the bottom of their library in a random order"
          if g.pending != .none then
            g := g.chainWork (.requestOrderInto oids (.library owner) msg (cause := some cause))
          else
            g := g.requestOrderInto oids (.library owner) msg (cause := some cause)
        return g
      (g', #[])
    | .library whose pos false false =>
      if mods.shuffleAfter || verb == .shuffleIntoLibrary || pos == .shuffledIn then
        -- CR 701.20 / 400.3 / 101.4: move all objects to their owners' libraries together in
        -- one batch, then shuffle each affected living owner's library once in APNAP order.
        let owners : Array PlayerId :=
          targets.foldl (fun acc o => if acc.contains o.owner then acc else acc.push o.owner)
            (g.apnapPlayers.filter fun p => targets.any (·.owner == p))
        let effDest : DestZoneSpec := .library whose .shuffledIn false false
        let effMods : MoveMods := { mods with shuffleAfter := false }
        let (g, (cs, paused)) := g.withBatchReturn (some cause) fun g =>
          let (g, cs) := execMoveLoopStep g env ctx (targets.map (·.id)) effDest verb effMods cause
            (suppressShuffle := true)
          (g, (cs, g.sbaPaused))
        let shufCont : Array InterpCont :=
          if owners.isEmpty then #[] else #[.afterMultiPlayerBatch (.shufflePlayers owners)]
        if paused || !cs.isEmpty then
          (g, shufCont ++ cs)
        else
          (g, shufCont)
      else
        g.withBatchReturn (some cause) fun g =>
          execMoveLoopStep g env ctx (targets.map (·.id)) dest verb mods cause
    | _ =>
      g.withBatchReturn (some cause) fun g =>
        execMoveLoopStep g env ctx (targets.map (·.id)) dest verb mods cause

def execMoveZone (g : Game) (ctx : InterpCtx) (objs : ObjectExpr) (dest : DestZoneSpec)
    (verb : ZoneVerb) (mods : MoveMods) : Game × Array InterpCont :=
  let env := interpEnv g ctx
  let cause := interpCause g ctx
  -- Fast-path: mill top N of library via `Game.mill` (preserves CR 701.17 & replacement pauses)
  match objs, dest, verb with
  | .topOfLibrary whoExpr countExpr, .graveyard, .mill =>
    let pids := EvalExpr.evalPlayer g env whoExpr
    let perPlayer : Array (PlayerId × Nat) :=
      match whoExpr with
      | .target slot =>
        pids.map fun pid =>
          let envP := { env with targetSlots := env.targetSlots.setIfInBounds slot #[.player pid] }
          (pid, (EvalExpr.evalValue g envP countExpr).toNat)
      | _ =>
        let n := (EvalExpr.evalValue g env countExpr).toNat
        pids.map (·, n)
    let allSame : Bool :=
      match perPlayer[0]? with
      | some (_, n0) => perPlayer.all (·.2 == n0)
      | none => true
    let g' :=
      if perPlayer.isEmpty then g
      else if h1 : perPlayer.size = 1 then
        let (p0, n0) := perPlayer[0]'(by omega)
        g.mill p0 n0 (cause := some cause)
      else
        match allSame with
        | true =>
          let n0 := (perPlayer[0]?.map Prod.snd).getD 0
          g.millOpponentsOnly pids n0 (cause := some cause)
        | false =>
          g.withBatch (some cause) fun g =>
            perPlayer.foldl (fun acc (pid, n) => acc.mill pid n (cause := some cause)) g
    (g', #[])
  | _, _, _ =>
    -- Handle interactive `MoveMods.choice?` (sacrifice/discard/put-from-hand/keep-destroy-rest)
    match mods.choice? with
    | some ch =>
      let chooser? : Option PlayerId := resolveLivingMoveChooser g env ctx ch.chooser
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
        execMoveZoneRevealChoice g env ctx objs dest verb mods ch chooser cands lo hi cause
      else if verb == .discard && !ch.invertSelection then
        execMoveZoneDiscardChoice g env ctx objs dest verb mods ch chooser cands lo hi isFiltered cause
      else if verb == .sacrifice && (!ch.invertSelection || !ch.onePerType.isEmpty) then
        execMoveZoneSacrificeChoice g objs ch chooser cands lo hi cause
      else
        execMoveZoneGeneralChoice g env ctx objs dest verb mods ch chooser cands lo hi isFiltered cause
    | none =>
      execMoveZoneDirect g env ctx objs dest verb mods cause

/-- Executing `execMoveZone` for a plain (`mods = {}`) `.topOfLibrary whoExpr countExpr` move
to `.exile` with verb `.exile` returns `(g, #[])` with zero events and zero log messages
whenever `resolveLiveObjects` yields `#[]`. -/
theorem execMoveZone_topOfLibrary_exile_plain_empty (g : Game) (ctx : InterpCtx)
    (whoExpr : PlayerExpr) (countExpr : ValueExpr)
    (hemp : resolveLiveObjects g (interpEnv g ctx) (.topOfLibrary whoExpr countExpr) = #[]) :
    execMoveZone g ctx (.topOfLibrary whoExpr countExpr) .exile .exile {} = (g, #[]) := by
  unfold execMoveZone execMoveZoneDirect resolveMoveZoneDirectTargets
  simp [hemp]

/-- Executing `execMoveZone` for a plain (`mods = {}`) `.topOfLibrary whoExpr countExpr` move
to `.exile` with verb `.exile` when `resolveLiveObjects` yields a singleton `#[o]` runs a single
batched `moveOneObject g (interpEnv g ctx) ctx cur .exile .exile {} (interpCause g ctx)`. -/
theorem execMoveZone_topOfLibrary_exile_plain_singleton (g : Game) (ctx : InterpCtx)
    (whoExpr : PlayerExpr) (countExpr : ValueExpr) (o : GameObject)
    (hsing : resolveLiveObjects g (interpEnv g ctx) (.topOfLibrary whoExpr countExpr) = #[o]) :
    let env := interpEnv g ctx
    let cause := interpCause g ctx
    execMoveZone g ctx (.topOfLibrary whoExpr countExpr) .exile .exile {} =
      let (g', cont?) := g.withBatchReturn (some cause) fun g =>
        match g.findObject? o.id with
        | some cur => moveOneObject g env ctx cur .exile .exile {} cause
        | none => (g, none)
      (g', cont?.toArray) := by
  unfold execMoveZone execMoveZoneDirect resolveMoveZoneDirectTargets
  simp [hsing]

/-- Executing `execMoveZone` for a plain (`mods = {}`) `.target slot` return-to-hand move
(`.hand .owner`, `.returnToHand`) returns `(if ctx.targets[slot]?.isSome then
g.logMsg "The target is an illegal target" else g, #[])` (zero events, zero zone moves, zero
continuations) whenever `resolveLiveObjects` yields `#[]`. -/
theorem execMoveZone_target_returnToHand_plain_empty (g : Game) (ctx : InterpCtx) (slot : Nat)
    (hemp : resolveLiveObjects g (interpEnv g ctx) (.target slot) = #[]) :
    execMoveZone g ctx (.target slot) (.hand .owner) .returnToHand {} =
      (if ctx.targets[slot]?.isSome then g.logMsg "The target is an illegal target" else g, #[]) := by
  unfold execMoveZone execMoveZoneDirect resolveMoveZoneDirectTargets
  simp [hemp]

/-- Executing `execMoveZone` for a plain (`mods = {}`) `.target slot` return-to-hand move
(`.hand .owner`, `.returnToHand`) when `resolveLiveObjects` yields a singleton `#[o]` runs a
single batched `moveOneObject g (interpEnv g ctx) ctx cur (.hand .owner) .returnToHand {} (interpCause g ctx)`. -/
theorem execMoveZone_target_returnToHand_plain_singleton (g : Game) (ctx : InterpCtx)
    (slot : Nat) (o : GameObject)
    (hsing : resolveLiveObjects g (interpEnv g ctx) (.target slot) = #[o]) :
    let env := interpEnv g ctx
    let cause := interpCause g ctx
    execMoveZone g ctx (.target slot) (.hand .owner) .returnToHand {} =
      let (g', cont?) := g.withBatchReturn (some cause) fun g =>
        match g.findObject? o.id with
        | some cur => moveOneObject g env ctx cur (.hand .owner) .returnToHand {} cause
        | none => (g, none)
      (g', cont?.toArray) := by
  unfold execMoveZone execMoveZoneDirect resolveMoveZoneDirectTargets
  simp [hsing]

private theorem execMoveZone_annihilator_dispatch (g : Game) (ctx : InterpCtx) (amtExpr : ValueExpr)
    (chooser : PlayerId)
    (hch : resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = some chooser) :
    let env := interpEnv g ctx
    let cause := interpCause g ctx
    let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      execMoveZoneSacrificeChoice g (.inZones .battlefield (.controlledBy .defendingPlayer))
        { chooser := .player .defendingPlayer, count := .exact amtExpr } chooser rawCands n n cause := by
  unfold execMoveZone
  dsimp only [evalInterpCountRange]
  rw [hch]
  have h1 : (ZoneVerb.sacrifice == ZoneVerb.discard) = false := rfl
  have h2 : (ZoneVerb.sacrifice == ZoneVerb.sacrifice) = true := rfl
  simp only [h1, h2, Bool.not_false, Bool.true_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

/-- CR 702.86a / CR 800.4a: When no living defending player exists, executing Annihilator's
sacrifice-choice instruction is a pure no-op `(g, #[])`. -/
theorem execMoveZone_annihilator_no_chooser (g : Game) (ctx : InterpCtx) (amtExpr : ValueExpr)
    (hnone : resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = none) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      (g, #[]) := by
  unfold execMoveZone
  dsimp only
  rw [hnone]

/-- CR 702.86a / CR 101.2 / CR 107.1b / CR 701.21a: When `Annihilator 0` / `X ≤ 0` resolves, or
when the defending player controls no sacrificeable permanents (after filtering `cantSacrificeObject`),
`execMoveZone` logs `"has no permanent to sacrifice"` with no prompt, no sacrifices, and `#[]`
continuations. -/
theorem execMoveZone_annihilator_empty_or_zero (g : Game) (ctx : InterpCtx) (amtExpr : ValueExpr)
    (chooser : PlayerId)
    (hch : resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = some chooser)
    (hstop :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      (cands.isEmpty || n == 0) = true) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      (g.logMsg s!"{g.playerName chooser} has no permanent to sacrifice", #[]) := by
  rw [execMoveZone_annihilator_dispatch g ctx amtExpr chooser hch]
  unfold execMoveZoneSacrificeChoice
  have hopt : (!(#[] : Array CardType).isEmpty && false) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hopt]; decide))]
  dsimp only
  rw [ite_eq_left_of_eq_true _ _ (eq_true hstop)]
  rfl

/-- CR 702.86a / CR 608.2d / CR 701.21a: When `Annihilator 1` (or `X = 1`) resolves and every
sacrificeable permanent controlled by the defending player is a creature matching
`sacrificeCreatureChoices`, `execMoveZone` delegates to `(g.beginSacrificeCreature chooser, #[])`. -/
theorem execMoveZone_annihilator_one_all_creatures (g : Game) (ctx : InterpCtx) (amtExpr : ValueExpr)
    (chooser : PlayerId)
    (hch : resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = some chooser)
    (hnonEmpty :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      cands.isEmpty = false)
    (hn1 : (EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat = 1)
    (hallCr :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      cands.all (g.isCreature ·) = true ∧
      cands.size = (g.sacrificeCreatureChoices chooser).size) :
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      (g.beginSacrificeCreature chooser, #[]) := by
  rw [execMoveZone_annihilator_dispatch g ctx amtExpr chooser hch]
  unfold execMoveZoneSacrificeChoice
  have hopt : (!(#[] : Array CardType).isEmpty && false) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hopt]; decide))]
  dsimp only
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnonEmpty, hn1]; decide))]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (by
    rcases hallCr with ⟨hcr, hsz⟩
    have hnone : (none : Option (Bool × ObjectMetric)).isNone = true := rfl
    rw [hnone, hn1, hcr, hsz]
    simp))]

/-- CR 702.86a / CR 101.3 / CR 701.21a: When the defending player controls `0 < cands.size ≤ n`
sacrificeable permanents (outside the `n = 1` all-creatures fast path), `execMoveZone` sacrifices
every sacrificeable permanent immediately in a single simultaneous batch with no interactive prompt. -/
theorem execMoveZone_annihilator_le_auto (g : Game) (ctx : InterpCtx) (amtExpr : ValueExpr)
    (chooser : PlayerId)
    (hch : resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = some chooser)
    (hnonEmpty :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      cands.isEmpty = false)
    (hpos : 0 < (EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat)
    (hnotFast :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      (n == 1 && cands.all (g.isCreature ·) &&
        cands.size == (g.sacrificeCreatureChoices chooser).size) = false)
    (hle :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      cands.size ≤ (EvalExpr.evalValue g env amtExpr).toNat) :
    let env := interpEnv g ctx
    let cause := interpCause g ctx
    let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
    let causeCtrl? : Option PlayerId :=
      match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
    let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
    let preBf := g.battlefield
    let pairs := cands.map fun o => (chooser, o.id)
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      (g.withBatch (some cause) fun g =>
        g.sacrificePermanentsLoop pairs (preBattlefield := some preBf) (cause := some cause), #[]) := by
  rw [execMoveZone_annihilator_dispatch g ctx amtExpr chooser hch]
  unfold execMoveZoneSacrificeChoice
  have hopt : (!(#[] : Array CardType).isEmpty && false) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hopt]; decide))]
  dsimp only
  have hne0 : ((EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat == 0) = false := by
    apply beq_false_of_ne; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnonEmpty, hne0]; decide))]
  have hnone : (none : Option (Bool × ObjectMetric)).isNone = true := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rw [hnone]
    simpa [Bool.true_and, Bool.and_self] using hnotFast))]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]

/-- CR 702.86a / CR 608.2d / CR 701.21a: When the defending player controls strictly more than `n`
(`n > 0`) sacrificeable permanents (outside the `n = 1` all-creatures fast path), `execMoveZone`
opens a mandatory exact-`n` `.chooseObjects` prompt for the defending player (`canDecline = false`,
`liveZone? = some .battlefield`, `action = .resumeInterp`) paired with continuation
`#[.onObjectsChoice (.sacrificeObjects chooser cause)]`. -/
theorem execMoveZone_annihilator_gt_prompt (g : Game) (ctx : InterpCtx) (amtExpr : ValueExpr)
    (chooser : PlayerId)
    (hch : resolveLivingMoveChooser g (interpEnv g ctx) ctx (.player .defendingPlayer) = some chooser)
    (hpos : 0 < (EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat)
    (hnotFast :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      let n := (EvalExpr.evalValue g env amtExpr).toNat
      (n == 1 && cands.all (g.isCreature ·) &&
        cands.size == (g.sacrificeCreatureChoices chooser).size) = false)
    (hgt :
      let env := interpEnv g ctx
      let cause := interpCause g ctx
      let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
      let causeCtrl? : Option PlayerId :=
        match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
      let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
      (EvalExpr.evalValue g env amtExpr).toNat < cands.size) :
    let env := interpEnv g ctx
    let cause := interpCause g ctx
    let rawCands := resolveLiveObjects g env (.inZones .battlefield (.controlledBy .defendingPlayer))
    let causeCtrl? : Option PlayerId :=
      match cause.unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none
    let cands := rawCands.filter (fun o => !g.cantSacrificeObject chooser o (causeCtrl? := causeCtrl?))
    let n := (EvalExpr.evalValue g env amtExpr).toNat
    let prompt :=
      if n == 1 then "choose a permanent to sacrifice"
      else s!"choose {n} permanent(s) to sacrifice"
    execMoveZone g ctx (.inZones .battlefield (.controlledBy .defendingPlayer)) .graveyard .sacrifice
        { choice? := some { chooser := .player .defendingPlayer, count := .exact amtExpr } } =
      (g.beginResolutionChoice chooser
        (.chooseObjects {
          candidates := cands.map (·.id)
          prompt
          policy := .range n n false
          defaultPick := .first n
          action := .resumeInterp
          acceptSacrificeAlias := (n == 1)
          liveZone? := some .battlefield
          autoResolveOnSingle := true
        })
        s!"{g.playerName chooser} chooses permanent(s) to sacrifice",
       #[.onObjectsChoice (.sacrificeObjects chooser cause)]) := by
  rw [execMoveZone_annihilator_dispatch g ctx amtExpr chooser hch]
  unfold execMoveZoneSacrificeChoice
  have hopt : (!(#[] : Array CardType).isEmpty && false) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hopt]; decide))]
  dsimp only
  have hnonEmpty :
      ((resolveLiveObjects g (interpEnv g ctx) (.inZones .battlefield (.controlledBy .defendingPlayer))).filter
        (fun o => !g.cantSacrificeObject chooser o (causeCtrl? :=
          match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none))).isEmpty = false := by
    apply Bool.eq_false_iff.mpr
    intro hemp
    have hsz := Array.isEmpty_iff_size_eq_zero.mp hemp
    omega
  have hne0 : ((EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat == 0) = false := by
    apply beq_false_of_ne; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnonEmpty, hne0]; decide))]
  have hnone : (none : Option (Bool × ObjectMetric)).isNone = true := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by
    rw [hnone]
    simpa [Bool.true_and, Bool.and_self] using hnotFast))]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.mpr hgt))]
  have hmet : ((none : Option (Bool × ObjectMetric)) == some (false, .stat .power)) = false := rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hmet]; simp))]
  have hmin : min (EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat
      ((resolveLiveObjects g (interpEnv g ctx) (.inZones .battlefield (.controlledBy .defendingPlayer))).filter
        (fun o => !g.cantSacrificeObject chooser o (causeCtrl? :=
          match (interpCause g ctx).unreplaced with | .oneShotEffect _ _ ctrl? => ctrl? | _ => none))).size =
      (EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat := Nat.min_eq_left (Nat.le_of_lt hgt)
  have hacc : (decide ((EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat ≤ 1) &&
      ((EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat == 1)) =
      ((EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat == 1) := by
    cases h : (EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat with
    | zero => rfl
    | succ k => cases k <;> rfl
  have hgt0 : decide ((EvalExpr.evalValue g (interpEnv g ctx) amtExpr).toNat > 0) = true :=
    decide_eq_true hpos
  simp only [hmin, hne0, Bool.false_eq_true, ↓reduceIte, Bool.and_self, beq_self_eq_true, hacc,
    hgt0]

end Game
end Mtg.Engine
